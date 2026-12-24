#!/usr/bin/env python3
"""Replay a pinned Erdős solution and independently verify its catalogue and web formulations."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile
import time
from urllib.request import Request, urlopen

from statements import (NUMBER, ENTRY, COUNTS, FILE_COUNT, IMPORT_COUNT, CHECKED,
                        FC_SOURCES, MATH_SHA, catalogue_source, check_mathlib, CONTROLS)

ROOT = Path(__file__).resolve().parent
REPO = "https://github.com/plby/lean-proofs"
REV = "8822f7ddef30fadbd92e1c6ab4ed897af356af5e"
LEAN = "d8b18978322de05a8f3dba51ef03cf5461676c17"
MATH = "db584cd6d46c92f209a44c0f1c829460d327499d"
MATH_LOCK = "1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03"
FC = "5f2098d5aa4410777edbbc2d49b5b8671eec7835"
FC_MATH = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
FC_LOCK = "3f9519f8cb3c1106effc1e19cb8b05fb1e32ace95c31be4e172d198fec1c6a30"
SUBDIR = "src/latest/"
CHALLENGE = f"{SUBDIR}ComparatorChallenges/ErdosProblems/Erdos{NUMBER}"
REVIEW, AUDIT = "Review" + NUMBER, "Audit" + NUMBER
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DwarningAsError=true"]


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run(cwd, *args, capture=False):
    return sp.run(args, cwd=cwd, check=True, text=True,
                  stdout=sp.PIPE if capture else None).stdout


def git(cwd, *args):
    return run(cwd, "git", "--no-optional-locks", "-c", "pack.threads=1",
               "-c", "index.threads=1", *args, capture=True).strip()


def retry(action):
    for attempt in range(4):
        try:
            return action()
        except (sp.CalledProcessError, OSError):
            if attempt == 3:
                raise
            time.sleep(2**attempt)


def checkout(path, url, revision, include=None):
    path.mkdir(parents=True, exist_ok=True)
    require(url.startswith("https://github.com/") and re.fullmatch("[0-9a-f]{40}", revision),
            "Only pinned public GitHub sources are expected")
    git(path, "init", "-q")
    git(path, "remote", "add", "origin", url)
    if include:
        git(path, "sparse-checkout", "init", "--no-cone")
        sp.run(["git", "sparse-checkout", "set", "--no-cone", "--stdin"], cwd=path, text=True,
               input="".join("/" + f + "\n" for f in include), check=True)
    retry(lambda: git(path, "fetch", "-q", "--depth=1", "--no-tags",
                      *(["--filter=blob:none"] if include else []), "origin", revision))
    retry(lambda: git(path, "checkout", "-q", "--detach", revision))
    clean(path, revision)
    print("Verified", path.name, revision)


def clean(path, revision):
    require(git(path, "rev-parse", "HEAD") == revision and
            not git(path, "status", "--porcelain", "--untracked-files=no"),
            f"Source tree changed in {path.name}")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def download(path, sha):
    def fetch():
        url = "https://raw.githubusercontent.com/" + path
        with urlopen(Request(url, headers={"User-Agent": "Lean-source-review"}), timeout=80) as r:
            return r.read()
    data = retry(fetch)
    require(digest(data) == sha, f"Source mismatch for {path}")
    return data.decode()


def inventory():
    files = {}
    for row in (ROOT / "sources.sha256").read_text().splitlines():
        sha, name = row.split("  ", 1)
        require(re.fullmatch(r"[a-zA-Z0-9_./-]+", name) and not name.startswith("/") and
                ".." not in name and name not in files and re.fullmatch(r"[0-9a-f]{64}", sha),
                "Malformed digest inventory")
        files[name] = sha
    require(len(files) == FILE_COUNT, "Unexpected source inventory")
    return files


def code_only(text):
    # The pinned tactic documentation contains nested Lean comments.
    while "/-" in text:
        text, changes = re.subn(r"/-(?:(?!/-|-/).)*?-/", " ", text, flags=re.S)
        require(changes, "Unbalanced block comment")
    return re.sub(r"--[^\n]*", "", text)


def screen(text, name):
    forbidden = r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|run_cmd)\b"
    require(not re.search(forbidden, code_only(text)), f"Unexpected token in {name}")


def source_path(module):
    return SUBDIR + module.replace(".", "/") + ".lean"


def sources(repo, files):
    for name, sha in files.items():
        p = repo / name
        require(not p.is_symlink() and p.resolve().is_relative_to(repo) and
                digest(p.read_bytes()) == sha, f"Source mismatch for {name}")
    require((repo / SUBDIR / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
            "Toolchain pins differ")
    challenge = json.loads((repo / (CHALLENGE + ".json")).read_bytes())
    require(challenge["theorem_names"] == CHECKED and set(challenge["permitted_axioms"]) == STANDARD,
            "Unexpected comparator contract")
    pending, visited, external = [ENTRY], set(), set()
    while pending:
        mod = pending.pop()
        if mod in visited:
            continue
        name = source_path(mod)
        require(name in files, f"Unexpected source import {mod}")
        visited.add(mod)
        text = (repo / name).read_text()
        screen(text, name)
        for dep in re.findall(r"^(?:public )?import (?:all )?([\w.]+)", code_only(text), re.M):
            if dep.split(".")[0] in {"Mathlib", "Batteries"}:
                external.add(dep)
            else:
                pending.append(dep)
    require(Counter(m.split(".")[0] for m in visited) == COUNTS, "Unexpected proof closure")
    require({source_path(m) for m in visited} ==
            {s for s in files if s.endswith(".lean")} - {CHALLENGE + ".lean", SUBDIR + "lakefile.lean"}
            and len(external) == IMPORT_COUNT and "Mathlib" in external, "Import inventory mismatch")
    print(f"Verified {len(files)} SHA-256 digests, {len(visited)} proof modules and {len(external)} imports.")
    return sorted(visited)


def catalogue():
    base = f"google-deepmind/formal-conjectures/{FC}/"
    manifest = json.loads(download(base + "lake-manifest.json", FC_LOCK))
    require([d["rev"] for d in manifest["packages"] if d["name"] == "mathlib"] == [FC_MATH],
            "Unexpected catalogue Mathlib pin")
    return {path: download(base + path, sha) for path, sha in FC_SOURCES.items()}


def generate(repo, folder, formal):
    entry = (repo / source_path(ENTRY)).read_text()
    challenge = (repo / (CHALLENGE + ".lean")).read_text()
    review = (ROOT / (REVIEW + ".lean")).read_text()
    audit, names = catalogue_source(formal, entry, challenge, review, repo / SUBDIR)
    require(set(CHECKED) <= set(names) and len(set(names)) == len(names), "Axiom inventory error")
    for name, text in [(REVIEW, review), (AUDIT, audit)]:
        screen(text, name)
        (folder / (name + ".lean")).write_text(text)
    return names


def check_definitions(mathlib):
    old, current = {}, {}
    for path, (sha, newer) in MATH_SHA.items():
        data = (mathlib / path).read_bytes()
        require(digest(data) == sha, f"Mathlib mismatch for {path}")
        old[path] = data.decode()
        current[path] = download(f"leanprover-community/mathlib4/{FC_MATH}/{path}", newer)
    check_mathlib(old, current)


def project_files(repo, project, modules):
    for mod in modules:
        rel = mod.replace(".", "/") + ".lean"
        (project / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / source_path(mod), project / rel)
    shutil.copyfile(ROOT / "lean-toolchain", project / "lean-toolchain")
    shutil.copyfile(ROOT / "lakefile.toml.in", project / "lakefile.toml")
    lock = json.loads((repo / SUBDIR / "lake-manifest.json").read_bytes())
    deps = {"plausible", "LeanSearchClient", "importGraph", "proofwidgets", "aesop", "Qq", "batteries", "Cli"}
    packages = [d for d in lock["packages"] if d["name"] in deps | {"mathlib"}]
    require(len(packages) == 9 and all(d["type"] == "git" for d in packages)
            and [d["rev"] for d in packages if d["name"] == "mathlib"] == [MATH],
            "Dependency pins differ")
    lock.update(packages=packages, name="ErdosVerification")
    (project / "lake-manifest.json").write_text(json.dumps(lock))
    return packages


def validate_deps(mathlib, packages):
    data = (mathlib / "lake-manifest.json").read_bytes()
    require(digest(data) == MATH_LOCK, "Mathlib manifest digest mismatch")
    canonical = json.loads(data)["packages"]
    wanted = {d["name"]: dict(d, inherited=True) for d in canonical}
    actual = {d["name"]: d for d in packages if d["name"] != "mathlib"}
    require(actual == wanted, "Mathlib transitive dependency mismatch")


def build(repo, project, modules):
    packages = project_files(repo, project, modules)
    base = project / ".lake/packages"
    for dep in reversed(packages):
        checkout(base / dep["name"], dep["url"], dep["rev"])
    mathlib = base / "mathlib"
    validate_deps(mathlib, packages)
    check_definitions(mathlib)
    with tempfile.TemporaryDirectory(dir=project.parent) as cache:
        os.environ["MATHLIB_CACHE_DIR"] = cache
        retry(lambda: run(project, "lake", "exe", "cache", "get"))
        del os.environ["MATHLIB_CACHE_DIR"]
    run(project, "lake", "build", "+" + ENTRY)
    path = run(project, "lake", "env", "printenv", "LEAN_PATH", capture=True).strip()
    for mod in modules:
        rel = mod.replace(".", "/")
        require((project / ".lake/build/lib/lean" / (rel + ".olean")).is_file()
                and (project / (rel + ".lean")).read_bytes() == (repo / source_path(mod)).read_bytes(),
                f"Missing output or changed source for {mod}")
    for dep in packages:
        clean(base / dep["name"], dep["rev"])
    clean(repo, REV)
    sources(repo, inventory())
    return os.pathsep.join(str((project / p).resolve()) for p in path.split(os.pathsep) if p)


def reports(text, expected):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    require([name for name, _ in rows] == expected, "Missing, duplicate or unexpected axiom report")
    for name, raw in rows:
        used = {s.strip() for s in raw.split(",")} if raw else set()
        require(used <= STANDARD, f"Unexpected axiom for {name}: {used}")
        if name in CHECKED or name == f"Catalogue{NUMBER}.erdos_{NUMBER}":
            require(used == STANDARD, f"Unexpected report for {name}")


def controls(folder):
    shutil.copyfile(ROOT / "Controls.lean.in", folder / "Controls.lean")
    proc = sp.run([*FLAGS, "Controls.lean"], cwd=folder, text=True,
                  stdout=sp.PIPE, stderr=sp.STDOUT)
    errors = re.findall(r"Controls\.lean:(\d+):\d+: error(?:\([^)]+\))?: (.*)", proc.stdout)
    require(proc.returncode == 1 and len(errors) == len(CONTROLS) and
            [int(n) for n, msg in errors if re.match(r"(?:application )?type mismatch", msg, re.I)] == CONTROLS,
            "Unexpected negative diagnostics:\n" + proc.stdout)
    print(proc.stdout)
    print(f"Rejected all {len(errors)} altered statements.")
    try:
        reports("'altered' depends on axioms: [propext, sorryAx]", ["altered"])
    except RuntimeError as err:
        require("Unexpected axiom" in str(err), "Wrong parser error")
    else:
        raise RuntimeError("Bad axiom report accepted")


def verify(folder, path, names):
    os.environ["LEAN_PATH"] = os.pathsep.join([str(folder), path])
    for name in [REVIEW, AUDIT]:
        proc = sp.run([*FLAGS, "-o", name + ".olean", name + ".lean"], cwd=folder, text=True,
                      stdout=sp.PIPE, stderr=sp.STDOUT)
        print(proc.stdout)
        require(proc.returncode == 0 and "warning:" not in proc.stdout, f"Compiler rejected {name}")
    reports(proc.stdout, names)
    print(f"Passed all {len(names)} transitive axiom reports.")
    controls(folder)
    run(folder, "leanchecker", "--fresh", "-v", AUDIT)
    print(f"PASS for Erdős {NUMBER}, catalogue, review, controls and kernel replay.")


def main():
    os.chdir(ROOT)
    os.environ.update(LEAN_NUM_THREADS="2" if os.environ.get("GITHUB_ACTIONS") == "true" else "1",
                      OMP_NUM_THREADS="1", RAYON_NUM_THREADS="1", MATHLIB_NO_CACHE_ON_UPDATE="1")
    os.environ.pop("LEAN_PATH", None)
    version = run(ROOT, "lean", "--version", capture=True).strip()
    print(version)
    require("version 4.33.0," in version and LEAN in version, "Unexpected Lean release")
    storage = ROOT / ".replay"
    storage.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=storage) as temp:
        repo, folder, project = [Path(temp) / p for p in ("upstream", "check", "build")]
        folder.mkdir()
        files = inventory()
        checkout(repo, REPO, REV, files)
        modules = sources(repo, files)
        names = generate(repo, folder, catalogue())
        path = build(repo, project, modules)
        os.environ["LEAN_NUM_THREADS"] = "1"
        verify(folder, path, names)


if __name__ == "__main__":
    main()
