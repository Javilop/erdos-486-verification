"""Erdős 486 statement and declaration checks."""
import re

NUMBER = "486"
ENTRY = "ErdosProblems.Erdos486"
COUNTS = {"ErdosProblems": 28}
FILE_COUNT, IMPORT_COUNT = 36, 3
CHECKED = ["Erdos486.erdos_486_quantitative", "Erdos486.not_erdos_486"]
CONTROLS = [8, 13, 19, 24]
OWN = ["catalogue", "strictSum", "termNonneg", "sandwich", "nextStrict", "crossing", "simultaneous",
       "cofinal", "paddedSet", "zeroInvisible", "web", "erdos_486"]
EXTRA = ["erdos486_quantitativeCounterexample", "erdos486_negative", "erdos486BlockInterface",
         "globalModuli_infinite", "zero_not_mem_globalModuli", "deletionCutoff_tendsto",
         "recoveryCutoff_tendsto", "deletionCutoff_low", "recoveryCutoff_high"]
FC = "FormalConjectures/ErdosProblems/486.lean"
DENSITY = "FormalConjecturesForMathlib/Data/Set/Density.lean"
FC_SOURCES = {
    FC: "6b945dcf7ba89a623c8a1af9a6c6096ce043c8bbf6bc20813e80515ac42c8b0a",
    DENSITY: "c38345ab459ac6178e07e32a3a3bb676e35645dda9c5d345877d541286247a4b",
}
TAGS = {
    "Mathlib/Data/ZMod/Defs.lean": ['ZMod'],
    "Mathlib/Order/Interval/Finset/Nat.lean": ['range_succ_eq_Iic'],
    "Mathlib/Analysis/SpecialFunctions/Log/Basic.lean": ['log'],
}
MATH_SHA = {
    "Mathlib/Data/ZMod/Defs.lean": (
        "7c3719a4e2c38f9549f5f61a0882fa10e220505dc4b61968186d0a4d30f335f1",
        "ba5f1a2bc6afb03fe2944346d870e00ebc4fec3d49afe5de5f6fb9575c073063"),
    "Mathlib/Order/Interval/Finset/Nat.lean": (
        "90339c927a9c62f2bed05fd25089b1570397415d65bfc09def8b8e536a4019c9",
        "cb3fa8babeef416bda25476abbd783b4e7c6d92ed36f9490b82982fcb4768098"),
    "Mathlib/Analysis/SpecialFunctions/Log/Basic.lean": (
        "1f36a9802233e878953d809b16e020beaf0ace5afd4c8279d47b52af6ee186bf",
        "976b114bb2bf3dcda408467dc14f7e7e96cba123314560e34aa719daa02f8682"),
}


def one(text, pattern):
    hits = re.findall(pattern, text, re.S | re.M)
    if len(hits) != 1:
        raise ValueError(f"Expected one occurrence, found {len(hits)} for {pattern}")
    return hits[0]


def check_mathlib(old, current):
    for path, tags in TAGS.items():
        for tag in tags:
            pattern = rf"^(?:noncomputable )?(?:def|theorem) {tag} .*?(?=\n\n)"
            if one(old[path], pattern) != one(current[path], pattern):
                raise ValueError("Definition drift for " + tag)
    print("Matched ZMod, range_succ_eq_Iic and the real logarithm.")


def catalogue_source(formal, entry, challenge, review, root):
    basic = (root / "ErdosProblems/Erdos486/Statement.lean").read_text()
    for tag in ["survivors", "logSum", "logAverage"]:
        pattern = rf"^(?:noncomputable )?def {tag} .*?(?=\n\n)"
        if one(basic, pattern).split() != one(challenge, pattern).split():
            raise ValueError("Comparator definition drift for " + tag)
    for result in CHECKED:
        pattern = rf"^theorem {result.split('.')[-1]} :.*?(?= :=)"
        if one(entry, pattern) != one(challenge, pattern):
            raise ValueError("Comparator statement mismatch")
    predicate = r"^def Set\.HasLogDensity .*?(?=\n\n)"
    if one(formal[DENSITY], predicate) != one(review, predicate):
        raise ValueError("Catalogue density definition mismatch")
    header = r"^theorem erdos_486 :.*?(?= :=)"
    target = one(formal[FC], header)
    if target != one(review, header):
        raise ValueError("Catalogue statement mismatch")
    if re.findall(r"^theorem (\w+)", review, re.M) != OWN:
        raise ValueError("Unexpected review theorem inventory")
    print("Matched all three comparator definitions, both source targets, HasLogDensity and the FC target.")
    audit = f"""import Review486

namespace Catalogue486

{target} :=
  Review486.erdos_486

end Catalogue486

"""
    names = (CHECKED + ["Erdos486." + t for t in EXTRA] +
             ["Review486." + t for t in OWN] + ["Catalogue486.erdos_486"])
    audit += "".join(f"#print axioms {n}\n" for n in names)
    return audit, names
