# Erdős 486 — simultaneous subsequential limits for the same sieve

**No.** Shouqiao Wang constructed a fixed infinite family of positive
moduli and residue sets whose survivor set has no logarithmic density.
This project checks the [Lean port of Wang's result](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos486.lean#L10-L23)
and derives the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/486.lean#L50-L57).

The additional result in [Review486.lean](Review486.lean) is that
**every real number in $[177/200,49/50]$ is a subsequential limit
for both cutoff conventions along the same increasing sequence of integers**.
The sieve is fixed before the limit is chosen. The subsequence may
depend on the requested limit.

## Proof of the additional result

For $m>0$ the condition is that $m\bmod n$ avoid $X_n$ whenever
$n\in A$ and $n<m$. Write $B$ for the survivors. For $n\ge2$ put

$$
L(n)=\frac{1}{\log n}\sum_{\substack{m<n\\m\in B}}\frac1m,
\qquad
U(n)=\frac{1}{\log n}\sum_{\substack{m\le n\\m\in B}}\frac1m.
$$

Wang's [deletion and recovery estimates](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos486/Global.lean#L549-L593)
give arbitrarily large integer powers of two with $L(n)\le177/200$
and others with $L(n)\ge49/50$. We instantiate those estimates with the
[proved block construction](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos486/BiasedInterface.lean).
Theorem `cofinal` retains the same infinite set of moduli and the same
residues for both sequences.

1. Only the last term differs between the two sums. Moreover the strict
   numerator at $n+1$ equals the inclusive numerator at $n$. Thus
   `sandwich` and `nextStrict` give
   $L(n)\le U(n)\le L(n)+1/\log n$ and $L(n+1)\le U(n)$.
2. Fix $d$ in the closed interval. Start at any sufficiently late low
   cutoff $i$ and take the first $k\ge i$ with $U(k)\ge d$. A later high
   cutoff guarantees existence. If $k=i$, the low bound gives
   $L(k)\le d$. Otherwise $L(k)\le U(k-1)<d$. Theorem `crossing`
   therefore gives arbitrarily large $k$ with $L(k)\le d\le U(k)$,
   including at either endpoint.
3. At each such $k$ the errors in both coordinates are at most
   $1/\log k$. Hence $(d,d)$ is a cluster point of $(U(n),L(n))$.
   Theorem `simultaneous` extracts a single strictly increasing
   subsequence for both coordinates. Applying this to the two distinct
   endpoints contradicts convergence of either normalization. A limit
   over real cutoffs would hold on every such integer subsequence.
4. For the catalogue we assign empty residue sets off $A$. This
   retains strict activation $n<m$. The catalogue survivor set is
   exactly $B\cup\{0\}$, since its avoidance condition at zero is
   vacuous. In Lean the reciprocal of zero is zero. Theorems
   `paddedSet`, `zeroInvisible` and `catalogue` check the set equality,
   the contribution at zero and the placement of division inside the
   catalogue sum. Theorem `web` packages the simultaneous limits and
   the two nonconvergence conclusions.

## Credit and scope

Wang's [paper](https://github.com/ShouqiaoW/erdos/blob/d28713ac8245ca86a686b8c67370a8d19d81b242/486/paper.tex#L42-L72)
credits GPT-5.6 with finding the proposed solution. His
[original Lean formalization](https://github.com/ShouqiaoW/erdos/tree/d28713ac8245ca86a686b8c67370a8d19d81b242/486/lean)
uses Lean 4.27.0. We verify the Lean 4.33.0 port in `plby/lean-proofs`,
which carries [Wang's MIT license](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos486/LICENSE)
and [provenance](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/data/sources.yaml#L3699-L3712).
The construction and numerical estimates are Wang's.

Dongdong Liu (Konamiu) already gave a
[Lean proof of the catalogue implication](https://github.com/Konamiu/formal-conjectures/blob/c69df0584ca9767090f5a68c8f09f1ff3c93ab80/FormalConjectures/ErdosProblems/486/Bridge.lean)
by converting a putative integer limit into a real-cutoff limit.
[Colby J's prior exposition](https://erdosproblemaday.com/submission/ujwgx2)
also discusses Wang's proof and the catalogue bridge. This review uses
the dyadic cutoffs directly to obtain the interval of simultaneous
limits. It makes no claim to determine the exact set of all limits or
to be the first verification of the negative answer.

This AI-assisted review for Javi Lopez was prepared with OpenAI Codex
(GPT-6). It claims no independent human review. The [Apache-2.0
license](LICENSE) covers this review and the identified excerpts from
the Formal Conjectures Authors. The upstream proof is downloaded during
verification. Its licensing remains separate.

## Reproduction

Use Git, Python 3.10+ and Lean 4.33.0 with Lake and `leanchecker`.
Run in this directory with network access.

```sh
python3 -u verify.py
```

The [workflow](.github/workflows/verify.yml) checks the Linux toolchain
archive's SHA-256. The script runs in a fresh temporary directory.

* It verifies [36 SHA-256 digests](sources.sha256) for a sparse checkout
  of the pinned port commit and recomputes the 28-module proof closure.
  The three problem definitions and both endpoint statements are
  compared with the port's comparator text. The comparator itself is
  never imported.
* It builds unmodified solution modules using a minimal Lake workspace,
  [Mathlib 4.33.0](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d)
  and its eight locked dependencies. Mathlib's build products use its
  cache. Unrelated packages and update hooks stay outside the build.
* [Statement checks](statements.py) compare the exact
  [Set.HasLogDensity definition](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjecturesForMathlib/Data/Set/Density.lean#L247-L249)
  and theorem header, and check `ZMod`, `range_succ_eq_Iic` and
  `Real.log` across the two pinned Mathlib versions. The extracted
  header is elaborated again in `Catalogue486` and proved by the
  review. The full Lean 4.36 catalogue is outside the build.
* The run requires 24 transitive `#print axioms` reports allowing only
  `propext`, `Classical.choice` and `Quot.sound`. A spurious axiom
  report must be rejected. Four [type mismatch controls](Controls.lean.in)
  reverse the cutoff comparison, omit zero, change one subsequential
  limit or activate the modulus at equality.
* Finally, `leanchecker --fresh -v Audit486` replays the imported
  declarations and audit in a fresh kernel environment of the same
  Lean release. A successful run ends with `PASS for Erdős 486`
  followed by the list of checks.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
