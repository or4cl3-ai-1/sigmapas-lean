# Claims register

Every public claim made for this repository, what backs it, and where it
stops. If a claim about this work cannot be traced to a row here, it is not
a claim this repository makes.

Verification basis (2026-12-26): all six SigmaPAS modules rebuilt from
source against the pinned Mathlib cache; `lake build` exit 0, 7,252 jobs, zero
`sorry` warnings; `lake env lean AxiomsCheck.lean` exit 0. Captured output
in `verification/`. Toolchain `leanprover/lean4:v4.36.0-rc1`; Mathlib rev
`807d3836b165983210ee2ecf3cd28f239436949c` (pinned in `lake-manifest.json`).

## Verified claims

1. **Lemma 7.1 (stochastic drift → a.s. convergence).**
   `SigmaPAS.lemma_7_1_supermartingale_convergence` in
   `SigmaPAS/Supermartingale.lean`. Axioms: standard three.
   Scope: `V` is an abstract nonnegative adapted process. The theorem
   assumes the drift inequality, summable `δ`, and `Integrable (V t)` for
   all `t` — the integrability hypothesis is explicit because the paper
   statement left it implicit. It does not show that any concrete system
   satisfies the drift hypothesis.

2. **Deterministic descent is an equality.**
   `SigmaPAS.lyapunov_descent` in `SigmaPAS/DeterministicConvergence.lean`:
   one update multiplies `V(S) = (1−S)²` by exactly `(1−λ_t κ)²`.
   Axioms: standard three.

3. **Deterministic convergence.**
   `SigmaPAS.convergence_to_optimum`: under `λ_t → 0`, `∑ λ_t = ∞`, and
   `λ_t ≤ 1/κ` (the proof uses `∑ λ_t = ∞` and `0 < λ_t κ ≤ 1`), `S_t → 1`.
   Axioms: standard three.
   Scope: a scalar in `[0,1]` converging to 1. Deterministic — there is no
   probability space, so "almost surely" does not apply. The meaning of
   the target is the operator's choice and is not formalized.

4. **ERPS fixed point (corrected two-constant version).**
   `SigmaPAS.ERPS.erps_existence_uniqueness` and
   `SigmaPAS.ERPS.erps_geometric_convergence` in `SigmaPAS/ERPS.lean`.
   Axioms: standard three.
   Scope: both hypotheses are required and independent — `L2 < 1`
   (convergence of the approximating operators) and `L1 + L2·Lg < 1`
   (the limit operator is a contraction, tight constant
   `K* = L1/(1−L2·Lg)`). The earlier single-constant claim
   (`Lf·Lg < 1` suffices) is false; the counterexample is in the module
   header.

5. **Arrow core.**
   `arrow_impossibility` in `SigmaPAS/Arrow.lean`: for a social choice
   function on three alternatives (`Fin 3`), unanimity + IIA + no dictator
   is contradictory; plus `tietze_realize`, realizing strict rankings on
   triples by continuous functions on a T4 space. Axioms: standard three.
   Scope: finite ordinal core plus continuous-domain bridge. Pure
   social-choice mathematics; no claim about machine consciousness or
   ethical guarantees.

6. **Identity-invariant preservation.**
   `SigmaPAS.identity_preserved_under_sequence` (and single/composition
   variants) in `SigmaPAS/Framework.lean`. Axioms: standard three.
   Scope: preservation of a five-component invariant vector under
   transforms defined to preserve it. This is bookkeeping structure, not
   evidence that any real system's identity is preserved.

7. **Decay summability.**
   `SigmaPAS.decay_assumption` in `SigmaPAS/Decay.lean`: for `η > 0`,
   `δ(t) = 1/(t+1)^(2+η)` and `√δ(t)` are summable. Axioms: standard three.

## Explicit non-claims

- No theorem here proves a system is ethical, aligned, conscious, or safe.
  Convergence is to an operator-chosen target; the choice is outside the
  formalization.
- The cosine Phase Alignment Score `S_t = ⟨E_t, E*⟩/(‖E_t‖‖E*‖)` is **not**
  formalized in this repository. Lemma 7.1's `V t` is abstract.
- "Zero axioms" is never the right phrase: the headline theorems depend on
  the standard three Lean axioms `[propext, Classical.choice, Quot.sound]`
  and on nothing else — in particular, not on `sorryAx`.
- Build warnings that remain are linter/style warnings (module-system
  import notes; five unused-section-variable notes in `ERPS.lean`). They do
  not affect the proofs, and they are visible in the captured build log
  rather than hidden.
