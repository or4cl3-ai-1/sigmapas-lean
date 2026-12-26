# Σ-PAS — Lean 4 formalization

Machine-checked stability results for the Σ-PAS (Phase Alignment Score)
research program, by Dustin Groves / Or4cl3 AI Solutions.

**Status: verified build.** On 2026-12-26, all six modules were rebuilt
from source against the pinned Mathlib cache and `lake build` completed
successfully (7,252 jobs, exit 0, no `sorry` warnings) and `#print axioms`
on every headline theorem below reported exactly the standard three axioms
`[propext, Classical.choice, Quot.sound]` — no `sorryAx`. The captured
outputs are in [`verification/`](verification/). Rebuild it yourself; that
is the point of this repository.

## What is proved

| Module | Headline result |
|---|---|
| `SigmaPAS/Supermartingale.lean` | Lemma 7.1: a nonnegative adapted process with drift `E[V(t+1) \| F t] ≤ (1−α)·V t + δ t`, summable `δ`, and `V t` integrable converges to 0 almost surely. |
| `SigmaPAS/DeterministicConvergence.lean` | Deterministic Robbins–Monro: one step multiplies the Lyapunov function `V(S) = (1−S)²` by exactly `(1−λ_t κ)²`, and under `∑ λ_t = ∞` with `0 < λ_t κ ≤ 1`, `V(S_t) → 0`. |
| `SigmaPAS/ERPS.lean` | Corrected two-constant contraction: under the independent hypotheses `L2 < 1` and `L1 + L2·Lg < 1`, the limit operator Φ has a unique fixed point and Picard iteration converges geometrically. |
| `SigmaPAS/Arrow.lean` | Tietze realization of strict rankings on triples, plus the finite ordinal core of Arrow's impossibility for three alternatives (unanimity + IIA force a dictator). |
| `SigmaPAS/Framework.lean` | Identity-invariant preservation under single transforms, sequences, and composition. |
| `SigmaPAS/Decay.lean` | The verification-degradation sequence `δ(t) = 1/(t+1)^(2+η)` and its square root are both summable for `η > 0`. |

## What is *not* proved — read before citing

- **Stability, not ethics.** These theorems show convergence to a target
  under stated hypotheses. What the target *means* — the operator's choice
  of ethical manifold — is not formalized here and is not a theorem.
- **The cosine Phase Alignment Score itself is not formalized.** Lemma 7.1
  is about an abstract Lyapunov process `V t` satisfying the drift
  hypothesis; connecting a concrete score to that hypothesis is separate
  work.
- **Hypotheses are load-bearing.** Lemma 7.1 needs the explicit
  `Integrable (V t)` assumption; the ERPS result needs both contraction
  hypotheses (neither implies the other — see the module header for the
  counterexample that killed the single-constant version); the Arrow
  module is the three-alternative finite core plus a continuous-domain
  bridge, not a general social-choice theory.
- Nothing here is a claim about machine consciousness.

The full claim-by-claim register, with scope limits, is in
[`CLAIMS.md`](CLAIMS.md).

## Rebuild

Requires [elan](https://github.com/leanprover/elan). The toolchain is
pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0-rc1`) and Mathlib is
pinned by `lake-manifest.json` (rev
`807d3836b165983210ee2ecf3cd28f239436949c`).

```sh
git clone <this-repo>
cd sigmapas-lean
lake exe cache get   # fetch prebuilt Mathlib oleans for the pinned rev
lake build           # builds SigmaPAS and all six modules
lake env lean AxiomsCheck.lean   # prints the axiom dependencies
```

Do **not** run `lake update`: it re-resolves Mathlib past the pinned
revision and the build will break. The pin is deliberate — it is the
revision these proofs were verified against.

Expected `AxiomsCheck.lean` output: each of the eight headline theorems
depends on exactly `[propext, Classical.choice, Quot.sound]`.

## Provenance

These sources were developed October–December 2026 alongside the Σ-PAS
compendium (v1.2.5) and the December 2026 deterministic-convergence work.
Module headers record repairs and corrections in place, including where
earlier versions were wrong; that history is kept deliberately.

## License

MIT — see [`LICENSE`](LICENSE).
