import Lake
open Lake DSL

package sigmapas_lean where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4"

@[default_target]
lean_lib SigmaPAS where
  roots := #[`SigmaPAS]
