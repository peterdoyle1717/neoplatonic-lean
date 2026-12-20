import Lake
open Lake DSL

package «Lob» where
  -- Ideal neoplatonic existence: the volume program on cone-tet angle
  -- structures. Target: prime + maxdeg 6 => interior maximum.

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.1"

lean_lib «Lob» where

lean_lib «Packing» where

lean_lib «FixedSep» where

lean_lib «IdealPrime» where

lean_lib «FiniteRadius» where

lean_lib «Targets» where

lean_lib «Euclidean» where

lean_lib «NonSP» where

lean_lib «Checkpoint» where
