/-
Numerical definitions for the leaf-stability theorem.

`a n` is the expected size of the random greedy independent set on the path with `n`
vertices (this is proved in `Leaf/Paths.lean`, where `a` is compared with the function `X`
defined on trees); here it is given in closed form.
-/
import Mathlib

namespace Leaf

open Finset

/-- `a n = ∑_{k=1}^{n} ∑_{j=1}^{k} (-2)^(j-1) / j!`  (so `a 0 = 0`, `a 1 = a 2 = 1`, `a 3 = 5/3`). -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ range n, ∑ j ∈ range (k + 1), (-2 : ℚ) ^ j / ((j + 1).factorial : ℚ)

/-- `η = e⁻²`. -/
noncomputable def η : ℝ := Real.exp (-2)

/-- `λ = (1 - e⁻²)/2`, the jamming density of the path. -/
noncomputable def lam : ℝ := (1 - η) / 2

/-- `κ = (1 - 3e⁻²)/2`. -/
noncomputable def kap : ℝ := (1 - 3 * η) / 2

/-- The constant `2/105` of the theorem. -/
noncomputable def c0 : ℝ := 2 / 105

/-- The error `e_s = a_s - λ s - κ` of the linear asymptote. -/
noncomputable def e (s : ℕ) : ℝ := (a s : ℝ) - lam * s - kap

/-- Partial sums `E_m = e_1 + ⋯ + e_m`. -/
noncomputable def E (m : ℕ) : ℝ := ∑ k ∈ range m, e (k + 1)

/-- The value of `H(T) - (2/105) B(T)` for the spider with legs `ls` (lengths in edges),
as given by formulas (14) and (15) of the paper; `n - 1 = ls.sum`. -/
noncomputable def spiderExpr (ls : List ℕ) : ℝ :=
  kap * ((ls.length : ℝ) - 1) * ((ls.length : ℝ) - 2)
    - c0 * (((ls.length : ℝ) + 1) * ((ls.length : ℝ) - 2) + ((ls.filter (2 ≤ ·)).length : ℝ))
    + (ls.map fun ℓ =>
        E (ℓ - 1) + ((ls.length : ℝ) - 1) * e ℓ + E (ls.sum - 1) - E (ls.sum - ℓ)).sum
    - 2 * E (ls.sum - 1)

end Leaf
