/-
Sanity checks of the definitions, and the extremal example.

The `#eval` lines run Lean's evaluator on the definition of `X` and can be compared with the
exact values computed independently (in Python) for the paper. The theorems at the end are
checked by the kernel like everything else.
-/
import Leaf.Main

namespace Leaf

open T

/-- A single vertex. -/
def leaf : T := node []

/-- The spider `S(2,2,2)`, rooted at its centre. -/
def s222 : T := node [chain 1, chain 1, chain 1]

/-- The tree `T` of Theorem 1.3: the path `v₁ … v₅` with two leaves attached to `v₁` and two
to `v₅` (rooted at `v₃`). -/
def kcT : T := node [node [node [leaf, leaf]], node [node [leaf, leaf]]]

/-- The tree `T' = KC(T, v₂, v₄)` of Theorem 1.3. -/
def kcT' : T := node [node [leaf, leaf], node [leaf, leaf], node [leaf]]

-- path on 7 vertices: `349/105` twice
#eval (X (chain 6), a 7)
-- spider S(2,2,2): `117/35 = 351/105`
#eval X s222
-- the two 9-vertex trees `T` and `T' = KC(T, v₂, v₄)` of Theorem 1.3: `73/15` and `34/7`
#eval X kcT
#eval X kcT'
-- the value does not depend on the root: `S(1,1,5)` rooted at its centre and at its far
-- leaf, `139/28` twice
#eval X (node [leaf, leaf, leaf, chain 4])
#eval X (node [node [node [node [node [node [leaf, leaf, leaf]]]]]])
-- first path numbers: `0, 1, 1, 5/3, 2, 37/15, 26/9, 349/105`
#eval (List.range 8).map a
#eval (List.range 7).map fun k => X (chain k)
-- `b` and the number of leaves of `S(2,2,2,2)`: `2` and `4`
#eval (b (node [chain 1, chain 1, chain 1, chain 1]),
  leaves (node [chain 1, chain 1, chain 1, chain 1]))

/-- `X(S(2,2,2)) = 117/35`. -/
theorem X_s222 : X s222 = 117 / 35 := by
  simp [s222, chain, X_eq, csum, comps, views_node, splits_cons, size_node]
  norm_num

theorem a_seven : a 7 = 349 / 105 := by
  norm_num [a, Finset.sum_range_succ, Nat.factorial]

theorem b_s222 : b s222 = 1 := by
  simp [s222, chain, b, views_node, splits_cons]

theorem size_s222 : s222.size = 7 := by
  simp [s222, chain, size_node]

/-- **The constant `2/105` is attained**: for the spider `S(2,2,2)` the inequality of the
theorem is an equality. -/
theorem s222_equality :
    (X s222 : ℝ) - (a s222.size : ℝ) = (2 / 105 : ℝ) * (b s222 : ℝ) := by
  rw [size_s222, X_s222, a_seven, b_s222]
  norm_num

/-- The values of Theorem 1.3 of the paper: `X(T) = 73/15` and `X(T') = 34/7 < X(T)`.
(That `T'` is a KC-transformation of `T` is not formalised; the trees are the ones described
in the paper.) -/
theorem X_kcT : X kcT = 73 / 15 := by
  simp [kcT, leaf, X_eq, csum, comps, views_node, splits_cons, size_node]
  norm_num

theorem X_kcT' : X kcT' = 34 / 7 := by
  simp [kcT', leaf, X_eq, csum, comps, views_node, splits_cons, size_node]
  norm_num

theorem kc_decreases : X kcT' < X kcT := by
  rw [X_kcT, X_kcT']
  norm_num

end Leaf

#print axioms Leaf.s222_equality
#print axioms Leaf.kc_decreases
#print axioms Leaf.X_kcT
#print axioms Leaf.X_kcT'
