/-
The leaf-stability theorem, in its final form.

Setting (see `Tree.lean` and `Greedy.lean`).
* A tree is a term of `T` (a rose tree); the root and the order of the children are only a
  way of writing the tree down.
* `views [] t` lists, for every vertex `v` of `t`, the branches of `t` at `v`; so the length
  of that list is the degree of `v`.
* `X t` is defined by the first-vertex recurrence of the random greedy algorithm
  (Lemma 2.1 of the paper): `X t = 1 + (1/n) ∑_v ∑_{C component of t - N[v]} X C`.
* `a n` is given in closed form in `Defs.lean`; `X_chain` and `X_path` below show that it is
  the value of `X` on the path with `n` vertices.

This file states the theorem for the function `X`.  That `X t` is the expected size of the
greedy independent set of the tree `t` under a uniformly random vertex order (Lemma 2.1
itself) is proved in `Random.lean` and `Bridge.lean`; the correspondence between `T` and
Mathlib's `SimpleGraph` trees, and the theorem stated for graphs, are in `Graph.lean`; the
equality case for graphs, and Theorem 1.1 of the paper as a single statement
(`leaf_stability_theorem`), are in `Equality.lean`.
-/
import Leaf.Paths

namespace Leaf

open T

/-- **Theorem (leaf stability).** For every tree `T` with `n` vertices,
`X(T) - X(P_n) ≥ (2/105) ∑_v (deg v - 2)⁺`. -/
theorem leaf_stability_excess (t : T) :
    (2 / 105 : ℝ) * (b t : ℝ) ≤ (X t : ℝ) - (a t.size : ℝ) :=
  stability t

/-- **Theorem (leaf stability), with leaves.** For every tree `T` with `n ≥ 2` vertices and
`L` leaves, `X(T) - X(P_n) ≥ (2/105) (L - 2)`. -/
theorem leaf_stability (t : T) (hn : 2 ≤ t.size) :
    (2 / 105 : ℝ) * ((leaves t : ℝ) - 2) ≤ (X t : ℝ) - (a t.size : ℝ) := by
  have h := leaf_stability_excess t
  have hb : ((b t + 2 : ℕ) : ℝ) = (leaves t : ℝ) := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) (b_add_two t hn)
  push_cast at hb
  have hb' : (b t : ℝ) = (leaves t : ℝ) - 2 := by linarith
  rw [hb'] at h
  exact h

/-- `a n` is the value of `X` on the path with `n` vertices. -/
theorem path_value (k : ℕ) : X (chain k) = a (k + 1) := X_chain k

/-- The same, for a path written with any root: a tree without branch vertices. -/
theorem path_value' (t : T) (h : nbranch t = 0) : X t = a t.size := X_path t h

/-- The path is the unique minimiser of `X` among the trees with `n` vertices, with a gap of
at least `2/105`. -/
theorem path_unique_minimiser (t : T) (h : 1 ≤ nbranch t) :
    (a t.size : ℝ) + 2 / 105 ≤ (X t : ℝ) := by
  have h1 := leaf_stability_excess t
  have h2 : (1 : ℝ) ≤ (b t : ℝ) := by exact_mod_cast one_le_b t h
  linarith

/-- Equality in the theorem forces a path or the spider `S(2,2,2)` (a vertex with exactly
three branches, of two vertices each). -/
theorem equality_case (t : T) (h : (X t : ℝ) - (a t.size : ℝ) = (2 / 105 : ℝ) * (b t : ℝ)) :
    nbranch t = 0 ∨ ∃ bs ∈ views [] t, bs.map size = [2, 2, 2] :=
  eq_case t h

/-- Conversely, paths give equality (both sides vanish). For the spider `S(2,2,2)` equality
is proved in `Sanity.lean` (`s222_equality`). -/
theorem equality_path (t : T) (h : nbranch t = 0) :
    (X t : ℝ) - (a t.size : ℝ) = (2 / 105 : ℝ) * (b t : ℝ) := by
  rw [X_path t h, b_path t h]
  simp

end Leaf

#print axioms Leaf.leaf_stability_excess
#print axioms Leaf.leaf_stability
#print axioms Leaf.path_value
#print axioms Leaf.path_value'
#print axioms Leaf.path_unique_minimiser
#print axioms Leaf.equality_case
#print axioms Leaf.equality_path
