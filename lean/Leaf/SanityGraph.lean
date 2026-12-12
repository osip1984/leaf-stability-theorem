/-
# Sanity checks for the random greedy algorithm

These checks *evaluate* the definitions of `Random.lean` on small explicit graphs: the
algorithm is run on every ordering of the vertices and the sizes are averaged.  They are
tests, not proofs (`#guard` stops the build if the evaluated statement is false); their
purpose is to confirm that the definitions mean what they should, independently of the
theorems of `Bridge.lean` and `Graph.lean`.
-/
import Leaf.Graph
import Leaf.Sanity

namespace Leaf

open T SimpleGraph

/-- The graph on `Fin n` with the given list of edges. -/
def edgeAdj {n : ℕ} (es : List (Fin n × Fin n)) (x y : Fin n) : Prop :=
  (x, y) ∈ es ∨ (y, x) ∈ es

instance {n : ℕ} (es : List (Fin n × Fin n)) : DecidableRel (edgeAdj es) := fun x y => by
  unfold edgeAdj
  infer_instance

/-! ### The algorithm -/

-- five vertices have 120 orderings
#guard (orders (Finset.univ : Finset (Fin 5))).card = 120
-- one run on the path 0 - 1 - 2 - 3 - 4, in the order 1, 0, 3, 2, 4: the vertices 1 and 3
#guard greedy (pathGraph 5).Adj [1, 0, 3, 2, 4] = {1, 3}
-- another run, in the order 0, 4, 2, 1, 3: the vertices 0, 2 and 4
#guard greedy (pathGraph 5).Adj [0, 4, 2, 1, 3] = {0, 2, 4}

/-! ### Paths: the path graph of Mathlib against the closed form `a n` -/

#guard ((List.range 6).map fun k => expGreedy (pathGraph (k + 1)).Adj Finset.univ)
    = [1, 1, 5 / 3, 2, 37 / 15, 26 / 9]
#guard ((List.range 6).map fun k => a (k + 1)) = [1, 1, 5 / 3, 2, 37 / 15, 26 / 9]

/-! ### Other trees: the graph against the recurrence `X` -/

-- the star with three leaves
#guard expGreedy (edgeAdj (n := 4) [(0, 1), (0, 2), (0, 3)]) Finset.univ = 5 / 2
#guard X (node [leaf, leaf, leaf]) = 5 / 2
-- the spider `S(2,2,2)`, the equality case of the theorem
#guard expGreedy (edgeAdj (n := 7) [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)])
    Finset.univ = 117 / 35
#guard X s222 = 117 / 35
-- the same spider as a tree of addresses, rooted at the centre and rooted at a leaf
#guard expGreedy addrAdj
    ({[], [0], [0, 0], [1], [1, 0], [2], [2, 0]} : Finset (List ℕ)) = 117 / 35
#guard expGreedy addrAdj
    ({[], [0], [0, 0], [0, 0, 0], [0, 0, 0, 0], [0, 0, 1], [0, 0, 1, 0]} : Finset (List ℕ))
    = 117 / 35
-- a caterpillar with seven vertices
#guard expGreedy (edgeAdj (n := 7) [(0, 1), (1, 2), (2, 3), (1, 4), (2, 5), (2, 6)])
    Finset.univ = X (node [node [leaf, node [leaf, leaf, leaf]]])

/-! ### The equality case, for the spider written in any way -/

/-- Equality in the theorem for `S(2,2,2)` does not depend on the way the spider is written:
it holds for every rose tree that is the same graph as `s222`. -/
theorem s222_equality_of_rep {V : Type*} [DecidableEq V] {adj : V → V → Prop}
    [DecidableRel adj] (hirr : ∀ v, ¬ adj v v) {S : Finset V} {r r' : V} {t : T}
    (h : Rep adj S r s222) (h' : Rep adj S r' t) :
    (X t : ℝ) - (a t.size : ℝ) = (2 / 105 : ℝ) * (b t : ℝ) := by
  obtain ⟨hX, hs, hb, -, -⟩ := Rep.invariants hirr h h'
  rw [← hX, ← hs, ← hb]
  exact s222_equality

/-- The same, without hypotheses: there is a graph that is `S(2,2,2)`, and every rose tree
that is this graph, with any root, gives equality. -/
theorem s222_equality_any_root :
    ∃ S : Finset (List ℕ), Rep addrAdj S [] s222 ∧ ∀ (r : List ℕ) (t : T),
      Rep addrAdj S r t → (X t : ℝ) - (a t.size : ℝ) = (2 / 105 : ℝ) * (b t : ℝ) := by
  obtain ⟨S, hS⟩ := exists_rep s222
  exact ⟨S, hS, fun r t h => s222_equality_of_rep addrAdj_irrefl hS h⟩

/-! ### Graphs that are not trees (the definitions do not need a tree) -/

-- triangle, four-cycle, two disjoint edges, three isolated vertices
#guard expGreedy (edgeAdj (n := 3) [(0, 1), (1, 2), (2, 0)]) Finset.univ = 1
#guard expGreedy (edgeAdj (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0)]) Finset.univ = 2
#guard expGreedy (edgeAdj (n := 4) [(0, 1), (2, 3)]) Finset.univ = 2
#guard expGreedy (edgeAdj (n := 3) []) Finset.univ = 3

end Leaf

#print axioms Leaf.s222_equality_any_root
