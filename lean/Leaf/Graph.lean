/-
# The theorem for graphs

The modules up to `Main.lean` prove the leaf stability theorem for the function `X`
defined by the first-vertex recurrence on rose trees.  `Random.lean` defines the random
greedy algorithm on a graph and `Bridge.lean` proves that `X t` is the expected size of the
greedy independent set of every graph that *is* the rose tree `t` (the predicate `Rep`).

This module removes the rose trees from the statements.  It proves that every finite tree in
the sense of Mathlib (`SimpleGraph.IsTree`: connected and acyclic) is a rose tree, for any
choice of the root, and that the statistics used in the theorem (number of vertices, number
of leaves, degrees) are the ones of the graph.  The results are then stated for graphs:

* `leaf_stability_graph`: for a tree `G` with `n ≥ 2` vertices and `L` leaves,
  `E(G) - a n ≥ (2/105) (L - 2)`;
* `expGreedy_pathGraph`: `E(P_n) = a n` for the path graph of Mathlib;
* `pathGraph_minimises`, `path_unique_minimiser_graph`: the path minimises `E` among the
  trees with `n` vertices, and a tree with a vertex of degree at least three is above the
  path by at least `2/105`.

Here `E(G) = expGreedy G.Adj Finset.univ` is the average, over all the orderings of the
vertices, of the size of the greedy independent set.

`Rep.invariants` shows that `X` and the statistics of the theorem do not depend on the root
or on the order of the children chosen to write a tree down.

The description of the equality case (the spider `S(2,2,2)`), the fact that a tree with all
degrees at most two is isomorphic to a path graph, and Theorem 1.1 of the paper as a single
statement about graphs are in `Equality.lean`.
-/
import Leaf.Main
import Leaf.Bridge

namespace Leaf

open T

universe u

/-! ## Adding a leaf to a represented tree -/

section AddLeaf

variable {V : Type*}

theorem Rep.root_mem {adj : V → V → Prop} {S : Finset V} {r : V} {t : T}
    (h : Rep adj S r t) : r ∈ S := by
  obtain ⟨ps, hb, -⟩ := rep_iff.mp h
  exact hb.root_mem

/-- If the graph on `S` is a tree, and `v` is a new vertex joined to exactly one vertex `u`
of `S`, then the graph on `S ∪ {v}` is a tree (with the same root). -/
theorem Rep.add_leaf [DecidableEq V] {adj : V → V → Prop} {S : Finset V} {r : V} {t : T}
    (h : Rep adj S r t) :
    ∀ (v u : V), v ∉ S → u ∈ S → (∀ x ∈ S, (adj v x ↔ x = u) ∧ (adj x v ↔ x = u)) →
      ∃ t' : T, Rep adj (insert v S) r t' := by
  induction h with
  | mk S r ps mem root sep rep adj_root ih =>
    intro v u hv hu hadj
    have hrS : r ∈ S := (mem r).mpr (Or.inl rfl)
    have hsub : ∀ p ∈ ps, ∀ y ∈ p.1, y ∈ S :=
      fun p hp y hy => (mem y).mpr (Or.inr ⟨p, hp, hy⟩)
    have hrv : r ≠ v := by
      intro h
      rw [h] at hrS
      exact hv hrS
    by_cases hur : u = r
    · -- the new vertex hangs from the root: one more branch, with a single vertex
      refine ⟨_, Rep.mk (insert v S) r (({v}, v, T.node []) :: ps) ?_ ?_ ?_ ?_ ?_⟩
      · intro x
        rw [Finset.mem_insert, mem]
        constructor
        · rintro (hx | hx | ⟨p, hp, hx⟩)
          · exact Or.inr ⟨_, List.mem_cons_self, Finset.mem_singleton.mpr hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hx⟩
        · rintro (hx | ⟨p, hp, hx⟩)
          · exact Or.inr (Or.inl hx)
          · rcases List.mem_cons.mp hp with hpe | hp
            · rw [hpe] at hx
              exact Or.inl (Finset.mem_singleton.mp hx)
            · exact Or.inr (Or.inr ⟨p, hp, hx⟩)
      · intro p hp
        rcases List.mem_cons.mp hp with hpe | hp
        · rw [hpe]
          exact fun h => hrv (Finset.mem_singleton.mp h)
        · exact root p hp
      · rw [List.pairwise_cons]
        refine ⟨?_, sep⟩
        intro q hq
        refine ⟨Finset.disjoint_singleton_left.mpr fun hvq => hv (hsub q hq v hvq), ?_⟩
        intro x hx y hy
        have hxv : x = v := Finset.mem_singleton.mp hx
        have hyu : y ≠ u := by
          intro h
          rw [h, hur] at hy
          exact root q hq hy
        rw [hxv]
        exact ⟨fun h => hyu ((hadj y (hsub q hq y hy)).1.mp h),
          fun h => hyu ((hadj y (hsub q hq y hy)).2.mp h)⟩
      · intro p hp
        rcases List.mem_cons.mp hp with hpe | hp
        · rw [hpe]
          exact Rep.mk {v} v [] (by simp) (by simp) List.Pairwise.nil (by simp) (by simp)
        · exact rep p hp
      · intro p hp x hx
        rcases List.mem_cons.mp hp with hpe | hp
        · rw [hpe] at hx ⊢
          have hxv : x = v := Finset.mem_singleton.mp hx
          have h1 := hadj r hrS
          rw [hxv]
          exact ⟨⟨fun _ => rfl, fun _ => h1.2.mpr hur.symm⟩,
            ⟨fun _ => rfl, fun _ => h1.1.mpr hur.symm⟩⟩
        · exact adj_root p hp x hx
    · -- the new vertex hangs inside one of the branches
      obtain ⟨p0, hp0, hup0⟩ : ∃ p ∈ ps, u ∈ p.1 := by
        rcases (mem u).mp hu with h | h
        · exact absurd h hur
        · exact h
      obtain ⟨t0, ht0⟩ := ih p0 hp0 v u (fun hvp => hv (hsub p0 hp0 v hvp)) hup0
        (fun x hx => hadj x (hsub p0 hp0 x hx))
      have hroot0 : p0.2.1 ∈ p0.1 := (rep p0 hp0).root_mem
      have hne0 : v ≠ p0.2.1 := by
        intro h
        rw [h] at hv
        exact hv (hsub p0 hp0 _ hroot0)
      have key : ∀ q : Finset V × V × T, (∀ y ∈ q.1, y ∈ S) → Sep adj p0.1 q.1 →
          Sep adj (insert v p0.1) q.1 := by
        intro q hqS hs
        refine ⟨Finset.disjoint_insert_left.mpr ⟨fun hvq => hv (hqS v hvq), hs.1⟩, ?_⟩
        intro x hx y hy
        rcases Finset.mem_insert.mp hx with hxv | hxp
        · have hyu : y ≠ u := by
            intro h
            rw [h] at hy
            exact Finset.disjoint_left.mp hs.1 hup0 hy
          rw [hxv]
          exact ⟨fun h => hyu ((hadj y (hqS y hy)).1.mp h),
            fun h => hyu ((hadj y (hqS y hy)).2.mp h)⟩
        · exact hs.2 x hxp y hy
      obtain ⟨s1, s2, hps⟩ := List.append_of_mem hp0
      subst hps
      obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp sep
      obtain ⟨h4, h5⟩ := List.pairwise_cons.mp h2
      refine ⟨_, Rep.mk (insert v S) r (s1 ++ (insert v p0.1, p0.2.1, t0) :: s2)
        ?_ ?_ ?_ ?_ ?_⟩
      · intro x
        rw [Finset.mem_insert, mem]
        constructor
        · rintro (hx | hx | ⟨p, hp, hx⟩)
          · exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self,
              Finset.mem_insert.mpr (Or.inl hx)⟩
          · exact Or.inl hx
          · rcases List.mem_append.mp hp with hp | hp
            · exact Or.inr ⟨p, List.mem_append_left _ hp, hx⟩
            · rcases List.mem_cons.mp hp with hpe | hp
              · rw [hpe] at hx
                exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self,
                  Finset.mem_insert.mpr (Or.inr hx)⟩
              · exact Or.inr ⟨p, List.mem_append_right _ (List.mem_cons_of_mem _ hp), hx⟩
        · rintro (hx | ⟨p, hp, hx⟩)
          · exact Or.inr (Or.inl hx)
          · rcases List.mem_append.mp hp with hp | hp
            · exact Or.inr (Or.inr ⟨p, List.mem_append_left _ hp, hx⟩)
            · rcases List.mem_cons.mp hp with hpe | hp
              · rw [hpe] at hx
                rcases Finset.mem_insert.mp hx with hx | hx
                · exact Or.inl hx
                · exact Or.inr (Or.inr ⟨p0, List.mem_append_right _ List.mem_cons_self, hx⟩)
              · exact Or.inr (Or.inr
                  ⟨p, List.mem_append_right _ (List.mem_cons_of_mem _ hp), hx⟩)
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact root p (List.mem_append_left _ hp)
        · rcases List.mem_cons.mp hp with hpe | hp
          · rw [hpe]
            intro h
            rcases Finset.mem_insert.mp h with h | h
            · exact hrv h
            · exact root p0 hp0 h
          · exact root p (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
      · rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨h1, ⟨fun q hq => key q
          (hsub q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))) (h4 q hq), h5⟩, ?_⟩
        intro a ha b hb
        rcases List.mem_cons.mp hb with hbe | hb
        · rw [hbe]
          exact (key a (hsub a (List.mem_append_left _ ha))
            (h3 a ha p0 List.mem_cons_self).symm).symm
        · exact h3 a ha b (List.mem_cons_of_mem _ hb)
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact rep p (List.mem_append_left _ hp)
        · rcases List.mem_cons.mp hp with hpe | hp
          · rw [hpe]
            exact ht0
          · exact rep p (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
      · intro p hp x hx
        rcases List.mem_append.mp hp with hp | hp
        · exact adj_root p (List.mem_append_left _ hp) x hx
        · rcases List.mem_cons.mp hp with hpe | hp
          · rw [hpe] at hx ⊢
            rcases Finset.mem_insert.mp hx with hxv | hxp
            · have h6 := hadj r hrS
              rw [hxv]
              exact ⟨⟨fun h => absurd (h6.2.mp h).symm hur, fun h => absurd h hne0⟩,
                ⟨fun h => absurd (h6.1.mp h).symm hur, fun h => absurd h hne0⟩⟩
            · exact adj_root p0 hp0 x hxp
          · exact adj_root p (List.mem_append_right _ (List.mem_cons_of_mem _ hp)) x hx

end AddLeaf

/-! ## Every finite tree of Mathlib is a rose tree -/

section IsTree

/-- Induction on the number of vertices: remove a leaf different from the root. -/
theorem exists_rep_of_isTree_aux (n : ℕ) :
    ∀ (V : Type u) [Finite V] (G : SimpleGraph V), Nat.card V ≤ n → G.IsTree → ∀ r : V,
      ∃ (S : Finset V) (t : T), (∀ x, x ∈ S) ∧ Rep G.Adj S r t := by
  induction n with
  | zero =>
    intro V _ G hn hG r
    have : Nonempty V := ⟨r⟩
    have := Nat.card_pos (α := V)
    omega
  | succ n ih =>
    intro V _ G hn hG r
    classical
    rcases subsingleton_or_nontrivial V with hs | hnt
    · exact ⟨{r}, T.node [], fun x => Finset.mem_singleton.mpr (Subsingleton.elim x r),
        Rep.mk {r} r [] (by simp) (by simp) List.Pairwise.nil (by simp) (by simp)⟩
    · have := Fintype.ofFinite V
      obtain ⟨u1, u2, hne, hd1, hd2⟩ := hG.exists_ne_and_degree_eq_one
      obtain ⟨v, hvr, hdv⟩ : ∃ v, v ≠ r ∧ G.degree v = 1 := by
        by_cases h : u1 = r
        · exact ⟨u2, fun h2 => hne (h.trans h2.symm), hd2⟩
        · exact ⟨u1, h, hd1⟩
      obtain ⟨u, huv, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdv
      have hT' : (G.induce ({v}ᶜ : Set V)).IsTree :=
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdv, hG.isAcyclic.induce _⟩
      have hcard : Nat.card ↥({v}ᶜ : Set V) < Nat.card V :=
        Finite.card_subtype_lt (x := v) (by simp)
      obtain ⟨S', t', hall, hrep⟩ := ih ↥({v}ᶜ : Set V) (G.induce ({v}ᶜ : Set V))
        (by omega) hT' ⟨r, by simpa using hvr.symm⟩
      have hmap := hrep.map (adj' := G.Adj) Subtype.val Subtype.val_injective
        (fun x y => Iff.rfl)
      have hvS : v ∉ S'.image Subtype.val := by
        intro h
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
        have hx2 := x.2
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx2
        exact hx2 hx
      have huS : u ∈ S'.image Subtype.val :=
        Finset.mem_image.mpr ⟨⟨u, by simpa using huv.ne'⟩, hall _, rfl⟩
      have hadj : ∀ x ∈ S'.image Subtype.val, (G.Adj v x ↔ x = u) ∧ (G.Adj x v ↔ x = u) := by
        intro x _
        have h1 : G.Adj v x ↔ x = u := ⟨fun h => huniq x h, fun h => by rw [h]; exact huv⟩
        exact ⟨h1, by rw [G.adj_comm]; exact h1⟩
      obtain ⟨t, ht⟩ := hmap.add_leaf v u hvS huS hadj
      refine ⟨insert v (S'.image Subtype.val), t, ?_, ht⟩
      intro x
      by_cases hx : x = v
      · rw [hx]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨x, by simpa using hx⟩, hall _, rfl⟩)

/-- **Every finite tree is a rose tree.**  If `G` is a tree in the sense of Mathlib, then for
every vertex `r` there is a rose tree `t` such that `G`, rooted at `r`, is `t`. -/
theorem exists_rep_of_isTree {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) : ∃ t : T, Rep G.Adj Finset.univ r t := by
  obtain ⟨S, t, hall, h⟩ := exists_rep_of_isTree_aux (Nat.card V) V G le_rfl hG r
  rw [Finset.eq_univ_of_forall hall] at h
  exact ⟨t, h⟩

end IsTree

/-! ## Degrees -/

section Degree

variable {V : Type*} [DecidableEq V]

/-- The neighbours of the root are the roots of the branches. -/
theorem Branches.card_nbrs {adj : V → V → Prop} [DecidableRel adj] {S : Finset V} {r : V}
    {ps : List (Finset V × V × T)} (h : Branches adj S r ps) (hirr : ¬ adj r r) :
    (S.filter fun x => adj r x).card = ps.length := by
  have hroot : ∀ p ∈ ps, p.2.1 ∈ p.1 := fun p hp => (h.rep p hp).root_mem
  have hnd : (ps.map fun p => p.2.1).Nodup := by
    show List.Pairwise (fun a b => a ≠ b) (ps.map fun p => p.2.1)
    rw [List.pairwise_map]
    refine h.sep.imp_of_mem ?_
    intro p q hp hq hs heq
    have hq' := hroot q hq
    rw [← heq] at hq'
    exact Finset.disjoint_left.mp hs.1 (hroot p hp) hq'
  have he : (S.filter fun x => adj r x) = (ps.map fun p => p.2.1).toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hxS, hax⟩
      rcases (h.mem x).mp hxS with hx | ⟨p, hp, hx⟩
      · rw [hx] at hax
        exact absurd hax hirr
      · exact ⟨p, hp, ((h.adj_root p hp x hx).1.mp hax).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨h.subset hp (hroot p hp), (h.adj_root p hp _ (hroot p hp)).1.mpr rfl⟩
  rw [he, List.toFinset_card_of_nodup hnd, List.length_map]

/-- A sum over the vertices of a function of the degree is the corresponding sum over the
views of the rose tree. -/
theorem Rep.sum_degree {M : Type*} [AddCommMonoid M] {adj : V → V → Prop} [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) {S : Finset V} {r : V} {t : T} (h : Rep adj S r t) (f : ℕ → M) :
    ∑ v ∈ S, f ((S.filter fun x => adj v x).card)
      = ((views [] t).map fun bs => f bs.length).sum := by
  obtain ⟨ps, hb, rfl⟩ := rep_iff.mp h
  rw [hb.sum_eq]
  exact sum_views (adj := adj) (S := S) (fun v => f ((S.filter fun x => adj v x).card))
    (fun bs => f bs.length)
    (fun v qs hq => by
      show f _ = f _
      rw [hq.card_nbrs (hirr v), List.length_map])
    (T.node (ps.map fun p => p.2.2)) [] r ps [] (by simpa using hb) (by rw [children_node]) rfl

/-- The quantities of the theorem do not depend on the way the tree is written: two rose
trees that are the same graph, with any roots and the children in any order, have the same
`X`, the same size, branching excess, number of leaves and number of branch vertices. -/
theorem Rep.invariants {adj : V → V → Prop} [DecidableRel adj] (hirr : ∀ v, ¬ adj v v)
    {S : Finset V} {r r' : V} {t t' : T} (h : Rep adj S r t) (h' : Rep adj S r' t') :
    X t = X t' ∧ t.size = t'.size ∧ b t = b t' ∧ leaves t = leaves t' ∧
      nbranch t = nbranch t' := by
  refine ⟨X_eq_of_rep adj h h', ?_, ?_, ?_, ?_⟩
  · rw [← h.card_eq, ← h'.card_eq]
  · exact (h.sum_degree hirr fun d => d - 2).symm.trans (h'.sum_degree hirr fun d => d - 2)
  · exact (h.sum_degree hirr fun d => if d = 1 then 1 else 0).symm.trans
      (h'.sum_degree hirr fun d => if d = 1 then 1 else 0)
  · exact (h.sum_degree hirr w3).symm.trans (h'.sum_degree hirr w3)

end Degree

/-! ## The statements for graphs -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem degree_eq_card_filter (v : V) :
    G.degree v = (Finset.univ.filter fun x => G.Adj v x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

/-- A finite tree, as a graph, is a rose tree `t` with the same number of vertices, the same
number of leaves, the same degrees, and `X t` is the expected size of the random greedy
independent set of the graph. -/
theorem exists_tree_data (hG : G.IsTree) :
    ∃ t : T, expGreedy G.Adj Finset.univ = X t ∧ t.size = Fintype.card V ∧
      leaves t = (Finset.univ.filter fun v => G.degree v = 1).card ∧
      b t = ∑ v, (G.degree v - 2) ∧
      nbranch t = (Finset.univ.filter fun v => 3 ≤ G.degree v).card := by
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨t, ht⟩ := exists_rep_of_isTree G hG r
  have hsum := fun f : ℕ → ℕ => ht.sum_degree (fun _ => G.irrefl) f
  refine ⟨t, expGreedy_eq_X G.Adj ht, ?_, ?_, ?_, ?_⟩
  · rw [← ht.card_eq, Finset.card_univ]
  · have h1 : ∑ v, (if (Finset.univ.filter fun x => G.Adj v x).card = 1 then 1 else 0)
        = leaves t := hsum fun d => if d = 1 then 1 else 0
    rw [← h1, Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ => by rw [degree_eq_card_filter]
  · have h1 : ∑ v, ((Finset.univ.filter fun x => G.Adj v x).card - 2) = b t :=
      hsum fun d => d - 2
    rw [← h1]
    exact Finset.sum_congr rfl fun v _ => by rw [degree_eq_card_filter]
  · have h1 : ∑ v, w3 (Finset.univ.filter fun x => G.Adj v x).card = nbranch t := hsum w3
    rw [← h1, Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ => by rw [degree_eq_card_filter, w3]

/-- **Leaf stability theorem, for graphs, with the branching excess.**  For every finite tree
`G`, `E(G) - a n ≥ (2/105) ∑_v (deg v - 2)⁺`. -/
theorem leaf_stability_excess_graph (hG : G.IsTree) :
    (2 / 105 : ℝ) * ((∑ v, (G.degree v - 2) : ℕ) : ℝ)
      ≤ ((expGreedy G.Adj Finset.univ : ℚ) : ℝ) - (a (Fintype.card V) : ℝ) := by
  obtain ⟨t, hX, hsize, -, hb, -⟩ := exists_tree_data G hG
  rw [hX, ← hsize, ← hb]
  exact leaf_stability_excess t

/-- **Leaf stability theorem, for graphs.**  For every finite tree `G` with `n ≥ 2` vertices
and `L` leaves (vertices of degree one), the expected size of the random greedy independent
set satisfies `E(G) - a n ≥ (2/105) (L - 2)`, where `a n` is the value for the path. -/
theorem leaf_stability_graph (hG : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    (2 / 105 : ℝ) * (((Finset.univ.filter fun v => G.degree v = 1).card : ℝ) - 2)
      ≤ ((expGreedy G.Adj Finset.univ : ℚ) : ℝ) - (a (Fintype.card V) : ℝ) := by
  obtain ⟨t, hX, hsize, hleaves, -, -⟩ := exists_tree_data G hG
  rw [hX, ← hsize, ← hleaves]
  exact leaf_stability t (by omega)

/-- A tree with all degrees at most two has `E(G) = a n`. -/
theorem expGreedy_of_degree_le_two (hG : G.IsTree) (hdeg : ∀ v, G.degree v ≤ 2) :
    expGreedy G.Adj Finset.univ = a (Fintype.card V) := by
  obtain ⟨t, hX, hsize, -, -, hbr⟩ := exists_tree_data G hG
  have h0 : nbranch t = 0 := by
    rw [hbr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    have := hdeg v
    omega
  rw [hX, ← hsize]
  exact X_path t h0

/-- A tree with a vertex of degree at least three is above the path by at least `2/105`. -/
theorem path_unique_minimiser_graph (hG : G.IsTree) {v : V} (hv : 3 ≤ G.degree v) :
    (a (Fintype.card V) : ℝ) + 2 / 105 ≤ ((expGreedy G.Adj Finset.univ : ℚ) : ℝ) := by
  obtain ⟨t, hX, hsize, -, -, hbr⟩ := exists_tree_data G hG
  have h1 : 1 ≤ nbranch t := by
    rw [hbr]
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  rw [hX, ← hsize]
  exact path_unique_minimiser t h1

end Graph

/-! ## The path graph of Mathlib -/

section PathGraph

theorem pathGraph_degree_le_two (n : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj]
    (v : Fin n) : (SimpleGraph.pathGraph n).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_contra hcon
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (not_le.mp hcon)
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hx hy hz
  have h1 : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  have h2 : (x : ℕ) ≠ z := fun h => hxz (Fin.ext h)
  have h3 : (y : ℕ) ≠ z := fun h => hyz (Fin.ext h)
  omega

/-- **The path.**  The expected size of the random greedy independent set of the path graph
with `n + 1` vertices is `a (n + 1)`. -/
theorem expGreedy_pathGraph (n : ℕ) [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj] :
    expGreedy (SimpleGraph.pathGraph (n + 1)).Adj Finset.univ = a (n + 1) := by
  have h := expGreedy_of_degree_le_two (SimpleGraph.pathGraph (n + 1))
    (SimpleGraph.isTree_pathGraph_add_one n) (pathGraph_degree_le_two (n + 1))
  rw [Fintype.card_fin] at h
  exact h

/-- **The path minimises.**  Among the trees with `n + 1` vertices, the path graph has the
smallest expected greedy independent set. -/
theorem pathGraph_minimises {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (n : ℕ) (hn : Fintype.card V = n + 1)
    [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj] :
    expGreedy (SimpleGraph.pathGraph (n + 1)).Adj Finset.univ
      ≤ expGreedy G.Adj Finset.univ := by
  have h := leaf_stability_excess_graph G hG
  rw [hn] at h
  have h0 : (0 : ℝ) ≤ ((∑ v, (G.degree v - 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((a (n + 1) : ℚ) : ℝ) ≤ ((expGreedy G.Adj Finset.univ : ℚ) : ℝ) := by nlinarith
  rw [expGreedy_pathGraph]
  exact_mod_cast h1

end PathGraph

end Leaf

#print axioms Leaf.exists_rep_of_isTree
#print axioms Leaf.Rep.invariants
#print axioms Leaf.leaf_stability_graph
#print axioms Leaf.leaf_stability_excess_graph
#print axioms Leaf.expGreedy_pathGraph
#print axioms Leaf.pathGraph_minimises
#print axioms Leaf.path_unique_minimiser_graph
#print axioms Leaf.expGreedy_of_degree_le_two
