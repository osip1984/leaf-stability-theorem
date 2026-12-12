/-
The bridge between the random greedy algorithm and the recurrence that defines `X`.

`Greedy.lean` *defines* `X t` by the first-vertex recurrence (Lemma 2.1 of the paper).
Here that recurrence is proved to compute what the paper says it computes: the expected size
of the independent set produced by the greedy algorithm when the vertices of the tree are
processed in a uniformly random order (`expGreedy`, defined in `Random.lean` for an arbitrary
finite graph, without reference to trees or to `X`).

A rose tree `t : T` is only a way of writing a tree down, so the statement needs a graph.
`Rep adj S r t` says that the graph induced by the relation `adj` on the finite vertex set
`S` is the tree `t`, with the vertex `r` at the root: `S` consists of `r` and of one part for
each child of the root; each part is, recursively, a copy of that child, rooted at a vertex
adjacent to `r`; and there are no other edges, neither between `r` and the rest of a part nor
between two parts.

Main results.

* `expGreedy_eq_X`: if `Rep adj S r t`, then `expGreedy adj S = X t`.  The vertex type and
  the relation are arbitrary.
* `exists_rep`: every rose tree is represented in this sense by a graph (on the vertex type
  `List ℕ`, a vertex being named by the indices of the children on the way from the root).

* `X_eq_of_rep`: two rose trees that are the same graph (with any roots, and the children in
  any order) have the same `X`.

Together: `X t` is the expected size of the random greedy independent set of the tree `t`.

The link with Mathlib's `SimpleGraph.IsTree` (every finite tree in that sense is represented
by a rose tree) and the statements of the theorem for graphs are in `Graph.lean`.
-/
import Leaf.Greedy
import Leaf.Random

namespace Leaf

open T

/-! ## Lists -/

theorem splits_map {α β : Type*} (f : α → β) (l : List α) :
    splits (l.map f) = (splits l).map fun p => (p.1.map f, f p.2.1, p.2.2.map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [splits_cons, ih, List.map_map, Function.comp_def]

theorem mem_mid {α : Type*} {pre post : List α} {x p : α} (h : p ∈ pre ++ post) :
    p ∈ pre ++ x :: post := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem pairwise_mid {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a)
    {pre post : List α} {x : α} (h : (pre ++ x :: post).Pairwise R) :
    (pre ++ post).Pairwise R ∧ ∀ p ∈ pre ++ post, R x p := by
  rw [List.pairwise_append, List.pairwise_cons] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  refine ⟨List.pairwise_append.mpr
    ⟨h1, h3, fun a ha b hb => h4 a ha b (List.mem_cons_of_mem _ hb)⟩, ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hR _ _ (h4 p hp x List.mem_cons_self)
  · exact h2 p hp

/-! ## Graphs that are a given tree -/

section Rep

variable {V : Type*}

/-- Two sets of vertices are separated: they are disjoint and no edge joins them. -/
def Sep (adj : V → V → Prop) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ adj x y ∧ ¬ adj y x

theorem Sep.symm {adj : V → V → Prop} {A B : Finset V} (h : Sep adj A B) : Sep adj B A :=
  ⟨h.1.symm, fun x hx y hy => ⟨(h.2 y hy x hx).2, (h.2 y hy x hx).1⟩⟩

theorem Sep.mono {adj : V → V → Prop} {A B A' B' : Finset V} (h : Sep adj A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : Sep adj A' B' :=
  ⟨Finset.disjoint_of_subset_left hA (Finset.disjoint_of_subset_right hB h.1),
    fun x hx y hy => h.2 x (hA hx) y (hB hy)⟩

/-- `Rep adj S r t`: the graph induced by `adj` on the vertex set `S` is the tree `t`, with
the vertex `r` at the root.  The list `ps` gives, for each child of the root, the vertex set
of the corresponding branch, the root of that branch, and the child itself. -/
inductive Rep (adj : V → V → Prop) : Finset V → V → T → Prop
  | mk (S : Finset V) (r : V) (ps : List (Finset V × V × T))
      (mem : ∀ x, x ∈ S ↔ x = r ∨ ∃ p ∈ ps, x ∈ p.1)
      (root : ∀ p ∈ ps, r ∉ p.1)
      (sep : ps.Pairwise fun p q => Sep adj p.1 q.1)
      (rep : ∀ p ∈ ps, Rep adj p.1 p.2.1 p.2.2)
      (adj_root : ∀ p ∈ ps, ∀ x ∈ p.1, (adj r x ↔ x = p.2.1) ∧ (adj x r ↔ x = p.2.1)) :
      Rep adj S r (T.node (ps.map fun p => p.2.2))

/-- `Branches adj S r ps`: in the graph induced on `S`, which is a tree, the branches at the
vertex `r` are the parts listed in `ps` (vertex set, root, shape). -/
structure Branches (adj : V → V → Prop) (S : Finset V) (r : V)
    (ps : List (Finset V × V × T)) : Prop where
  mem : ∀ x, x ∈ S ↔ x = r ∨ ∃ p ∈ ps, x ∈ p.1
  root : ∀ p ∈ ps, r ∉ p.1
  sep : ps.Pairwise fun p q => Sep adj p.1 q.1
  rep : ∀ p ∈ ps, Rep adj p.1 p.2.1 p.2.2
  adj_root : ∀ p ∈ ps, ∀ x ∈ p.1, (adj r x ↔ x = p.2.1) ∧ (adj x r ↔ x = p.2.1)

theorem rep_iff {adj : V → V → Prop} {S : Finset V} {r : V} {t : T} :
    Rep adj S r t ↔ ∃ ps, Branches adj S r ps ∧ t = T.node (ps.map fun p => p.2.2) := by
  constructor
  · intro h
    cases h with
    | mk _ _ ps mem root sep rep adj_root =>
      exact ⟨ps, ⟨mem, root, sep, rep, adj_root⟩, rfl⟩
  · rintro ⟨ps, hB, rfl⟩
    exact Rep.mk S r ps hB.mem hB.root hB.sep hB.rep hB.adj_root

namespace Branches

variable {adj : V → V → Prop} {S : Finset V} {r : V} {ps : List (Finset V × V × T)}

theorem root_mem (h : Branches adj S r ps) : r ∈ S := (h.mem r).mpr (Or.inl rfl)

theorem subset (h : Branches adj S r ps) {p : Finset V × V × T} (hp : p ∈ ps) : p.1 ⊆ S :=
  fun x hx => (h.mem x).mpr (Or.inr ⟨p, hp, hx⟩)

theorem disj (h : Branches adj S r ps) :
    (ps.map fun p => p.1).Pairwise fun A B => Disjoint A B := by
  rw [List.pairwise_map]
  exact h.sep.imp fun hs => hs.1

theorem cross (h : Branches adj S r ps) :
    (ps.map fun p => p.1).Pairwise fun A B => ∀ x ∈ A, ∀ y ∈ B, ¬ adj x y ∧ ¬ adj y x := by
  rw [List.pairwise_map]
  exact h.sep.imp fun hs => hs.2

variable [DecidableEq V]

theorem erase_eq (h : Branches adj S r ps) : S.erase r = lunion (ps.map fun p => p.1) := by
  ext x
  rw [Finset.mem_erase, h.mem, mem_lunion]
  constructor
  · rintro ⟨hne, hx | ⟨p, hp, hx⟩⟩
    · exact absurd hx hne
    · exact ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩
  · rintro ⟨A, hA, hx⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
    exact ⟨fun hxr => h.root p hp (hxr ▸ hx), Or.inr ⟨p, hp, hx⟩⟩

theorem sum_eq {M : Type*} [AddCommMonoid M] (h : Branches adj S r ps) (F : V → M) :
    ∑ v ∈ S, F v = F r + (ps.map fun p => ∑ v ∈ p.1, F v).sum := by
  have e : (ps.map fun p => ∑ v ∈ p.1, F v)
      = (ps.map fun p => p.1).map fun A => ∑ v ∈ A, F v := by
    rw [List.map_map]
    rfl
  rw [e, ← sum_lunion _ h.disj, ← h.erase_eq, ← Finset.sum_insert (Finset.notMem_erase r S),
    Finset.insert_erase h.root_mem]

/-- Removing one branch at `r` leaves a tree with the remaining branches. -/
theorem remove {pre post : List (Finset V × V × T)} {x : Finset V × V × T}
    (h : Branches adj S r (pre ++ x :: post)) : Branches adj (S \ x.1) r (pre ++ post) := by
  obtain ⟨hsep, hx⟩ := pairwise_mid (R := fun p q : Finset V × V × T => Sep adj p.1 q.1)
    (fun _ _ hs => Sep.symm hs) h.sep
  have hxmem : x ∈ pre ++ x :: post := List.mem_append_right _ List.mem_cons_self
  refine ⟨?_, fun p hp => h.root p (mem_mid hp), hsep, fun p hp => h.rep p (mem_mid hp),
    fun p hp => h.adj_root p (mem_mid hp)⟩
  intro y
  rw [Finset.mem_sdiff, h.mem]
  constructor
  · rintro ⟨hy | ⟨p, hp, hy⟩, hnx⟩
    · exact Or.inl hy
    · rcases List.mem_append.mp hp with hp | hp
      · exact Or.inr ⟨p, List.mem_append_left _ hp, hy⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact absurd hy hnx
        · exact Or.inr ⟨p, List.mem_append_right _ hp, hy⟩
  · rintro (hy | ⟨p, hp, hy⟩)
    · exact ⟨Or.inl hy, fun hyx => h.root x hxmem (hy ▸ hyx)⟩
    · exact ⟨Or.inr ⟨p, mem_mid hp, hy⟩,
        fun hyx => Finset.disjoint_left.mp (hx p hp).1 hyx hy⟩

/-- **Re-rooting along an edge.** If `rc` is the root of one of the branches at `r`, then the
branches at `rc` are the branches below `rc` and one more: the rest of the tree, rooted at
`r`. -/
theorem rotate {pre post : List (Finset V × V × T)} {Sc : Finset V} {rc : V} {c : T}
    {psc : List (Finset V × V × T)}
    (h : Branches adj S r (pre ++ (Sc, rc, c) :: post)) (hc : Branches adj Sc rc psc) :
    Branches adj S rc
      (psc ++ [(S \ Sc, r, T.node ((pre ++ post).map fun p => p.2.2))]) := by
  have hxmem : (Sc, rc, c) ∈ pre ++ (Sc, rc, c) :: post :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨-, hx⟩ := pairwise_mid (R := fun p q : Finset V × V × T => Sep adj p.1 q.1)
    (fun _ _ hs => Sep.symm hs) h.sep
  have hrem : Branches adj (S \ Sc) r (pre ++ post) := h.remove
  have hrcS : rc ∈ Sc := hc.root_mem
  have hsub : Sc ⊆ S := h.subset hxmem
  have hroot : ∀ y ∈ Sc, (adj r y ↔ y = rc) ∧ (adj y r ↔ y = rc) := h.adj_root _ hxmem
  -- the vertices outside `Sc`, other than `r`, are not adjacent to any vertex of `Sc`
  have hout : ∀ y ∈ S \ Sc, y ≠ r → ∀ z ∈ Sc, ¬ adj z y ∧ ¬ adj y z := by
    intro y hy hyr z hz
    rcases (hrem.mem y).mp hy with hy' | ⟨p, hp, hyp⟩
    · exact absurd hy' hyr
    · exact (hx p hp).2 z hz y hyp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      by_cases hyc : y ∈ Sc
      · rcases (hc.mem y).mp hyc with hy' | ⟨p, hp, hyp⟩
        · exact Or.inl hy'
        · exact Or.inr ⟨p, List.mem_append_left _ hp, hyp⟩
      · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl),
          Finset.mem_sdiff.mpr ⟨hy, hyc⟩⟩
    · rintro (hy | ⟨p, hp, hyp⟩)
      · exact hy ▸ hsub hrcS
      · rcases List.mem_append.mp hp with hp | hp
        · exact hsub (hc.subset hp hyp)
        · rw [List.mem_singleton] at hp
          subst hp
          exact (Finset.mem_sdiff.mp hyp).1
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hc.root p hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact fun hmem => (Finset.mem_sdiff.mp hmem).2 hrcS
  · rw [List.pairwise_append]
    refine ⟨hc.sep, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    have haS : a.1 ⊆ Sc := hc.subset ha
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro y hya hyb
      exact (Finset.mem_sdiff.mp hyb).2 (haS hya)
    · intro y hya z hz
      rcases eq_or_ne z r with hzr | hzr
      · have hne : y ≠ rc := fun e => hc.root a ha (e ▸ hya)
        have h3 := hroot y (haS hya)
        rw [hzr]
        exact ⟨fun hadj => hne (h3.2.mp hadj), fun hadj => hne (h3.1.mp hadj)⟩
      · exact hout z hz hzr y (haS hya)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hc.rep p hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact rep_iff.mpr ⟨pre ++ post, hrem, rfl⟩
  · intro p hp y hy
    rcases List.mem_append.mp hp with hp | hp
    · exact hc.adj_root p hp y hy
    · rw [List.mem_singleton] at hp
      subst hp
      rcases eq_or_ne y r with hyr | hyr
      · have h3 := hroot rc hrcS
        rw [hyr]
        exact ⟨⟨fun _ => rfl, fun _ => h3.2.mpr rfl⟩, ⟨fun _ => rfl, fun _ => h3.1.mpr rfl⟩⟩
      · have h3 := hout y hy hyr rc hrcS
        exact ⟨⟨fun hadj => absurd hadj h3.1, fun e => absurd e hyr⟩,
          ⟨fun hadj => absurd hadj h3.2, fun e => absurd e hyr⟩⟩

/-- Deleting `r` and its neighbours leaves the branches without their roots. -/
theorem del_eq [DecidableRel adj] (h : Branches adj S r ps) :
    del adj S r = lunion (ps.map fun p => p.1.erase p.2.1) := by
  ext y
  rw [del, Finset.mem_filter, Finset.mem_erase, h.mem, mem_lunion]
  constructor
  · rintro ⟨⟨hne, hy | ⟨p, hp, hy⟩⟩, hnadj⟩
    · exact absurd hy hne
    · refine ⟨p.1.erase p.2.1, List.mem_map.mpr ⟨p, hp, rfl⟩, Finset.mem_erase.mpr ⟨?_, hy⟩⟩
      intro e
      exact hnadj ((h.adj_root p hp y hy).1.mpr e)
  · rintro ⟨A, hA, hy⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
    rw [Finset.mem_erase] at hy
    refine ⟨⟨fun e => h.root p hp (e ▸ hy.2), Or.inr ⟨p, hp, hy.2⟩⟩, ?_⟩
    intro hadj
    exact hy.1 ((h.adj_root p hp y hy.2).1.mp hadj)

end Branches

variable [DecidableEq V]

/-- A graph that is the tree `t` has as many vertices as `t`. -/
theorem Rep.card_eq {adj : V → V → Prop} {S : Finset V} {r : V} {t : T}
    (h : Rep adj S r t) : S.card = t.size := by
  induction h with
  | mk S r ps mem root sep rep adj_root ih =>
    have hB : Branches adj S r ps := ⟨mem, root, sep, rep, adj_root⟩
    have e : (ps.map fun p => p.1.card) = ps.map fun p => p.2.2.size :=
      List.map_congr_left fun p hp => ih p hp
    have e1 : ((ps.map fun p => p.1).map Finset.card) = ps.map fun p => p.1.card := by
      rw [List.map_map]
      rfl
    have e2 : ((ps.map fun p => p.2.2).map size) = ps.map fun p => p.2.2.size := by
      rw [List.map_map]
      rfl
    rw [← Finset.insert_erase hB.root_mem,
      Finset.card_insert_of_notMem (Finset.notMem_erase r S), hB.erase_eq,
      card_lunion _ hB.disj, size_node, e1, e2, e, add_comm]

/-! ## The sum over the vertices follows `views` -/

/-- Let `S` be a tree, written as `t` with the extra branches `up` at the root `r`.  A sum
over the vertices of `t` of a quantity `F v` that depends only on the branches at `v` is the
sum of that quantity over the list `views up t`. -/
theorem sum_views {M : Type*} [AddCommMonoid M] {adj : V → V → Prop} {S : Finset V}
    (F : V → M) (g : List T → M)
    (hFg : ∀ v ps, Branches adj S v ps → F v = g (ps.map fun p => p.2.2)) (t : T) :
    ∀ (up : List T) (r : V) (ps pu : List (Finset V × V × T)),
      Branches adj S r (ps ++ pu) → (ps.map fun p => p.2.2) = t.children →
      (pu.map fun p => p.2.2) = up →
      F r + (ps.map fun p => ∑ v ∈ p.1, F v).sum = ((views up t).map g).sum := by
  induction t using T.ind with
  | h cs ih =>
    intro up r ps pu hB hps hpu
    rw [children_node] at hps
    subst hps hpu
    rw [views_node, List.map_cons, List.sum_cons, sum_map_flatMap]
    have h0 : F r = g ((ps.map fun p => p.2.2) ++ pu.map fun p => p.2.2) := by
      rw [hFg r _ hB, List.map_append]
    rw [h0]
    congr 1
    rw [splits_map, List.map_map, ← sum_mid_splits ps fun p => ∑ v ∈ p.1, F v]
    congr 1
    apply List.map_congr_left
    intro q hq
    show ∑ v ∈ q.2.1.1, F v
      = ((views [T.node (q.1.map (fun p => p.2.2)
          ++ (q.2.2.map (fun p => p.2.2) ++ pu.map fun p => p.2.2))] q.2.1.2.2).map g).sum
    have hqeq := mem_splits hq
    have hxmem : q.2.1 ∈ ps := mid_mem_of_mem_splits hq
    obtain ⟨psc, hBc, hc⟩ := rep_iff.mp (hB.rep q.2.1 (List.mem_append_left _ hxmem))
    have hB' : Branches adj S r (q.1 ++ (q.2.1.1, q.2.1.2.1, q.2.1.2.2) :: (q.2.2 ++ pu)) := by
      have e : q.1 ++ (q.2.1.1, q.2.1.2.1, q.2.1.2.2) :: (q.2.2 ++ pu) = ps ++ pu := by
        rw [← hqeq]
        simp
      rw [e]
      exact hB
    have hrot := Branches.rotate hB' hBc
    have h1 := ih q.2.1.2.2 (List.mem_map.mpr ⟨q.2.1, hxmem, rfl⟩)
      [T.node ((q.1 ++ (q.2.2 ++ pu)).map fun p => p.2.2)] q.2.1.2.1 psc
      [(S \ q.2.1.1, r, T.node ((q.1 ++ (q.2.2 ++ pu)).map fun p => p.2.2))] hrot
      (by rw [hc, children_node]) rfl
    rw [hBc.sum_eq F, h1, List.map_append, List.map_append]

/-! ## The recurrence computes the expectation -/

section Main

variable (adj : V → V → Prop) [DecidableRel adj]

/-- The expected greedy size on a branch without its root, given the statement for smaller
trees. -/
theorem expGreedy_erase_root (n : ℕ)
    (IH : ∀ (S' : Finset V) (r' : V) (γ : T), Rep adj S' r' γ → γ.size < n →
      expGreedy adj S' = X γ)
    {P : Finset V} {rp : V} {β : T} (h : Rep adj P rp β) (hβ : β.size ≤ n) :
    expGreedy adj (P.erase rp) = (β.children.map X).sum := by
  obtain ⟨qs, hB, rfl⟩ := rep_iff.mp h
  rw [hB.erase_eq, expGreedy_lunion adj _ hB.disj hB.cross, children_node, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro q hq
  exact IH q.1 q.2.1 q.2.2 (hB.rep q hq)
    (lt_of_lt_of_le (size_lt_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)) hβ)

/-- The expected greedy size on what is left when a vertex and its neighbours are deleted,
given the statement for smaller trees. -/
theorem expGreedy_del (n : ℕ)
    (IH : ∀ (S' : Finset V) (r' : V) (γ : T), Rep adj S' r' γ → γ.size < n →
      expGreedy adj S' = X γ)
    {S : Finset V} {v : V} {ps : List (Finset V × V × T)} (h : Branches adj S v ps)
    (hn : S.card ≤ n) :
    expGreedy adj (del adj S v) = (((ps.map fun p => p.2.2).flatMap children).map X).sum := by
  have hd : (ps.map fun p => p.1.erase p.2.1).Pairwise fun A B => Disjoint A B := by
    rw [List.pairwise_map]
    exact h.sep.imp fun hs => (hs.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)).1
  have hx : (ps.map fun p => p.1.erase p.2.1).Pairwise
      fun A B => ∀ x ∈ A, ∀ y ∈ B, ¬ adj x y ∧ ¬ adj y x := by
    rw [List.pairwise_map]
    exact h.sep.imp fun hs => (hs.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)).2
  rw [h.del_eq, expGreedy_lunion adj _ hd hx, sum_map_flatMap, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact expGreedy_erase_root adj n IH (h.rep p hp)
    (by rw [← (h.rep p hp).card_eq]; exact (Finset.card_le_card (h.subset hp)).trans hn)

theorem expGreedy_eq_X_aux (n : ℕ) :
    ∀ (S : Finset V) (r : V) (t : T), Rep adj S r t → t.size ≤ n → expGreedy adj S = X t := by
  induction n with
  | zero =>
    intro S r t _ ht
    have := size_pos t
    omega
  | succ n IHn =>
    intro S r t h ht
    have IH : ∀ (S' : Finset V) (r' : V) (γ : T), Rep adj S' r' γ → γ.size < n + 1 →
        expGreedy adj S' = X γ :=
      fun S' r' γ h' hγ => IHn S' r' γ h' (by omega)
    have hcard := h.card_eq
    have hS : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact size_pos t)
    obtain ⟨ps, hB, ht'⟩ := rep_iff.mp h
    have hB0 : Branches adj S r (ps ++ []) := by
      rw [List.append_nil]
      exact hB
    have hsum := sum_views (adj := adj) (S := S) (fun v => expGreedy adj (del adj S v))
      (fun bs => ((bs.flatMap children).map X).sum)
      (fun v ps' hB' => expGreedy_del adj (n + 1) IH hB' (by rw [hcard]; exact ht))
      t [] r ps [] hB0 (by rw [ht', children_node]) rfl
    have hsum' := (hB.sum_eq (fun v => expGreedy adj (del adj S v))).trans hsum
    have hcs : csum t X = ((views [] t).map fun bs => ((bs.flatMap children).map X).sum).sum := by
      unfold csum comps
      rw [List.map_map]
      rfl
    rw [expGreedy_rec adj hS, X_eq, hcard, hsum', hcs]

/-- **The recurrence computes the expectation.**  If the graph induced by `adj` on `S` is
the tree `t`, then the expected size of the greedy independent set of that graph, for a
uniformly random order of the vertices, is `X t`. -/
theorem expGreedy_eq_X {S : Finset V} {r : V} {t : T} (h : Rep adj S r t) :
    expGreedy adj S = X t :=
  expGreedy_eq_X_aux adj t.size S r t h le_rfl

/-- `X` does not depend on the way the tree is written: two rose trees that are the same
graph, with any roots and the children in any order, have the same `X`. -/
theorem X_eq_of_rep {S : Finset V} {r r' : V} {t t' : T} (h : Rep adj S r t)
    (h' : Rep adj S r' t') : X t = X t' := by
  rw [← expGreedy_eq_X adj h, ← expGreedy_eq_X adj h']

end Main

end Rep

/-! ## Every rose tree is represented by a graph -/

section Exists

/-- Renaming the vertices by an injective map that preserves adjacency and non-adjacency. -/
theorem Rep.map {V W : Type*} [DecidableEq W] {adj : V → V → Prop}
    {adj' : W → W → Prop} (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ x y, adj' (f x) (f y) ↔ adj x y) {S : Finset V} {r : V} {t : T}
    (h : Rep adj S r t) : Rep adj' (S.image f) (f r) t := by
  induction h with
  | mk S r ps mem root sep rep adj_root ih =>
    have e : ((ps.map fun p => (p.1.image f, f p.2.1, p.2.2)).map fun p => p.2.2)
        = ps.map fun p => p.2.2 := by
      rw [List.map_map]
      rfl
    rw [← e]
    refine Rep.mk _ _ _ ?_ ?_ ?_ ?_ ?_
    · intro y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases (mem x).mp hx with hx | ⟨p, hp, hxp⟩
        · exact Or.inl (congrArg f hx)
        · exact Or.inr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, Finset.mem_image_of_mem f hxp⟩
      · rintro (hy | ⟨p', hp', hy⟩)
        · exact ⟨r, (mem r).mpr (Or.inl rfl), hy.symm⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨x, (mem x).mpr (Or.inr ⟨p, hp, hx⟩), rfl⟩
    · intro p' hp' hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hmem
      exact root p hp (hf hxr ▸ hx)
    · rw [List.pairwise_map]
      refine sep.imp ?_
      intro p q hs
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hy1
        obtain ⟨x2, hx2, hx⟩ := Finset.mem_image.mp hy2
        exact Finset.disjoint_left.mp hs.1 hx1 (hf hx ▸ hx2)
      · intro y1 hy1 y2 hy2
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hy1
        obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hy2
        rw [hadj, hadj]
        exact hs.2 x1 hx1 x2 hx2
    · intro p' hp'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      exact ih p hp
    · intro p' hp' y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hadj, hadj, hf.eq_iff]
      exact adj_root p hp x hx

/-- The tree of addresses.  A vertex of a rose tree is named by the list of the indices of
the children chosen on the way down from the root (the root is `[]`); two addresses are
adjacent when one is the other followed by one more index. -/
def addrAdj (p q : List ℕ) : Prop := (∃ i, q = p ++ [i]) ∨ ∃ i, p = q ++ [i]

theorem exists_concat_iff (p q : List ℕ) : (∃ i, q = p ++ [i]) ↔ q ≠ [] ∧ q.dropLast = p := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨by simp, by simp⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨q.getLast hq, (List.dropLast_append_getLast hq).symm⟩

instance : DecidableRel addrAdj := fun p q =>
  decidable_of_iff ((q ≠ [] ∧ q.dropLast = p) ∨ (p ≠ [] ∧ p.dropLast = q))
    (by rw [addrAdj, exists_concat_iff, exists_concat_iff])

theorem addrAdj_irrefl (p : List ℕ) : ¬ addrAdj p p := by
  unfold addrAdj
  simp

theorem addrAdj_cons (i : ℕ) (p q : List ℕ) : addrAdj (i :: p) (i :: q) ↔ addrAdj p q := by
  unfold addrAdj
  simp

theorem not_addrAdj_cons {i j : ℕ} (hij : i ≠ j) (p q : List ℕ) :
    ¬ addrAdj (i :: p) (j :: q) := by
  unfold addrAdj
  simp [hij, Ne.symm hij]

theorem addrAdj_nil_cons (i : ℕ) (p : List ℕ) : addrAdj [] (i :: p) ↔ p = [] := by
  unfold addrAdj
  simp

theorem addrAdj_cons_nil (i : ℕ) (p : List ℕ) : addrAdj (i :: p) [] ↔ p = [] := by
  unfold addrAdj
  simp

/-- Graphs for the children `cs`, placed below the indices `k, k + 1, …`. -/
theorem exists_parts (cs : List T)
    (hall : ∀ c ∈ cs, ∃ S : Finset (List ℕ), Rep addrAdj S [] c) (k : ℕ) :
    ∃ ps : List (Finset (List ℕ) × List ℕ × T),
      (ps.map fun p => p.2.2) = cs ∧
      (∀ p ∈ ps, Rep addrAdj p.1 p.2.1 p.2.2 ∧
        ∃ i, k ≤ i ∧ p.2.1 = [i] ∧ ∀ x ∈ p.1, ∃ y, x = i :: y) ∧
      ps.Pairwise (fun p q => ∃ i j, i ≠ j ∧ (∀ x ∈ p.1, ∃ y, x = i :: y) ∧
        ∀ x ∈ q.1, ∃ y, x = j :: y) := by
  induction cs generalizing k with
  | nil => exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | cons c cs ih =>
    obtain ⟨Sc, hSc⟩ := hall c List.mem_cons_self
    obtain ⟨ps, hps, hrep, hpw⟩ :=
      ih (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')) (k + 1)
    have htop : ∀ x ∈ Sc.image (fun y => k :: y), ∃ y, x = k :: y := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, rfl⟩
    refine ⟨(Sc.image (fun y => k :: y), [k], c) :: ps, ?_, ?_, ?_⟩
    · rw [List.map_cons, hps]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hSc.map (fun y => k :: y) (List.cons_injective)
          (fun x y => addrAdj_cons k x y), k, le_rfl, rfl, htop⟩
      · obtain ⟨h1, i, hi, h2, h3⟩ := hrep p hp
        exact ⟨h1, i, by omega, h2, h3⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro p hp
      obtain ⟨-, i, hi, -, h3⟩ := hrep p hp
      exact ⟨k, i, by omega, htop, h3⟩

/-- **Every rose tree is a graph.**  For every `t` there is a finite set of addresses on
which the tree of addresses is `t`, with the empty address at the root. -/
theorem exists_rep (t : T) : ∃ S : Finset (List ℕ), Rep addrAdj S [] t := by
  induction t using T.ind with
  | h cs ih =>
    obtain ⟨ps, hps, hrep, hpw⟩ := exists_parts cs ih 0
    subst hps
    refine ⟨insert [] (lunion (ps.map fun p => p.1)), ?_⟩
    refine Rep.mk _ _ ps ?_ ?_ ?_ ?_ ?_
    · intro x
      rw [Finset.mem_insert, mem_lunion]
      constructor
      · rintro (hx | ⟨A, hA, hx⟩)
        · exact Or.inl hx
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
          exact Or.inr ⟨p, hp, hx⟩
      · rintro (hx | ⟨p, hp, hx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩
    · intro p hp hmem
      obtain ⟨-, i, -, -, h3⟩ := hrep p hp
      obtain ⟨y, hy⟩ := h3 [] hmem
      exact List.cons_ne_nil i y hy.symm
    · refine hpw.imp ?_
      rintro p q ⟨i, j, hij, hp, hq⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxp hxq
        obtain ⟨y, rfl⟩ := hp x hxp
        obtain ⟨y', hy'⟩ := hq _ hxq
        exact hij (List.cons.inj hy').1
      · intro x hx y hy
        obtain ⟨x', rfl⟩ := hp x hx
        obtain ⟨y', rfl⟩ := hq y hy
        exact ⟨not_addrAdj_cons hij _ _, not_addrAdj_cons (Ne.symm hij) _ _⟩
    · exact fun p hp => (hrep p hp).1
    · intro p hp x hx
      obtain ⟨-, i, -, hroot, h3⟩ := hrep p hp
      obtain ⟨y, rfl⟩ := h3 x hx
      rw [hroot, addrAdj_nil_cons, addrAdj_cons_nil]
      simp

/-- **`X t` is the expected size of the random greedy independent set of the tree `t`.**
There is a graph that is the tree `t`, and on every such graph the expected size of the
greedy independent set, for a uniformly random order of the vertices, is `X t`. -/
theorem X_eq_expGreedy (t : T) :
    ∃ S : Finset (List ℕ), Rep addrAdj S [] t ∧ X t = expGreedy addrAdj S := by
  obtain ⟨S, hS⟩ := exists_rep t
  exact ⟨S, hS, (expGreedy_eq_X addrAdj hS).symm⟩

end Exists

end Leaf

#print axioms Leaf.expGreedy_rec
#print axioms Leaf.expGreedy_eq_X
#print axioms Leaf.X_eq_of_rep
#print axioms Leaf.exists_rep
#print axioms Leaf.X_eq_expGreedy
