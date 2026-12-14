/-
The random greedy algorithm on a finite graph, and the expected size of the independent set
it produces when the vertices are processed in a uniformly random order.

Setting.  A graph is given by a type `V` of vertices and a relation `adj` on `V`; the
algorithm is run on the subgraph induced on a finite set `S` of vertices.

* `greedy adj l` processes the vertices of the list `l` in order, starting from the empty
  set, and adds a vertex unless one of its neighbours has been added before.
* `orders S` is the set of all orderings of `S` (lists without repetition whose elements are
  exactly those of `S`); there are `|S|!` of them (`card_orders`).
* `expGreedy adj S` is the average of the size of `greedy adj l` over `l ∈ orders S`: the
  expected size of the greedy independent set for a uniformly random order.

Main results.

* `expGreedy_rec` (first-vertex recurrence): for `S` nonempty,
  `expGreedy adj S = 1 + (∑ v ∈ S, expGreedy adj (del adj S v)) / |S|`,
  where `del adj S v` is `S` without `v` and without the neighbours of `v`.
* `expGreedy_union`, `expGreedy_lunion`: the expectation is additive over parts of the graph
  with no edges between them.
* `greedy_independent`, `greedy_maximal`: the set produced is independent (for a symmetric
  relation without loops) and maximal, so the algorithm is the one of the paper.

The expectation is a finite average over the `|S|!` orderings; no measure theory is used.

Nothing here is specific to trees.
-/
import Mathlib

namespace Leaf

/-! ## The greedy algorithm -/

section Greedy

variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

/-- One step of the greedy algorithm: the vertex `v` is added to the set `I` built so far,
unless one of its neighbours is already in `I`. -/
def step (I : Finset V) (v : V) : Finset V :=
  if ∃ u ∈ I, adj u v then I else insert v I

/-- The greedy independent set: the vertices of the list `l` are processed in order,
starting from the empty set. -/
def greedy (l : List V) : Finset V := l.foldl (step adj) ∅

theorem step_subset (I : Finset V) (v : V) : step adj I v ⊆ insert v I := by
  unfold step
  split_ifs
  · exact Finset.subset_insert v I
  · exact Finset.Subset.refl _

theorem foldl_step_subset (l : List V) (I : Finset V) :
    l.foldl (step adj) I ⊆ I ∪ l.toFinset := by
  induction l generalizing I with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
    rcases hx with hx | hx
    · rcases Finset.mem_insert.mp (step_subset adj I v hx) with rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
    · exact Or.inr (Or.inr hx)

theorem greedy_subset (l : List V) : greedy adj l ⊆ l.toFinset := by
  have h := foldl_step_subset adj l ∅
  rwa [Finset.empty_union] at h

/-- Running the algorithm from a set `K ∪ J`, when every vertex still to come is either
blocked by `K` (it has a neighbour in `K`) or has no neighbour in `K`: the blocked vertices
can be deleted from the list, and `K` plays no further role. -/
theorem foldl_step_union (K : Finset V) (keep : V → Prop) [DecidablePred keep] (l : List V)
    (ha : ∀ u ∈ l, ¬ keep u → ∃ w ∈ K, adj w u)
    (hb : ∀ u ∈ l, keep u → ¬ ∃ w ∈ K, adj w u) (J : Finset V) :
    l.foldl (step adj) (K ∪ J) = K ∪ (l.filter keep).foldl (step adj) J := by
  induction l generalizing J with
  | nil => simp
  | cons u l ih =>
    have ha' : ∀ x ∈ l, ¬ keep x → ∃ w ∈ K, adj w x :=
      fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hb' : ∀ x ∈ l, keep x → ¬ ∃ w ∈ K, adj w x :=
      fun x hx => hb x (List.mem_cons_of_mem _ hx)
    rw [List.foldl_cons]
    by_cases hk : keep u
    · have hnb := hb u List.mem_cons_self hk
      rw [List.filter_cons_of_pos (by simpa using hk), List.foldl_cons]
      by_cases hJ : ∃ w ∈ J, adj w u
      · have h1 : step adj (K ∪ J) u = K ∪ J := by
          unfold step
          rw [ite_eq_left]
          obtain ⟨w, hw, hwu⟩ := hJ
          exact ⟨w, Finset.mem_union_right _ hw, hwu⟩
        have h2 : step adj J u = J := by
          unfold step
          rw [ite_eq_left hJ]
        rw [h1, h2]
        exact ih ha' hb' J
      · have h1 : step adj (K ∪ J) u = K ∪ insert u J := by
          unfold step
          rw [ite_eq_right, Finset.union_insert]
          rintro ⟨w, hw, hwu⟩
          rcases Finset.mem_union.mp hw with hw | hw
          · exact hnb ⟨w, hw, hwu⟩
          · exact hJ ⟨w, hw, hwu⟩
        have h2 : step adj J u = insert u J := by
          unfold step
          rw [ite_eq_right hJ]
        rw [h1, h2]
        exact ih ha' hb' _
    · obtain ⟨w, hw, hwu⟩ := ha u List.mem_cons_self hk
      rw [List.filter_cons_of_neg (by simpa using hk)]
      have h1 : step adj (K ∪ J) u = K ∪ J := by
        unfold step
        rw [ite_eq_left]
        exact ⟨w, Finset.mem_union_left _ hw, hwu⟩
      rw [h1]
      exact ih ha' hb' J

/-- **The first vertex.** The first vertex `v` of the order is accepted; after that the
algorithm behaves as if `v` and its neighbours had been deleted. -/
theorem greedy_cons (v : V) (l : List V) :
    greedy adj (v :: l) = insert v (greedy adj (l.filter fun u => ¬ adj v u)) := by
  have h := foldl_step_union adj {v} (fun u => ¬ adj v u) l
    (fun u _ hu => ⟨v, Finset.mem_singleton_self v, not_not.mp hu⟩)
    (fun u _ hu ⟨w, hw, hwu⟩ => hu (Finset.mem_singleton.mp hw ▸ hwu)) ∅
  have hs : step adj ∅ v = {v} ∪ ∅ := by
    unfold step
    simp
  unfold greedy
  rw [List.foldl_cons, hs, h, Finset.insert_eq]

theorem card_greedy_cons {v : V} {l : List V} (hv : v ∉ l) :
    (greedy adj (v :: l)).card = (greedy adj (l.filter fun u => ¬ adj v u)).card + 1 := by
  rw [greedy_cons, Finset.card_insert_of_notMem]
  intro h
  have h' := greedy_subset adj _ h
  rw [List.mem_toFinset] at h'
  exact hv (List.mem_of_mem_filter h')

/-- If no edge joins a vertex satisfying `p` to a vertex not satisfying it, then the part
of the greedy set inside `p` is the greedy set of the sublist of the vertices satisfying
`p`. -/
theorem foldl_step_filter (p : V → Prop) [DecidablePred p] (l : List V) (I : Finset V)
    (h : ∀ u, (u ∈ I ∨ u ∈ l) → ∀ w ∈ l, adj u w → (p u ↔ p w)) :
    (l.foldl (step adj) I).filter p = (l.filter p).foldl (step adj) (I.filter p) := by
  induction l generalizing I with
  | nil => simp
  | cons w l ih =>
    rw [List.foldl_cons]
    have hI' : ∀ u, (u ∈ step adj I w ∨ u ∈ l) → ∀ w' ∈ l, adj u w' → (p u ↔ p w') := by
      intro u hu w' hw'
      refine h u ?_ w' (List.mem_cons_of_mem _ hw')
      rcases hu with hu | hu
      · rcases Finset.mem_insert.mp (step_subset adj I w hu) with rfl | hu
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hu
      · exact Or.inr (List.mem_cons_of_mem _ hu)
    rw [ih _ hI']
    by_cases hp : p w
    · rw [List.filter_cons_of_pos (by simpa using hp), List.foldl_cons]
      congr 1
      have hiff : (∃ u ∈ I, adj u w) ↔ ∃ u ∈ I.filter p, adj u w := by
        constructor
        · rintro ⟨u, hu, huw⟩
          exact ⟨u, Finset.mem_filter.mpr
            ⟨hu, (h u (Or.inl hu) w List.mem_cons_self huw).mpr hp⟩, huw⟩
        · rintro ⟨u, hu, huw⟩
          exact ⟨u, (Finset.mem_filter.mp hu).1, huw⟩
      unfold step
      by_cases hb : ∃ u ∈ I, adj u w
      · rw [ite_eq_left hb, ite_eq_left (hiff.mp hb)]
      · rw [ite_eq_right hb, ite_eq_right (fun h' => hb (hiff.mpr h')), Finset.filter_insert, ite_eq_left hp]
    · rw [List.filter_cons_of_neg (by simpa using hp)]
      congr 1
      unfold step
      split_ifs
      · rfl
      · rw [Finset.filter_insert, ite_eq_right hp]

theorem card_greedy_split (p : V → Prop) [DecidablePred p] (l : List V)
    (h : ∀ u ∈ l, ∀ w ∈ l, adj u w → (p u ↔ p w)) :
    (greedy adj l).card
      = (greedy adj (l.filter p)).card + (greedy adj (l.filter fun u => ¬ p u)).card := by
  have h1 := foldl_step_filter adj p l ∅
    (fun u hu w hw => h u (by simpa using hu) w hw)
  have h2 := foldl_step_filter adj (fun u => ¬ p u) l ∅
    (fun u hu w hw huw => not_congr (h u (by simpa using hu) w hw huw))
  rw [Finset.filter_empty] at h1 h2
  unfold greedy
  rw [← h1, ← h2, Finset.card_filter_add_card_filter_not]

theorem subset_foldl_step (l : List V) (I : Finset V) : I ⊆ l.foldl (step adj) I := by
  induction l generalizing I with
  | nil => exact Finset.Subset.refl _
  | cons v l ih =>
    rw [List.foldl_cons]
    refine Finset.Subset.trans ?_ (ih _)
    unfold step
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.subset_insert v I

/-- The greedy set is maximal: every vertex of the list is in it or has a neighbour in it. -/
theorem greedy_maximal (l : List V) :
    ∀ v ∈ l, v ∈ greedy adj l ∨ ∃ u ∈ greedy adj l, adj u v := by
  have key : ∀ (l : List V) (I : Finset V), ∀ v ∈ l,
      v ∈ l.foldl (step adj) I ∨ ∃ u ∈ l.foldl (step adj) I, adj u v := by
    intro l
    induction l with
    | nil => intro I v hv; simp at hv
    | cons w l ih =>
      intro I v hv
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hv with rfl | hv
      · by_cases hb : ∃ u ∈ I, adj u v
        · obtain ⟨u, hu, huv⟩ := hb
          exact Or.inr ⟨u, subset_foldl_step adj l _ (by
            unfold step
            rw [ite_eq_left ⟨u, hu, huv⟩]
            exact hu), huv⟩
        · refine Or.inl (subset_foldl_step adj l _ ?_)
          unfold step
          rw [ite_eq_right hb]
          exact Finset.mem_insert_self v I
      · exact ih _ v hv
  exact key l ∅

/-- The greedy set is independent, when the relation is symmetric and has no loops. -/
theorem greedy_independent (hsymm : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    (l : List V) : ∀ x ∈ greedy adj l, ∀ y ∈ greedy adj l, ¬ adj x y := by
  have key : ∀ (l : List V) (I : Finset V), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) →
      ∀ x ∈ l.foldl (step adj) I, ∀ y ∈ l.foldl (step adj) I, ¬ adj x y := by
    intro l
    induction l with
    | nil => intro I hI; exact hI
    | cons w l ih =>
      intro I hI
      rw [List.foldl_cons]
      apply ih
      unfold step
      split_ifs with hb
      · exact hI
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with hxw | hxI
        · rcases Finset.mem_insert.mp hy with hyw | hyI
          · rw [hxw, hyw]
            exact hirr _
          · rw [hxw]
            exact fun h => hb ⟨y, hyI, hsymm _ _ h⟩
        · rcases Finset.mem_insert.mp hy with hyw | hyI
          · rw [hyw]
            exact fun h => hb ⟨x, hxI, h⟩
          · exact hI x hxI y hyI
  exact key l ∅ (by simp)

end Greedy

/-! ## Orderings of a finite set, and averages over them -/

section Orders

variable {V : Type*} [DecidableEq V]

/-- The orderings of the finite set `S`: see `mem_orders`. -/
def orders (S : Finset V) : Finset (List V) := S.val.lists.toFinset

/-- A list is an ordering of `S` when it has no repetitions and its elements are exactly the
elements of `S`. -/
theorem mem_orders {S : Finset V} {l : List V} :
    l ∈ orders S ↔ l.Nodup ∧ l.toFinset = S := by
  rw [orders, Multiset.mem_toFinset, Multiset.mem_lists_iff]
  constructor
  · intro h
    have hn : l.Nodup := by
      have h' := S.nodup
      rw [h] at h'
      exact Multiset.coe_nodup.mp h'
    refine ⟨hn, ?_⟩
    ext x
    rw [List.mem_toFinset, ← Finset.mem_val, h]
    exact Iff.rfl
  · rintro ⟨hn, rfl⟩
    rw [List.toFinset_val, hn.dedup]
    rfl

theorem orders_empty : orders (∅ : Finset V) = {[]} := by
  ext l
  rw [mem_orders, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    exact (List.toFinset_eq_empty_iff l).mp h
  · rintro rfl
    simp

theorem notMem_of_mem_orders_erase {S : Finset V} {v : V} {l : List V}
    (hl : l ∈ orders (S.erase v)) : v ∉ l := by
  rw [mem_orders] at hl
  intro hmem
  have h : v ∈ l.toFinset := List.mem_toFinset.mpr hmem
  rw [hl.2] at h
  exact Finset.notMem_erase v S h

/-- An ordering of a nonempty set is a first element followed by an ordering of the rest. -/
theorem sum_orders {M : Type*} [AddCommMonoid M] {S : Finset V} (hS : S.Nonempty)
    (f : List V → M) :
    ∑ l ∈ orders S, f l = ∑ v ∈ S, ∑ l ∈ orders (S.erase v), f (v :: l) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ ?_
  · rintro ⟨v, l⟩ hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨hv, hl⟩ := hx
    have hvl := notMem_of_mem_orders_erase hl
    rw [mem_orders] at hl ⊢
    obtain ⟨hn, hl⟩ := hl
    refine ⟨List.nodup_cons.mpr ⟨hvl, hn⟩, ?_⟩
    rw [List.toFinset_cons, hl, Finset.insert_erase hv]
  · rintro ⟨v, l⟩ _ ⟨v', l'⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro l hl
    rw [mem_orders] at hl
    obtain ⟨hn, hl⟩ := hl
    cases l with
    | nil =>
      exfalso
      rw [List.toFinset_nil] at hl
      exact hS.ne_empty hl.symm
    | cons v l' =>
      rw [List.nodup_cons] at hn
      refine ⟨⟨v, l'⟩, ?_, rfl⟩
      rw [Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · rw [← hl]
        simp
      · rw [mem_orders]
        refine ⟨hn.2, ?_⟩
        rw [← hl, List.toFinset_cons, Finset.erase_insert]
        rw [List.mem_toFinset]
        exact hn.1
  · intros
    rfl

/-- There are `|S|!` orderings of `S`. -/
theorem card_orders (S : Finset V) : (orders S).card = S.card.factorial := by
  induction' h : S.card with n ih generalizing S
  · rw [Finset.card_eq_zero] at h
    subst h
    rw [orders_empty]
    rfl
  · have hS : S.Nonempty := by
      rw [← Finset.card_pos]
      omega
    rw [Finset.card_eq_sum_ones, sum_orders hS]
    have h1 : ∀ v ∈ S, ∑ _l ∈ orders (S.erase v), (1 : ℕ) = n.factorial := by
      intro v hv
      rw [← Finset.card_eq_sum_ones]
      exact ih (S.erase v) (by rw [Finset.card_erase_of_mem hv, h]; rfl)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, h, smul_eq_mul, Nat.factorial_succ]

/-- The average of `f` over the orderings of `S`. -/
def avg (S : Finset V) (f : List V → ℚ) : ℚ := (∑ l ∈ orders S, f l) / (orders S).card

theorem card_orders_ne_zero (S : Finset V) : ((orders S).card : ℚ) ≠ 0 := by
  rw [card_orders]
  exact_mod_cast Nat.factorial_ne_zero _

theorem avg_congr {S : Finset V} {f g : List V → ℚ} (h : ∀ l ∈ orders S, f l = g l) :
    avg S f = avg S g := by
  unfold avg
  rw [Finset.sum_congr rfl h]

theorem avg_add (S : Finset V) (f g : List V → ℚ) :
    avg S (fun l => f l + g l) = avg S f + avg S g := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

theorem avg_const (S : Finset V) (c : ℚ) : avg S (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, nsmul_eq_mul]
  have h := card_orders_ne_zero S
  field_simp

theorem avg_empty (f : List V → ℚ) : avg (∅ : Finset V) f = f [] := by
  unfold avg
  rw [orders_empty]
  simp

/-- Averaging over the orderings of `S`: choose the first element uniformly in `S`, then
average over the orderings of the rest. -/
theorem sum_avg_erase (S : Finset V) (f : List V → ℚ) :
    ∑ v ∈ S, avg (S.erase v) (fun l => f (v :: l)) = S.card * avg S f := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
    have h1 : ∀ v ∈ S, avg (S.erase v) (fun l => f (v :: l))
        = (∑ l ∈ orders (S.erase v), f (v :: l)) / (m.factorial : ℚ) := by
      intro v hv
      unfold avg
      rw [card_orders, Finset.card_erase_of_mem hv, hm]
      rfl
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
    unfold avg
    rw [sum_orders hS, card_orders, hm, Nat.factorial_succ]
    have h2 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    push_cast
    field_simp

/-- **Restriction of a uniform order is uniform.** If `l` is a uniformly random ordering of
`A`, the sublist of the elements satisfying `p` is a uniformly random ordering of the set of
those elements. -/
theorem avg_filter (p : V → Prop) [DecidablePred p] (A : Finset V) (f : List V → ℚ) :
    avg A (fun l => f (l.filter p)) = avg (A.filter p) f := by
  induction' h : A.card using Nat.strong_induction_on with n ih generalizing A f
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [avg_empty]
  · have hn : (A.card : ℚ) ≠ 0 := by
      exact_mod_cast hA.card_pos.ne'
    have hlt : ∀ a ∈ A, (A.erase a).card < n := by
      intro a ha
      rw [Finset.card_erase_of_mem ha, ← h]
      exact Nat.sub_lt hA.card_pos one_pos
    have key : (A.card : ℚ) * avg A (fun l => f (l.filter p))
        = A.card * avg (A.filter p) f := by
      have e := sum_avg_erase A (fun l => f (l.filter p))
      have e' := sum_avg_erase (A.filter p) f
      rw [← e, ← Finset.sum_filter_add_sum_filter_not A p]
      have h1 : ∀ a ∈ A.filter p, avg (A.erase a) (fun l => f ((a :: l).filter p))
          = avg ((A.filter p).erase a) (fun m => f (a :: m)) := by
        intro a ha
        rw [Finset.mem_filter] at ha
        have hi := ih (A.erase a).card (hlt a ha.1) (A.erase a) (fun m => f (a :: m)) rfl
        rw [Finset.filter_erase] at hi
        rw [← hi]
        apply avg_congr
        intro l _
        rw [List.filter_cons_of_pos (by simpa using ha.2)]
      have h2 : ∀ a ∈ A.filter (fun x => ¬ p x),
          avg (A.erase a) (fun l => f ((a :: l).filter p)) = avg (A.filter p) f := by
        intro a ha
        rw [Finset.mem_filter] at ha
        have hi := ih (A.erase a).card (hlt a ha.1) (A.erase a) f rfl
        rw [Finset.filter_erase,
          Finset.erase_eq_of_notMem (fun hmem => ha.2 (Finset.mem_filter.mp hmem).2)] at hi
        rw [← hi]
        apply avg_congr
        intro l _
        rw [List.filter_cons_of_neg (by simpa using ha.2)]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, e', Finset.sum_const, nsmul_eq_mul]
      have hc : ((A.filter p).card : ℚ) + ((A.filter fun x => ¬ p x).card : ℚ) = A.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) p
      rw [← hc]
      ring
    exact mul_left_cancel₀ hn key

/-- The union of a list of finite sets. -/
def lunion : List (Finset V) → Finset V
  | [] => ∅
  | A :: As => A ∪ lunion As

@[simp] theorem lunion_nil : lunion ([] : List (Finset V)) = ∅ := rfl

@[simp] theorem lunion_cons (A : Finset V) (As : List (Finset V)) :
    lunion (A :: As) = A ∪ lunion As := rfl

theorem mem_lunion {As : List (Finset V)} {x : V} : x ∈ lunion As ↔ ∃ A ∈ As, x ∈ A := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih]

theorem disjoint_lunion {A : Finset V} {As : List (Finset V)}
    (h : ∀ B ∈ As, Disjoint A B) : Disjoint A (lunion As) := by
  rw [Finset.disjoint_left]
  intro x hxA hx
  obtain ⟨B, hB, hxB⟩ := mem_lunion.mp hx
  exact Finset.disjoint_left.mp (h B hB) hxA hxB

theorem sum_lunion {M : Type*} [AddCommMonoid M] (As : List (Finset V))
    (hd : As.Pairwise fun A B => Disjoint A B) (F : V → M) :
    ∑ v ∈ lunion As, F v = (As.map fun A => ∑ v ∈ A, F v).sum := by
  induction As with
  | nil => simp
  | cons A As ih =>
    rw [List.pairwise_cons] at hd
    rw [lunion_cons, Finset.sum_union (disjoint_lunion hd.1), ih hd.2, List.map_cons,
      List.sum_cons]

theorem card_lunion (As : List (Finset V)) (hd : As.Pairwise fun A B => Disjoint A B) :
    (lunion As).card = (As.map Finset.card).sum := by
  rw [Finset.card_eq_sum_ones, sum_lunion As hd]
  congr 1
  apply List.map_congr_left
  intro A _
  rw [← Finset.card_eq_sum_ones]

end Orders

/-! ## The expected size of the greedy independent set -/

section Expectation

variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

/-- The expected size of the greedy independent set of the graph induced on `S`, when the
vertices of `S` are processed in a uniformly random order: the average of
`(greedy adj l).card` over all orderings `l` of `S`. -/
def expGreedy (S : Finset V) : ℚ := avg S fun l => ((greedy adj l).card : ℚ)

/-- `S` without the vertex `v` and without the neighbours of `v`. -/
def del (S : Finset V) (v : V) : Finset V := (S.erase v).filter fun u => ¬ adj v u

theorem expGreedy_empty : expGreedy adj (∅ : Finset V) = 0 := by
  unfold expGreedy
  rw [avg_empty]
  simp [greedy]

/-- **First-vertex recurrence** (Lemma 2.1 of the paper, for an arbitrary finite graph).
The first vertex `v` of a uniformly random order is uniform in `S` and is accepted; the rest
of the process is the greedy algorithm on `S` minus the closed neighbourhood of `v`, in a
uniformly random order. -/
theorem expGreedy_rec {S : Finset V} (hS : S.Nonempty) :
    expGreedy adj S = 1 + (∑ v ∈ S, expGreedy adj (del adj S v)) / S.card := by
  have hn : (S.card : ℚ) ≠ 0 := by
    exact_mod_cast hS.card_pos.ne'
  have h1 : ∀ v ∈ S, avg (S.erase v) (fun l => ((greedy adj (v :: l)).card : ℚ))
      = 1 + expGreedy adj (del adj S v) := by
    intro v _
    calc avg (S.erase v) (fun l => ((greedy adj (v :: l)).card : ℚ))
        = avg (S.erase v)
            (fun l => ((greedy adj (l.filter fun u => ¬ adj v u)).card : ℚ) + 1) := by
          apply avg_congr
          intro l hl
          rw [card_greedy_cons adj (notMem_of_mem_orders_erase hl)]
          push_cast
          rfl
      _ = avg (S.erase v) (fun l => ((greedy adj (l.filter fun u => ¬ adj v u)).card : ℚ))
            + avg (S.erase v) (fun _ => (1 : ℚ)) := avg_add _ _ _
      _ = avg ((S.erase v).filter fun u => ¬ adj v u) (fun m => ((greedy adj m).card : ℚ))
            + 1 := by
          rw [avg_const]
          congr 1
          exact avg_filter (fun u => ¬ adj v u) (S.erase v)
            (fun m => ((greedy adj m).card : ℚ))
      _ = 1 + expGreedy adj (del adj S v) := by
          rw [add_comm]
          rfl
  have h2 := sum_avg_erase S (fun l => ((greedy adj l).card : ℚ))
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h2
  have h3 : expGreedy adj S = avg S (fun l => ((greedy adj l).card : ℚ)) := rfl
  rw [h3]
  field_simp
  linarith

/-- The expectation is additive over two parts with no edges between them. -/
theorem expGreedy_union {A B : Finset V} (hd : Disjoint A B)
    (hadj : ∀ x ∈ A, ∀ y ∈ B, ¬ adj x y ∧ ¬ adj y x) :
    expGreedy adj (A ∪ B) = expGreedy adj A + expGreedy adj B := by
  have e1 : expGreedy adj (A ∪ B)
      = avg (A ∪ B) (fun l => ((greedy adj (l.filter fun u => u ∈ A)).card : ℚ)
          + ((greedy adj (l.filter fun u => ¬ u ∈ A)).card : ℚ)) := by
    apply avg_congr
    intro l hl
    rw [mem_orders] at hl
    have hmem : ∀ u ∈ l, u ∈ A ∨ u ∈ B := by
      intro u hu
      have h : u ∈ l.toFinset := List.mem_toFinset.mpr hu
      rw [hl.2] at h
      exact Finset.mem_union.mp h
    have hsplit := card_greedy_split adj (fun u => u ∈ A) l (by
      intro u hu w hw huw
      constructor
      · intro hA
        rcases hmem w hw with h | h
        · exact h
        · exact absurd huw (hadj u hA w h).1
      · intro hA
        rcases hmem u hu with h | h
        · exact h
        · exact absurd huw (hadj w hA u h).2)
    rw [hsplit]
    push_cast
    rfl
  have eA : (A ∪ B).filter (fun u => u ∈ A) = A := by
    ext x
    rw [Finset.mem_filter, Finset.mem_union]
    tauto
  have eB : (A ∪ B).filter (fun u => ¬ u ∈ A) = B := by
    ext x
    rw [Finset.mem_filter, Finset.mem_union]
    have hx : x ∈ B → x ∉ A := fun h => Finset.disjoint_right.mp hd h
    tauto
  rw [e1, avg_add,
    avg_filter (fun u => u ∈ A) (A ∪ B) (fun m => ((greedy adj m).card : ℚ)),
    avg_filter (fun u => ¬ u ∈ A) (A ∪ B) (fun m => ((greedy adj m).card : ℚ)), eA, eB]
  rfl

/-- The expectation is additive over a list of parts with no edges between them. -/
theorem expGreedy_lunion (As : List (Finset V))
    (hd : As.Pairwise fun A B => Disjoint A B)
    (hadj : As.Pairwise fun A B => ∀ x ∈ A, ∀ y ∈ B, ¬ adj x y ∧ ¬ adj y x) :
    expGreedy adj (lunion As) = (As.map (expGreedy adj)).sum := by
  induction As with
  | nil => simp [expGreedy_empty]
  | cons A As ih =>
    rw [List.pairwise_cons] at hd hadj
    rw [lunion_cons, List.map_cons, List.sum_cons, ← ih hd.2 hadj.2]
    apply expGreedy_union adj (disjoint_lunion hd.1)
    intro x hx y hy
    obtain ⟨B, hB, hyB⟩ := mem_lunion.mp hy
    exact hadj.1 B hB x hx y hyB

end Expectation

end Leaf

#print axioms Leaf.greedy_maximal
#print axioms Leaf.greedy_independent
#print axioms Leaf.expGreedy_union
