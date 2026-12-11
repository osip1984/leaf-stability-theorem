/-
Finite trees as rose trees, and the "views" of a tree from each of its vertices.

A term of `T` is a rooted tree; it stands for the unrooted tree obtained by forgetting the
root (every finite tree arises in this way).  For a vertex `v` of the tree, the *view* from
`v` is the list of the rooted trees ("branches") hanging at `v`, one for each neighbour of
`v`, each rooted at that neighbour.  `views [] t` lists the views from all vertices of `t`.
-/
import Mathlib

namespace Leaf

/-! ## Lists: all ways of singling out one element -/

/-- All decompositions `l = p.1 ++ p.2.1 :: p.2.2`. -/
def splits {α : Type*} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (splits xs).map fun p => (x :: p.1, p.2.1, p.2.2)

section splits
variable {α : Type*}

@[simp] theorem splits_nil : splits ([] : List α) = [] := rfl

theorem splits_cons (x : α) (xs : List α) :
    splits (x :: xs) = ([], x, xs) :: (splits xs).map fun p => (x :: p.1, p.2.1, p.2.2) := rfl

theorem splits_append (l₁ l₂ : List α) :
    splits (l₁ ++ l₂) = (splits l₁).map (fun p => (p.1, p.2.1, p.2.2 ++ l₂))
      ++ (splits l₂).map (fun p => (l₁ ++ p.1, p.2.1, p.2.2)) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [splits_cons, ih, List.map_map, Function.comp_def]

theorem map_mid_splits (l : List α) : (splits l).map (fun p => p.2.1) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [splits_cons, List.map_map, Function.comp_def, ih]

theorem mem_splits {l : List α} {p : List α × α × List α} (h : p ∈ splits l) :
    p.1 ++ p.2.1 :: p.2.2 = l := by
  induction l generalizing p with
  | nil => simp at h
  | cons x xs ih =>
    rw [splits_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      simp [ih hq]

theorem mid_mem_of_mem_splits {l : List α} {p : List α × α × List α} (h : p ∈ splits l) :
    p.2.1 ∈ l := by
  rw [← mem_splits h]; simp

theorem length_splits (l : List α) : (splits l).length = l.length := by
  have := congrArg List.length (map_mid_splits l)
  simpa using this

theorem length_rest {l : List α} {p : List α × α × List α} (h : p ∈ splits l) :
    (p.1 ++ p.2.2).length + 1 = l.length := by
  rw [← mem_splits h]; simp; omega

theorem sum_map_const' {M : Type*} [AddCommMonoid M] (l : List α) (c : M) :
    (l.map fun _ => c).sum = l.length • c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [succ_nsmul, add_comm]

theorem sum_map_flatMap {β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem sum_mid_splits {M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    ((splits l).map fun p => f p.2.1).sum = (l.map f).sum := by
  conv_rhs => rw [← map_mid_splits l]
  simp [List.map_map, Function.comp_def]

/-- Summing over the "rest" of each split counts every element `length - 1` times. -/
theorem sum_rest_splits {M : Type*} [AddCommMonoid M] (l : List α) (g : α → M) :
    ((splits l).map fun p => ((p.1 ++ p.2.2).map g).sum).sum + (l.map g).sum
      = l.length • (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 : ((splits xs).map fun p => g x + ((p.1 ++ p.2.2).map g).sum).sum
        = xs.length • g x + ((splits xs).map fun p => ((p.1 ++ p.2.2).map g).sum).sum := by
      rw [List.sum_map_add, sum_map_const', length_splits]
    simp only [splits_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      List.nil_append, List.cons_append, List.length_cons, h1]
    rw [succ_nsmul, smul_add, ← ih]
    abel

theorem le_sum_map_of_mem {l : List α} {x : α} (f : α → ℕ) (h : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h; simp; omega

end splits

/-! ## Rooted trees -/

/-- Finite rooted trees. -/
inductive T : Type
  | node : List T → T

namespace T

/-- The subtrees hanging at the root. -/
def children : T → List T
  | node cs => cs

@[simp] theorem children_node (cs : List T) : (node cs).children = cs := rfl

@[simp] theorem node_children (t : T) : node t.children = t := by cases t; rfl

/-- Structural induction for rose trees. -/
@[elab_as_elim]
theorem ind {P : T → Prop} (h : ∀ cs : List T, (∀ c ∈ cs, P c) → P (node cs)) (t : T) : P t :=
  T.rec (motive_1 := P) (motive_2 := fun cs => ∀ c ∈ cs, P c)
    (fun cs ih => h cs ih)
    (fun c hc => by simp at hc)
    (fun c cs ihc ihcs x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ihc
      · exact ihcs x hx)
    t

/-- Number of vertices. -/
def size : T → ℕ
  | node cs => 1 + (cs.map size).sum

theorem size_node (cs : List T) : (node cs).size = 1 + (cs.map size).sum := by
  rw [size]

theorem size_pos (t : T) : 0 < t.size := by
  cases t; rw [size_node]; omega

theorem size_lt_of_mem {c : T} {cs : List T} (h : c ∈ cs) : c.size < (node cs).size := by
  rw [size_node]
  have := le_sum_map_of_mem size h
  omega

theorem sizeOf_mid_lt {cs : List T} {p : List T × T × List T} (h : p ∈ splits cs) :
    sizeOf p.2.1 < sizeOf (node cs) := by
  have h1 := List.sizeOf_lt_of_mem (mid_mem_of_mem_splits h)
  simp only [node.sizeOf_spec]
  omega

/-- `views up t`: for every vertex `v` of `t`, the list of branches at `v` in the tree
obtained from `t` by attaching the additional branches `up` at the root of `t`.
The whole tree corresponds to `up = []`. -/
def views (up : List T) : T → List (List T)
  | node cs =>
    (cs ++ up) ::
      (splits cs).attach.flatMap fun p => views [node (p.1.1 ++ (p.1.2.2 ++ up))] p.1.2.1
termination_by t => sizeOf t
decreasing_by exact sizeOf_mid_lt p.2

theorem attach_flatMap_val {α β : Type*} (l : List α) (f : α → List β) :
    (l.attach.flatMap fun p => f p.1) = l.flatMap f := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val l]
  rw [List.map_map]
  rfl

theorem views_node (up cs : List T) :
    views up (node cs)
      = (cs ++ up) :: (splits cs).flatMap fun p => views [node (p.1 ++ (p.2.2 ++ up))] p.2.1 := by
  rw [views]
  congr 1
  exact attach_flatMap_val (splits cs) fun p => views [node (p.1 ++ (p.2.2 ++ up))] p.2.1

/-! ### Reversal of oriented edges -/

/-- Sum of `G β β'` over the oriented edges leaving a vertex whose branches are `bs`:
`β` is the branch containing the head of the edge and `β'` is the branch seen from the head
that contains the tail. -/
def esum {M : Type*} [AddCommMonoid M] (G : T → T → M) (bs : List T) : M :=
  ((splits bs).map fun p => G p.2.1 (node (p.1 ++ p.2.2))).sum

theorem esum_append {M : Type*} [AddCommMonoid M] (G : T → T → M) (cs up : List T) :
    esum G (cs ++ up)
      = ((splits cs).map fun p => G p.2.1 (node (p.1 ++ (p.2.2 ++ up)))).sum
        + ((splits up).map fun q => G q.2.1 (node (cs ++ (q.1 ++ q.2.2)))).sum := by
  simp [esum, splits_append, List.map_map, Function.comp_def, List.append_assoc]

theorem swap_aux {M : Type*} [AddCommMonoid M] (G : T → T → M) (t : T) :
    ∀ up : List T,
      ((views up t).map (esum G)).sum
          + ((splits up).map fun q => G (node (t.children ++ (q.1 ++ q.2.2))) q.2.1).sum
        = ((views up t).map (esum fun x y => G y x)).sum
          + ((splits up).map fun q => G q.2.1 (node (t.children ++ (q.1 ++ q.2.2)))).sum := by
  induction t using T.ind with
  | h cs ih =>
    intro up
    have key : ((splits cs).map fun p =>
          ((views [node (p.1 ++ (p.2.2 ++ up))] p.2.1).map (esum G)).sum
            + G p.2.1 (node (p.1 ++ (p.2.2 ++ up)))).sum
        = ((splits cs).map fun p =>
          ((views [node (p.1 ++ (p.2.2 ++ up))] p.2.1).map (esum fun x y => G y x)).sum
            + G (node (p.1 ++ (p.2.2 ++ up))) p.2.1).sum := by
      congr 1
      apply List.map_congr_left
      intro p hp
      have := ih p.2.1 (mid_mem_of_mem_splits hp) [node (p.1 ++ (p.2.2 ++ up))]
      simpa [splits_cons] using this
    rw [List.sum_map_add, List.sum_map_add] at key
    simp only [views_node, List.map_cons, List.sum_cons, sum_map_flatMap, esum_append,
      children_node]
    calc _ = (((splits cs).map fun p =>
              ((views [node (p.1 ++ (p.2.2 ++ up))] p.2.1).map (esum G)).sum).sum
            + ((splits cs).map fun p => G p.2.1 (node (p.1 ++ (p.2.2 ++ up)))).sum)
          + (((splits up).map fun q => G q.2.1 (node (cs ++ (q.1 ++ q.2.2)))).sum
            + ((splits up).map fun q => G (node (cs ++ (q.1 ++ q.2.2))) q.2.1).sum) := by abel
      _ = _ := by rw [key]; abel

/-- **Edge reversal.** Summing a function of the two branches along every oriented edge of
the tree gives the same result as summing it along the reversed edges. -/
theorem swap_sum {M : Type*} [AddCommMonoid M] (G : T → T → M) (t : T) :
    ((views [] t).map (esum G)).sum = ((views [] t).map (esum fun x y => G y x)).sum := by
  simpa using swap_aux G t []

/-! ### Additive statistics of the degrees -/

/-- `stat w β = ∑ w (deg v)` over the vertices `v` of a branch `β`, where the degree is taken
in the whole tree (so the root of the branch has one more neighbour than children). -/
def stat {M : Type*} [AddCommMonoid M] (w : ℕ → M) : T → M
  | node cs => w (cs.length + 1) + (cs.map (stat w)).sum

theorem stat_node {M : Type*} [AddCommMonoid M] (w : ℕ → M) (cs : List T) :
    stat w (node cs) = w (cs.length + 1) + (cs.map (stat w)).sum := by
  rw [stat]

theorem stat_views_aux {M : Type*} [AddCommMonoid M] (w : ℕ → M) (t : T) :
    ∀ up : List T,
      (∀ bs ∈ views up t, w bs.length + (bs.map (stat w)).sum
          = w (t.children.length + up.length) + (t.children.map (stat w)).sum
            + (up.map (stat w)).sum)
      ∧ ((views up t).map fun bs => w bs.length).sum
          = w (t.children.length + up.length) + (t.children.map (stat w)).sum := by
  induction t using T.ind with
  | h cs ih =>
    intro up
    have hsplit : ∀ p ∈ splits cs,
        stat w p.2.1 + stat w (node (p.1 ++ (p.2.2 ++ up)))
          = w (cs.length + up.length) + (cs.map (stat w)).sum + (up.map (stat w)).sum := by
      intro p hp
      have h1 := mem_splits hp
      have h2 : (cs.map (stat w)).sum
          = (p.1.map (stat w)).sum + (stat w p.2.1 + (p.2.2.map (stat w)).sum) := by
        rw [← h1]; simp
      have h3 : (p.1 ++ (p.2.2 ++ up)).length + 1 = cs.length + up.length := by
        rw [← h1]; simp; omega
      rw [stat_node, h3, h2]
      simp only [List.map_append, List.sum_append]
      abel
    constructor
    · intro bs hbs
      rw [views_node, List.mem_cons] at hbs
      rcases hbs with rfl | hbs
      · simp only [children_node, List.length_append, List.map_append, List.sum_append]
        abel
      · obtain ⟨p, hp, hbs⟩ := List.mem_flatMap.mp hbs
        have := (ih p.2.1 (mid_mem_of_mem_splits hp) [node (p.1 ++ (p.2.2 ++ up))]).1 bs hbs
        rw [this, children_node, ← hsplit p hp]
        cases hc : p.2.1 with
        | node ds => simp [stat_node]
    · rw [views_node]
      simp only [List.map_cons, List.sum_cons, sum_map_flatMap, children_node,
        List.length_append]
      congr 1
      rw [← sum_mid_splits cs (stat w)]
      congr 1
      apply List.map_congr_left
      intro p hp
      rw [(ih p.2.1 (mid_mem_of_mem_splits hp) [node (p.1 ++ (p.2.2 ++ up))]).2]
      cases hc : p.2.1 with
      | node ds => simp [stat_node]

/-- In every view, the statistic of the vertex plus those of its branches is the total. -/
theorem stat_view {M : Type*} [AddCommMonoid M] (w : ℕ → M) (t : T) {bs : List T}
    (h : bs ∈ views [] t) :
    w bs.length + (bs.map (stat w)).sum = ((views [] t).map fun bs => w bs.length).sum := by
  have h1 := (stat_views_aux w t []).1 bs h
  have h2 := (stat_views_aux w t []).2
  simp at h1 h2
  rw [h1, h2]

theorem stat_one (t : T) : stat (fun _ => 1) t = t.size := by
  induction t using T.ind with
  | h cs ih =>
    rw [stat_node, size_node]
    congr 1
    congr 1
    exact List.map_congr_left ih

/-- The number of views is the number of vertices. -/
theorem length_views (t : T) : (views [] t).length = t.size := by
  have h2 := (stat_views_aux (fun _ => 1) t []).2
  rw [sum_map_const'] at h2
  cases t with
  | node cs =>
    simp only [children_node] at h2
    rw [size_node, ← List.map_congr_left (fun c _ => stat_one c)]
    simpa using h2

/-- Every view accounts for all the other vertices. -/
theorem view_size (t : T) {bs : List T} (h : bs ∈ views [] t) :
    1 + (bs.map size).sum = t.size := by
  have h1 := stat_view (fun _ => 1) t h
  rw [sum_map_const', length_views] at h1
  rw [← List.map_congr_left (fun c _ => stat_one c)]
  simpa using h1

theorem stat_id (t : T) : stat (fun d => d) t + 1 = 2 * t.size := by
  induction t using T.ind with
  | h cs ih =>
    rw [stat_node, size_node]
    have : ∀ l : List T, (∀ c ∈ l, stat (fun d => d) c + 1 = 2 * c.size) →
        (l.map (stat fun d => d)).sum + l.length = 2 * (l.map size).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihx =>
        intro hl
        have h1 := hl x (by simp)
        have h2 := ihx (fun c hc => hl c (by simp [hc]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have := this cs ih
    omega

/-- Handshake lemma: the degrees add up to `2 (n - 1)`. -/
theorem sum_length_views (t : T) : ((views [] t).map List.length).sum + 2 = 2 * t.size := by
  have h2 := (stat_views_aux (fun d => d) t []).2
  cases t with
  | node cs =>
    simp only [children_node, List.length_nil, add_zero] at h2
    have : ∀ l : List T, (l.map (stat fun d => d)).sum + l.length = 2 * (l.map size).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihx =>
        have h1 := stat_id x
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have h3 := this cs
    rw [size_node]
    have h4 : ((views [] (node cs)).map List.length).sum
        = ((views [] (node cs)).map fun bs => bs.length).sum := rfl
    omega

end T

end Leaf
