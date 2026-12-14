/-
Sections 4.4 and 4.5 of the paper: the one-step inequality `H ≥ (2/105) B`, by cases on the
number of branch vertices (none: a path; one: a spider; at least two), and the stability
theorem that follows from it.
-/
import Leaf.Threads

namespace Leaf

open Finset

theorem E_zero : E 0 = 0 := by simp [E]

theorem E_succ (m : ℕ) : E (m + 1) = E m + e (m + 1) := by
  unfold E
  rw [sum_range_succ]

theorem e6_nonpos : e 6 ≤ 0 := by
  have h := tail_ge_e6 4 4 (le_refl 4) (le_refl 4)
  linarith

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by
  unfold c0
  norm_num

/-! ### Lists -/

theorem exists_pos_of_sum_pos {α : Type*} (f : α → ℕ) :
    ∀ l : List α, 0 < (l.map f).sum → ∃ x ∈ l, 0 < f x
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : 0 < f x
    · exact ⟨x, by simp, hx⟩
    · have h' : 0 < (xs.map f).sum := by
        simp only [List.map_cons, List.sum_cons] at h
        omega
      obtain ⟨y, hy, hy'⟩ := exists_pos_of_sum_pos f xs h'
      exact ⟨y, by simp [hy], hy'⟩

theorem filter_length_real (l : List ℕ) :
    ((l.filter (2 ≤ ·)).length : ℝ) = (l.map fun x => if 2 ≤ x then (1 : ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : 2 ≤ x
    · have h1 : (x :: xs).filter (2 ≤ ·) = x :: xs.filter (2 ≤ ·) := by
        simp [hx]
      rw [h1, List.length_cons, List.map_cons, List.sum_cons, ← ih, ite_eq_left hx]
      push_cast
      ring
    · have h1 : (x :: xs).filter (2 ≤ ·) = xs.filter (2 ≤ ·) := by
        simp [hx]
      rw [h1, List.map_cons, List.sum_cons, ← ih, ite_eq_right hx]
      ring

namespace T

theorem sum_split {M : Type*} [AddCommMonoid M] {l : List T} {p : List T × T × List T}
    (h : p ∈ splits l) (g : T → M) :
    (l.map g).sum = g p.2.1 + ((p.1 ++ p.2.2).map g).sum := by
  rw [← mem_splits h]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  abel

theorem length_le_sum_size (l : List T) : l.length ≤ (l.map size).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have := size_pos x
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem size_add_length_le {l : List T} {γ : T} (h : γ ∈ l) :
    γ.size + l.length ≤ (l.map size).sum + 1 := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · have := length_le_sum_size xs
      omega
    · have := ih h'
      have := size_pos x
      omega

/-! ### Branch vertices -/

/-- Indicator of the branch vertices (degree at least three). -/
def w3 (d : ℕ) : ℕ := if 3 ≤ d then 1 else 0

/-- Number of branch vertices of a tree. -/
def nbranch (t : T) : ℕ := ((views [] t).map fun bs => w3 bs.length).sum

theorem w3_one : w3 1 = 0 := rfl

theorem w3_of_le {d : ℕ} (h : 3 ≤ d) : w3 d = 1 := by
  unfold w3
  rw [ite_eq_left h]

theorem stat_view_w3 (t : T) {bs : List T} (h : bs ∈ views [] t) :
    w3 bs.length + (bs.map (stat w3)).sum = nbranch t :=
  stat_view w3 t h

theorem w3_view_le (t : T) {bs : List T} (hbs : bs ∈ views [] t) : w3 bs.length ≤ nbranch t :=
  le_sum_map_of_mem (fun bs : List T => w3 bs.length) hbs

/-- A branch is a hanging path exactly when it contains no branch vertex. -/
theorem lc_iff_stat (β : T) : lc β = true ↔ stat w3 β = 0 := by
  induction β using T.ind with
  | h cs ih =>
    rcases cs with _ | ⟨x, _ | ⟨y, r⟩⟩
    · simp [stat_node, w3]
    · have h := ih x (by simp)
      have h2 : stat w3 (node [x]) = stat w3 x := by
        rw [stat_node]
        simp [w3]
      rw [lc_single, h2]
      exact h
    · have h2 : lc (node (x :: y :: r)) = false := by rw [lc]
      have h3 : w3 ((x :: y :: r).length + 1) = 1 := by
        apply w3_of_le
        simp only [List.length_cons]
        omega
      rw [stat_node, h3, h2]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro h
        exfalso
        omega

theorem lc_of_stat {β : T} (h : stat w3 β = 0) : lc β = true := (lc_iff_stat β).mpr h

theorem not_lc_of_stat {β : T} (h : 0 < stat w3 β) : lc β = false := by
  cases hlc : lc β
  · rfl
  · have := (lc_iff_stat β).mp hlc
    omega

theorem three_le_size_of_not_lc (β : T) (h : lc β = false) : 3 ≤ β.size := by
  induction β using T.ind with
  | h cs ih =>
    rcases cs with _ | ⟨x, _ | ⟨y, r⟩⟩
    · simp at h
    · rw [lc_single] at h
      have := ih x (by simp) h
      rw [size_node]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · rw [size_node]
      have hx := size_pos x
      have hy := size_pos y
      simp only [List.map_cons, List.sum_cons]
      omega

theorem down_lc (β : T) (h : lc β = true) : down β = E (β.size - 1) := by
  induction β using T.ind with
  | h cs ih =>
    rcases cs with _ | ⟨x, _ | ⟨y, r⟩⟩
    · simp [size_node, E_zero]
    · rw [lc_single] at h
      have h1 := ih x (by simp) h
      have hx := size_pos x
      obtain ⟨j, hj⟩ : ∃ j, x.size = j + 1 := ⟨x.size - 1, by omega⟩
      have hs : (node [x]).size - 1 = j + 1 := by
        rw [size_node]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      rw [down_single, h1, hs, hj, E_succ, Nat.add_sub_cancel]
      ring
    · rw [lc] at h
      simp at h

theorem cup_lc (n : ℕ) (β : T) (h : lc β = true) (hn : β.size + 1 ≤ n) :
    cup n β = E (n - 2) - E (n - 1 - β.size) := by
  induction β using T.ind with
  | h cs ih =>
    rcases cs with _ | ⟨x, _ | ⟨y, r⟩⟩
    · have h0 : n - 1 - (node []).size = n - 2 := by
        rw [size_node]
        simp only [List.map_nil, List.sum_nil]
        omega
      rw [cup_nil, h0]
      ring
    · rw [lc_single] at h
      have hsz : (node [x]).size = x.size + 1 := by
        rw [size_node]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      rw [hsz] at hn ⊢
      have h1 := ih x (by simp) h (by omega)
      obtain ⟨j, hj⟩ : ∃ j, n - 1 - x.size = j + 1 := ⟨n - 1 - x.size - 1, by omega⟩
      have hj' : n - 1 - (x.size + 1) = j := by omega
      rw [cup_single, h1, hj', hj, E_succ]
      ring
    · rw [lc] at h
      simp at h

theorem lc_children (β : T) (h : lc β = true) :
    ¬ 2 ≤ β.children.length ∧ (β.children.length = 1 ↔ 2 ≤ β.size) := by
  cases β with
  | node cs =>
    rcases cs with _ | ⟨x, _ | ⟨y, r⟩⟩
    · simp [size_node]
    · have := size_pos x
      refine ⟨by simp, ?_⟩
      rw [size_node]
      simp only [children_node, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      constructor
      · intro _
        omega
      · intro _
        trivial
    · rw [lc] at h
      simp at h

/-- The thread entering a branch: `A` is the size of what hangs from its far end. -/
theorem chain_decomp (β : T) :
    ∃ A m : ℕ, β.size = A + m ∧ down β = ∑ k ∈ range m, e (A + k) ∧ (A = 1 ∨ 3 ≤ A) := by
  induction β using T.ind with
  | h cs ih =>
    rcases cs with _ | ⟨x, _ | ⟨y, r⟩⟩
    · exact ⟨1, 0, by simp [size_node], by simp, Or.inl rfl⟩
    · obtain ⟨A, m, h1, h2, h3⟩ := ih x (by simp)
      refine ⟨A, m + 1, ?_, ?_, h3⟩
      · rw [size_node]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · rw [down_single, sum_range_succ, h2, h1]
        ring
    · have hd : down (node (x :: y :: r)) = 0 := by rw [down]
      refine ⟨(node (x :: y :: r)).size, 0, by simp, ?_, Or.inr ?_⟩
      · rw [hd, sum_range_zero]
      · rw [size_node]
        have hx := size_pos x
        have hy := size_pos y
        simp only [List.map_cons, List.sum_cons]
        omega

/-! ### Sums over the views -/

theorem nbranch_mul (t : T) (c : ℝ) :
    (nbranch t : ℝ) * c = ((views [] t).map fun bs => if 3 ≤ bs.length then c else 0).sum := by
  unfold nbranch
  rw [lsum_cast, ← List.sum_map_mul_right]
  apply lsum_congr
  intro bs _
  by_cases h3 : 3 ≤ bs.length
  · rw [w3_of_le h3, ite_eq_left h3]
    simp
  · have h0 : w3 bs.length = 0 := by
      unfold w3
      rw [ite_eq_right h3]
    rw [h0, ite_eq_right h3]
    simp

theorem sum_branch_le (t : T) (c : ℝ) (f : List T → ℝ)
    (h : ∀ bs ∈ views [] t, (if 3 ≤ bs.length then c else 0) ≤ f bs) :
    (nbranch t : ℝ) * c ≤ ((views [] t).map f).sum := by
  rw [nbranch_mul]
  exact List.sum_le_sum h

theorem exists_branch_view (t : T) (hK : 1 ≤ nbranch t) :
    ∃ bs ∈ views [] t, 3 ≤ bs.length := by
  obtain ⟨bs, hbs, hpos⟩ := exists_pos_of_sum_pos (fun bs : List T => w3 bs.length)
    (views [] t) (by change 0 < nbranch t; omega)
  have hpos' : 0 < w3 bs.length := hpos
  refine ⟨bs, hbs, ?_⟩
  by_contra h
  have h0 : w3 bs.length = 0 := by
    unfold w3
    rw [ite_eq_right h]
  omega

theorem not_branch_of_path (t : T) (hK : nbranch t = 0) {bs : List T}
    (hbs : bs ∈ views [] t) : ¬ 3 ≤ bs.length := by
  intro h
  have h3 := w3_view_le t hbs
  rw [hK, w3_of_le h] at h3
  omega

/-! ### No branch vertex: the path -/

theorem SU1_of_path (t : T) (hK : nbranch t = 0) {bs : List T} (hbs : bs ∈ views [] t) :
    SU1 t.size bs = (if bs.length = 1 then 1 else 0) * E (t.size - 2) := by
  unfold SU1
  by_cases h1 : bs.length = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    obtain ⟨β, rfl⟩ := List.length_eq_one_iff.mp h1
    have h := stat_view_w3 t hbs
    simp only [List.length_singleton, w3_one, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, zero_add, add_zero] at h
    have hl : lc β = true := lc_of_stat (by omega)
    have hsz := view_size t hbs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsz
    have hc := cup_lc t.size β hl (by omega)
    have h0 : t.size - 1 - β.size = 0 := by omega
    rw [h0, E_zero] at hc
    simp [SU, U, hl, hc]
  · rw [ite_eq_right h1, ite_eq_right h1]
    simp

theorem leaves_of_path (t : T) (hn : 2 ≤ t.size) (hK : nbranch t = 0) :
    ((views [] t).map fun bs => if bs.length = 1 then (1 : ℝ) else 0).sum = 2 := by
  have h1 : ((views [] t).map fun bs => (bs.length : ℝ))
      = (views [] t).map fun bs => 2 - (if bs.length = 1 then (1 : ℝ) else 0) := by
    apply List.map_congr_left
    intro bs hbs
    have hne := view_ne_nil t hn hbs
    have h3 := w3_view_le t hbs
    rw [hK] at h3
    have h0 : bs.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
    have hlen : bs.length = 1 ∨ bs.length = 2 := by
      by_cases h4 : 3 ≤ bs.length
      · rw [w3_of_le h4] at h3
        omega
      · omega
    rcases hlen with h | h <;> rw [h] <;> norm_num
  have h2 := vsum_len t
  rw [h1, lsum_sub, lsum_const, length_views] at h2
  linarith

theorem Psi3_sum_path (t : T) (hK : nbranch t = 0) :
    ((views [] t).map (Psi3 t.size)).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hx
  unfold Psi3
  rw [ite_eq_right (not_branch_of_path t hK hbs)]

theorem SU1_sum_path (t : T) (hn : 2 ≤ t.size) (hK : nbranch t = 0) :
    ((views [] t).map (SU1 t.size)).sum = 2 * E (t.size - 2) := by
  have h2a : ((views [] t).map (SU1 t.size)).sum
      = ((views [] t).map fun bs =>
          (if bs.length = 1 then (1 : ℝ) else 0) * E (t.size - 2)).sum :=
    lsum_congr fun bs hbs => SU1_of_path t hK hbs
  rw [h2a, List.sum_map_mul_right, leaves_of_path t hn hK]

/-! ### One branch vertex: the spider -/

theorem size_list_pos (bs : List T) : ∀ ℓ ∈ bs.map size, 1 ≤ ℓ := by
  intro ℓ hℓ
  obtain ⟨β, _, rfl⟩ := List.mem_map.mp hℓ
  exact size_pos β

/-- At the branch vertex of a spider the local surplus is the explicit spider expression. -/
theorem Psi3_spider_eq (t : T) (hK : nbranch t = 1) {bs : List T} (hbs : bs ∈ views [] t)
    (h3 : 3 ≤ bs.length) :
    Psi3 t.size bs = spiderExpr (bs.map size) + 2 * E (t.size - 2) := by
  have hst := stat_view_w3 t hbs
  rw [w3_of_le h3] at hst
  have hsz := view_size t hbs
  have hlc : ∀ β ∈ bs, lc β = true := by
    intro β hβ
    have := le_sum_map_of_mem (stat w3) hβ
    exact lc_of_stat (by omega)
  have hS1 : (bs.map size).sum - 1 = t.size - 2 := by omega
  have hc2 : c2 bs = 0 := by
    unfold c2
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hx
    rw [ite_eq_right (lc_children β (hlc β hβ)).1]
  have hc1 : c1 bs = (((bs.map size).filter (2 ≤ ·)).length : ℝ) := by
    rw [filter_length_real, List.map_map]
    unfold c1
    apply lsum_congr
    intro β hβ
    have hiff := (lc_children β (hlc β hβ)).2
    simp only [Function.comp_apply]
    by_cases h : β.children.length = 1
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  have hsum : ((bs.length : ℝ) - 1) * Se bs + Sd bs + SU t.size bs
      = ((bs.map size).map fun ℓ => E (ℓ - 1) + ((bs.length : ℝ) - 1) * e ℓ
          + E ((bs.map size).sum - 1) - E ((bs.map size).sum - ℓ)).sum := by
    have h1 : ((bs.length : ℝ) - 1) * Se bs + Sd bs + SU t.size bs
        = (bs.map fun β => ((bs.length : ℝ) - 1) * e β.size + down β + U t.size β).sum := by
      rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left]
      rfl
    rw [h1, List.map_map]
    apply lsum_congr
    intro β hβ
    have hl := hlc β hβ
    have hle := le_sum_map_of_mem size hβ
    have hpos := size_pos β
    have hc := cup_lc t.size β hl (by omega)
    have hd := down_lc β hl
    have i1 : (bs.map size).sum - β.size = t.size - 1 - β.size := by omega
    simp only [Function.comp_apply]
    rw [hS1, i1, hd]
    unfold U
    rw [ite_eq_left hl, hc]
    ring
  have hlen : ((bs.map size).length : ℝ) = (bs.length : ℝ) := by rw [List.length_map]
  unfold Psi3 spiderExpr betaf
  rw [ite_eq_left h3, hlen, hc2, hc1, ← hsum, hS1]
  ring

theorem Psi3_spider (t : T) (hK : nbranch t = 1) {bs : List T} (hbs : bs ∈ views [] t)
    (h3 : 3 ≤ bs.length) : 2 * E (t.size - 2) ≤ Psi3 t.size bs := by
  rw [Psi3_spider_eq t hK hbs h3]
  have hsp := spider_nonneg (bs.map size) (by rw [List.length_map]; exact h3)
    (size_list_pos bs)
  linarith

/-! ### At least two branch vertices -/

theorem Psi3_two (t : T) (hK : 2 ≤ nbranch t) {bs : List T} (hbs : bs ∈ views [] t)
    (h3 : 3 ≤ bs.length) : (1 / 5 : ℝ) ≤ Psi3 t.size bs := by
  have hst := stat_view_w3 t hbs
  rw [w3_of_le h3] at hst
  have hsz := view_size t hbs
  have hd3 : (3 : ℝ) ≤ (bs.length : ℝ) := by exact_mod_cast h3
  -- every branch: its thread costs at most as much as a pendant path of two vertices
  have hA : ∀ β ∈ bs, e 1 + ((bs.length : ℝ) - 1) * e 2
      ≤ ((bs.length : ℝ) - 1) * e β.size + down β := by
    intro β _
    obtain ⟨A, m, h1, h2, hAm⟩ := chain_decomp β
    have := thread_bound A m bs.length h3 hAm
    rw [h1, h2]
    linarith
  -- every branch: the reversed thread is at least `e 6`
  have hB : ∀ p ∈ splits bs, e 6 ≤ U t.size p.2.1 := by
    intro p hp
    unfold U
    by_cases hl : lc p.2.1 = true
    · rw [ite_eq_left hl]
      have h0 : stat w3 p.2.1 = 0 := (lc_iff_stat _).mp hl
      have hs1 := sum_split hp (stat w3)
      have hs2 := sum_split hp size
      have hβpos := size_pos p.2.1
      obtain ⟨γ, hγ, hγ'⟩ := exists_pos_of_sum_pos (stat w3) (p.1 ++ p.2.2) (by omega)
      have hγ3 := three_le_size_of_not_lc γ (not_lc_of_stat hγ')
      have h4 := size_add_length_le hγ
      have h5 := length_rest hp
      have hc := cup_lc t.size p.2.1 hl (by omega)
      rw [hc]
      exact tail_ge_e6 _ _ (by omega) (by omega)
    · rw [ite_eq_right hl]
      exact e6_nonpos
  have hS : (bs.length : ℝ) * (e 1 + ((bs.length : ℝ) - 1) * e 2)
      ≤ ((bs.length : ℝ) - 1) * Se bs + Sd bs := by
    have h1 : ((bs.length : ℝ) - 1) * Se bs + Sd bs
        = (bs.map fun β => ((bs.length : ℝ) - 1) * e β.size + down β).sum := by
      rw [List.sum_map_add, List.sum_map_mul_left]
      rfl
    have h2 : (bs.length : ℝ) * (e 1 + ((bs.length : ℝ) - 1) * e 2)
        = (bs.map fun _ => e 1 + ((bs.length : ℝ) - 1) * e 2).sum := by
      rw [lsum_const]
    rw [h1, h2]
    exact List.sum_le_sum hA
  have hU : (bs.length : ℝ) * e 6 ≤ SU t.size bs := by
    have h1 : SU t.size bs = ((splits bs).map fun p => U t.size p.2.1).sum := by
      rw [sum_mid_splits bs (U t.size)]
      rfl
    have h2 : (bs.length : ℝ) * e 6 = ((splits bs).map fun _ => e 6).sum := by
      rw [lsum_const, length_splits]
    rw [h1, h2]
    exact List.sum_le_sum hB
  have hbeta : c1 bs + ((bs.length : ℝ) - 1) * c2 bs
      ≤ (bs.length : ℝ) * ((bs.length : ℝ) - 1) := by
    have h1 : c1 bs + ((bs.length : ℝ) - 1) * c2 bs
        = (bs.map fun β => (if β.children.length = 1 then (1 : ℝ) else 0)
            + ((bs.length : ℝ) - 1) * (if 2 ≤ β.children.length then (1 : ℝ) else 0)).sum := by
      rw [List.sum_map_add, List.sum_map_mul_left]
      rfl
    have h2 : (bs.length : ℝ) * ((bs.length : ℝ) - 1)
        = (bs.map fun _ => (bs.length : ℝ) - 1).sum := by
      rw [lsum_const]
    rw [h1, h2]
    apply List.sum_le_sum
    intro β _
    by_cases ha : β.children.length = 1
    · have hb : ¬ 2 ≤ β.children.length := by omega
      rw [ite_eq_left ha, ite_eq_right hb]
      linarith
    · rw [ite_eq_right ha]
      by_cases hb : 2 ≤ β.children.length
      · rw [ite_eq_left hb]
        linarith
      · rw [ite_eq_right hb]
        linarith
  have hp := psi_bound bs.length h3
  have hb' : c0 * betaf bs ≤ c0 * (((bs.length : ℝ) + 1) * ((bs.length : ℝ) - 2)
      + (bs.length : ℝ) * ((bs.length : ℝ) - 1)) := by
    apply mul_le_mul_of_nonneg_left _ c0_nonneg
    unfold betaf
    linarith
  unfold Psi3
  rw [ite_eq_left h3]
  linarith

theorem six_le_size (t : T) (hK : 2 ≤ nbranch t) : 6 ≤ t.size := by
  obtain ⟨bs, hbs, h3⟩ := exists_branch_view t (by omega)
  have hst := stat_view_w3 t hbs
  rw [w3_of_le h3] at hst
  obtain ⟨γ, hγ, hγ'⟩ := exists_pos_of_sum_pos (stat w3) bs (by omega)
  have hγ3 := three_le_size_of_not_lc γ (not_lc_of_stat hγ')
  have h4 := size_add_length_le hγ
  have hsz := view_size t hbs
  omega

theorem SU1_of_branch (t : T) (hK : 1 ≤ nbranch t) {bs : List T} (hbs : bs ∈ views [] t) :
    SU1 t.size bs = 0 := by
  unfold SU1
  by_cases h1 : bs.length = 1
  · rw [ite_eq_left h1]
    obtain ⟨β, rfl⟩ := List.length_eq_one_iff.mp h1
    have h := stat_view_w3 t hbs
    simp only [List.length_singleton, w3_one, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, zero_add, add_zero] at h
    have hl : lc β = false := not_lc_of_stat (by omega)
    simp [SU, U, hl]
  · rw [ite_eq_right h1]

theorem SU1_sum_branch (t : T) (hK : 1 ≤ nbranch t) :
    ((views [] t).map (SU1 t.size)).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hx
  exact SU1_of_branch t hK hbs

/-! ### The one-step inequality and the theorem -/

theorem single_of_size {t : T} (hn : ¬ 2 ≤ t.size) : t = node [] := by
  cases t with
  | node cs =>
    rcases cs with _ | ⟨x, xs⟩
    · rfl
    · exfalso
      rw [size_node] at hn
      have := size_pos x
      simp only [List.map_cons, List.sum_cons] at hn
      omega

theorem H_Bq_single : H (node []) = 0 ∧ Bq (node []) = 0 := by
  have hv : views [] (node []) = [[]] := by
    rw [views_node]
    simp
  constructor
  · unfold H csum comps
    rw [hv]
    simp [size_node, a_one]
  · unfold Bq csum comps b
    rw [hv]
    simp [size_node]

/-- Theorem 3.3 (one-step inequality): `H(T) ≥ (2/105) B(T)` for every tree. -/
theorem onestep (t : T) : c0 * Bq t ≤ H t := by
  by_cases hn : 2 ≤ t.size
  · have hf := onestep_formula t hn
    suffices hmain : 0 ≤ ((views [] t).map (Psi3 t.size)).sum
        + ((views [] t).map (SU1 t.size)).sum - 2 * E (t.size - 2) by linarith
    rcases Nat.lt_or_ge (nbranch t) 1 with hK | hK
    · -- no branch vertex: the tree is a path and both sides vanish
      have hK0 : nbranch t = 0 := by omega
      rw [Psi3_sum_path t hK0, SU1_sum_path t hn hK0]
      linarith
    · rw [SU1_sum_branch t hK]
      rcases Nat.lt_or_ge (nbranch t) 2 with hK2 | hK2
      · -- exactly one branch vertex: a spider
        have hK1 : nbranch t = 1 := by omega
        have h1 := sum_branch_le t (2 * E (t.size - 2)) (Psi3 t.size) (by
          intro bs hbs
          by_cases h3 : 3 ≤ bs.length
          · rw [ite_eq_left h3]
            exact Psi3_spider t hK1 hbs h3
          · rw [ite_eq_right h3]
            simp [Psi3, h3])
        rw [hK1] at h1
        norm_num at h1
        linarith
      · -- at least two branch vertices
        have h1 := sum_branch_le t (1 / 5) (Psi3 t.size) (by
          intro bs hbs
          by_cases h3 : 3 ≤ bs.length
          · rw [ite_eq_left h3]
            exact Psi3_two t hK2 hbs h3
          · rw [ite_eq_right h3]
            simp [Psi3, h3])
        have h6 := six_le_size t hK2
        have hE := E_le (t.size - 2) (by omega)
        have hK' : (2 : ℝ) ≤ (nbranch t : ℝ) := by exact_mod_cast hK2
        linarith
  · -- a single vertex
    rw [single_of_size hn, H_Bq_single.1, H_Bq_single.2]
    simp

/-- **Stability theorem.** For every tree `T` on `n` vertices,
`X(T) - X(P_n) ≥ (2/105) · ∑_v (deg v - 2)⁺`. -/
theorem stability (t : T) : c0 * (b t : ℝ) ≤ D t :=
  stability_of_onestep onestep t

/-! ### Strictness: the equality case -/

theorem lsum_pos {α : Type*} (l : List α) (f : α → ℝ) (h0 : ∀ x ∈ l, 0 ≤ f x)
    (h1 : ∃ x ∈ l, 0 < f x) : 0 < (l.map f).sum := by
  induction l with
  | nil =>
    obtain ⟨x, hx, _⟩ := h1
    simp at hx
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    have hy := h0 y (by simp)
    have hys : 0 ≤ (ys.map f).sum := by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact h0 w (by simp [hw])
    obtain ⟨x, hx, hpos⟩ := h1
    rcases List.mem_cons.mp hx with hxy | hx'
    · rw [hxy] at hpos
      linarith
    · have := ih (fun z hz => h0 z (by simp [hz])) ⟨x, hx', hpos⟩
      linarith

/-- Strict one-step inequality for every tree that is neither a path nor the spider
`S(2,2,2)`. -/
theorem onestep_strict (t : T) (hK : 1 ≤ nbranch t)
    (h222 : ∀ bs ∈ views [] t, bs.map size ≠ [2, 2, 2]) : c0 * Bq t < H t := by
  obtain ⟨bs0, hbs0, h30⟩ := exists_branch_view t hK
  have hn : 2 ≤ t.size := by
    have h1 := view_size t hbs0
    have h2 := length_le_sum_size bs0
    omega
  have hf := onestep_formula t hn
  rw [SU1_sum_branch t hK] at hf
  suffices hmain : 0 < ((views [] t).map (Psi3 t.size)).sum - 2 * E (t.size - 2) by linarith
  rcases Nat.lt_or_ge (nbranch t) 2 with hK2 | hK2
  · have hK1 : nbranch t = 1 := by omega
    have h1 : ((views [] t).map (Psi3 t.size)).sum
        = ((views [] t).map fun bs => (if 3 ≤ bs.length then 2 * E (t.size - 2) else 0)
            + (if 3 ≤ bs.length then spiderExpr (bs.map size) else 0)).sum := by
      apply lsum_congr
      intro bs hbs
      by_cases h3 : 3 ≤ bs.length
      · rw [ite_eq_left h3, ite_eq_left h3, Psi3_spider_eq t hK1 hbs h3]
        ring
      · rw [ite_eq_right h3, ite_eq_right h3]
        simp [Psi3, h3]
    have h2 : 0 < ((views [] t).map fun bs =>
        if 3 ≤ bs.length then spiderExpr (bs.map size) else 0).sum := by
      apply lsum_pos
      · intro bs _
        by_cases h3 : 3 ≤ bs.length
        · rw [ite_eq_left h3]
          exact spider_nonneg (bs.map size) (by rw [List.length_map]; exact h3)
            (size_list_pos bs)
        · rw [ite_eq_right h3]
      · refine ⟨bs0, hbs0, ?_⟩
        rw [ite_eq_left h30]
        exact spider_pos (bs0.map size) (by rw [List.length_map]; exact h30)
          (size_list_pos bs0) (h222 bs0 hbs0)
    rw [h1, List.sum_map_add, ← nbranch_mul, hK1]
    norm_num
    linarith
  · have h1 := sum_branch_le t (1 / 5) (Psi3 t.size) (by
      intro bs hbs
      by_cases h3 : 3 ≤ bs.length
      · rw [ite_eq_left h3]
        exact Psi3_two t hK2 hbs h3
      · rw [ite_eq_right h3]
        simp [Psi3, h3])
    have h6 := six_le_size t hK2
    have hE := E_le (t.size - 2) (by omega)
    have hK' : (2 : ℝ) ≤ (nbranch t : ℝ) := by exact_mod_cast hK2
    linarith

/-- Strict stability: the inequality of the theorem is strict unless the tree is a path or
the spider `S(2,2,2)`. -/
theorem stability_strict (t : T) (hK : 1 ≤ nbranch t)
    (h222 : ∀ bs ∈ views [] t, bs.map size ≠ [2, 2, 2]) : c0 * (b t : ℝ) < D t := by
  have hD := size_mul_D t
  have hIH : (csum t fun γ => c0 * (b γ : ℝ)) ≤ csum t D :=
    csum_le fun _ _ γ _ => stability γ
  rw [csum_mul_left] at hIH
  have h1t := onestep_strict t hK h222
  unfold Bq at h1t
  have hpos : (0 : ℝ) < t.size := by exact_mod_cast size_pos t
  have h2 : (t.size : ℝ) * (c0 * (b t : ℝ)) < (t.size : ℝ) * D t := by
    rw [hD]
    linarith
  exact lt_of_mul_lt_mul_left h2 hpos.le

/-- If equality holds in the theorem, the tree is a path or has a vertex with exactly three
branches of two vertices each (that is, it is the spider `S(2,2,2)`). -/
theorem eq_case (t : T) (h : D t = c0 * (b t : ℝ)) :
    nbranch t = 0 ∨ ∃ bs ∈ views [] t, bs.map size = [2, 2, 2] := by
  by_contra hcon
  push Not at hcon
  have := stability_strict t (by omega) hcon.2
  linarith

end T

end Leaf

#print axioms Leaf.T.Psi3_two
#print axioms Leaf.T.onestep
#print axioms Leaf.T.onestep_strict
