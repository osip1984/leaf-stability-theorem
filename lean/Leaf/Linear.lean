/-
Section 4.1 of the paper: the linearised form of `H` (Lemma 4.1) and the degree form of `B`
(Lemma 3.2, second part), both written as sums over the views of the tree.
-/
import Leaf.Greedy

namespace Leaf

open Finset

/-! ### Sums over lists of real numbers -/

theorem lsum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem lsum_const {α : Type*} (l : List α) (c : ℝ) :
    (l.map fun _ => c).sum = l.length * c := by
  rw [sum_map_const', nsmul_eq_mul]

theorem lsum_congr {α : Type*} {l : List α} {f g : α → ℝ} (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem lsum_cast {α : Type*} (l : List α) (f : α → ℕ) :
    (((l.map f).sum : ℕ) : ℝ) = (l.map fun x => (f x : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem sum_range_id_real (m : ℕ) : ∑ j ∈ range (m + 1), (j : ℝ) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

namespace T

/-! ### Global facts about the views, over the reals -/

theorem vsum_len (t : T) :
    ((views [] t).map fun bs => (bs.length : ℝ)).sum = 2 * (t.size : ℝ) - 2 := by
  have h := sum_length_views t
  have h2 : (((views [] t).map List.length).sum : ℝ) = 2 * (t.size : ℝ) - 2 := by
    have : (((views [] t).map List.length).sum : ℝ) + 2 = 2 * (t.size : ℝ) := by
      exact_mod_cast h
    linarith
  rw [← h2, lsum_cast]

theorem vsum_len_sub_one (t : T) :
    ((views [] t).map fun bs => ((bs.length : ℝ) - 1)).sum = (t.size : ℝ) - 2 := by
  rw [lsum_sub, vsum_len, lsum_const, length_views]
  ring

theorem view_size_real (t : T) {bs : List T} (h : bs ∈ views [] t) :
    (bs.map fun β => (β.size : ℝ)).sum = (t.size : ℝ) - 1 := by
  have h1 := view_size t h
  have h2 : (((bs.map size).sum : ℕ) : ℝ) = (t.size : ℝ) - 1 := by
    have : (1 : ℝ) + ((bs.map size).sum : ℕ) = (t.size : ℝ) := by exact_mod_cast h1
    linarith
  rw [← h2, lsum_cast]

/-- The edge-split formula over the reals. -/
theorem csum_real (t : T) (f : T → ℝ) :
    csum t f = ((views [] t).map fun bs => ((bs.length : ℝ) - 1) * (bs.map f).sum).sum := by
  have h := csum_eq t f
  have h2 : ((views [] t).map fun bs => ((bs.length : ℝ) - 1) * (bs.map f).sum).sum
      = ((views [] t).map fun bs => bs.length • (bs.map f).sum).sum
        - ((views [] t).map fun bs => (bs.map f).sum).sum := by
    rw [← lsum_sub]
    apply lsum_congr
    intro bs _
    rw [nsmul_eq_mul]
    ring
  linarith

/-! ### Lemma 4.1 -/

/-- `∑_{β ∈ bs} e (size β)`. -/
noncomputable def Se (bs : List T) : ℝ := (bs.map fun β => e β.size).sum

theorem a_eq_e (s : ℕ) : (a s : ℝ) = e s + lam * s + kap := by
  unfold e
  ring

theorem sum_a_range (m : ℕ) :
    ∑ j ∈ range (m + 1), (a j : ℝ) = E m + lam * (m * (m + 1) / 2) + kap * m := by
  have h1 : ∑ j ∈ range (m + 1), (a j : ℝ)
      = ∑ j ∈ range (m + 1), e j + lam * ∑ j ∈ range (m + 1), (j : ℝ)
        + ∑ _j ∈ range (m + 1), kap := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => a_eq_e j
  have h2 : ∑ j ∈ range (m + 1), e j = E m + e 0 := by
    rw [sum_range_succ']
    rfl
  have h3 : e 0 = -kap := by
    unfold e
    rw [a_zero]
    simp
  rw [h1, h2, h3, sum_range_id_real, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Lemma 4.1 (linearisation): for a tree with at least two vertices,
`H(T) = ∑_v (κ (d_v - 1)(d_v - 2) + (d_v - 1) ∑_{β at v} e_{|β|}) - 2 E_{n-2}`. -/
theorem H_lin (t : T) (hn : 2 ≤ t.size) :
    H t = ((views [] t).map fun bs =>
        kap * ((bs.length : ℝ) - 1) * ((bs.length : ℝ) - 2) + ((bs.length : ℝ) - 1) * Se bs).sum
      - 2 * E (t.size - 2) := by
  obtain ⟨m, hm⟩ : ∃ m, t.size = m + 2 := ⟨t.size - 2, by omega⟩
  -- the term `n (1 - a_n)`
  have hrec : (t.size : ℝ) * (1 - (a t.size : ℝ))
      = -2 * (E m + lam * (m * (m + 1) / 2) + kap * m) := by
    rw [← sum_a_range, hm]
    have h := a_rec m
    have h' : (((m : ℚ) + 2) * a (m + 2) : ℝ)
        = (((m : ℚ) + 2 + 2 * ∑ j ∈ range (m + 1), a j : ℚ) : ℝ) := by
      exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at h' ⊢
    linarith
  -- the sum over the components
  have hcs : (csum t fun γ => (a γ.size : ℝ))
      = ((views [] t).map fun bs =>
          (kap * ((bs.length : ℝ) - 1) * ((bs.length : ℝ) - 2) + ((bs.length : ℝ) - 1) * Se bs)
            + (lam * ((t.size : ℝ) - 1) + 2 * kap) * ((bs.length : ℝ) - 1)).sum := by
    rw [csum_real]
    apply lsum_congr
    intro bs hbs
    have h1 : (bs.map fun β => (a β.size : ℝ)).sum
        = Se bs + lam * ((t.size : ℝ) - 1) + kap * bs.length := by
      rw [← view_size_real t hbs, Se]
      have : (bs.map fun β => (a β.size : ℝ))
          = bs.map fun β => (e β.size + lam * (β.size : ℝ)) + kap := by
        apply List.map_congr_left
        intro β _
        exact a_eq_e β.size
      rw [this, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, lsum_const]
      ring
    rw [h1]
    ring
  unfold H
  rw [hrec, hcs, List.sum_map_add, List.sum_map_mul_left, vsum_len_sub_one, hm]
  have : m + 2 - 2 = m := by omega
  rw [this]
  push_cast
  ring

/-! ### The degree form of `B` -/

/-- The weight `(d - 2)⁺`. -/
def bw (d : ℕ) : ℕ := d - 2

theorem b_def (t : T) : b t = ((views [] t).map fun bs => bw bs.length).sum := rfl

theorem stat_bw (γ : T) :
    stat bw γ = b γ + (if 2 ≤ γ.children.length then 1 else 0) := by
  have h := (stat_views_aux bw γ []).2
  cases γ with
  | node ds =>
    simp only [children_node, List.length_nil, add_zero] at h
    rw [stat_node, b_def, h]
    simp only [children_node]
    unfold bw
    by_cases h2 : 2 ≤ ds.length
    · simp only [h2, ite_true]
      omega
    · simp only [h2, ite_false]
      omega

/-- Number of branches at a vertex whose root has at least two children (that is, whose
root is a branch vertex of the tree). -/
noncomputable def c2 (bs : List T) : ℝ :=
  (bs.map fun β => if 2 ≤ β.children.length then (1 : ℝ) else 0).sum

/-- `B(T) = ∑_v ((d_v + 1)(d_v - 2)⁺ + (d_v - 1) · #{neighbours of v of degree ≥ 3})`. -/
theorem Bq_eq (t : T) :
    Bq t = ((views [] t).map fun bs =>
      ((bs.length : ℝ) + 1) * (bw bs.length : ℝ) + ((bs.length : ℝ) - 1) * c2 bs).sum := by
  have hb : (b t : ℝ) = ((views [] t).map fun bs => (bw bs.length : ℝ)).sum := by
    rw [b_def, lsum_cast]
  have hcs : (csum t fun γ => (b γ : ℝ))
      = ((views [] t).map fun bs =>
          (b t : ℝ) * ((bs.length : ℝ) - 1)
            - ((bs.length : ℝ) - 1) * ((bw bs.length : ℝ) + c2 bs)).sum := by
    rw [csum_real]
    apply lsum_congr
    intro bs hbs
    have h1 : (bs.map fun β => (b β : ℝ)).sum
        = (bs.map fun β => ((stat bw β : ℕ) : ℝ)).sum - c2 bs := by
      rw [c2, ← lsum_sub]
      apply lsum_congr
      intro β _
      rw [stat_bw]
      split_ifs <;> simp
    have h2 := stat_view bw t hbs
    rw [← b_def] at h2
    have h3 : (bs.map fun β => ((stat bw β : ℕ) : ℝ)).sum = (b t : ℝ) - (bw bs.length : ℝ) := by
      rw [← lsum_cast, ← h2]
      push_cast
      ring
    rw [h1, h3]
    ring
  unfold Bq
  rw [hcs, lsum_sub, List.sum_map_mul_left, vsum_len_sub_one]
  have h4 : ((views [] t).map fun bs =>
        ((bs.length : ℝ) + 1) * (bw bs.length : ℝ) + ((bs.length : ℝ) - 1) * c2 bs)
      = (views [] t).map fun bs =>
        2 * (bw bs.length : ℝ) + ((bs.length : ℝ) - 1) * ((bw bs.length : ℝ) + c2 bs) := by
    apply List.map_congr_left
    intro bs _
    ring
  rw [h4, List.sum_map_add, List.sum_map_mul_left, ← hb]
  ring

end T

end Leaf

#print axioms Leaf.T.H_lin
#print axioms Leaf.T.Bq_eq
