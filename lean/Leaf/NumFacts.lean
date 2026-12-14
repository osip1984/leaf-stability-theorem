/-
The numerical facts about the path numbers `a n` and the errors `e s` that are used by the
combinatorial part of the proof (Sections 2 and 4 of the paper).

The statements below are the interface; they must not be changed.
-/
import Leaf.Defs

namespace Leaf

open Finset

open Filter Topology

/-! ### The rational part -/

/-- `δ_n = a_n - a_{n-1}`. -/
private def dl (n : ℕ) : ℚ := ∑ j ∈ range n, (-2 : ℚ) ^ j / ((j + 1).factorial : ℚ)

private lemma a_succ (n : ℕ) : a (n + 1) = a n + dl (n + 1) := by
  unfold a dl
  rw [sum_range_succ]

private lemma dl_succ (n : ℕ) :
    dl (n + 1) = dl n + (-2 : ℚ) ^ n / ((n + 1).factorial : ℚ) := by
  unfold dl
  rw [sum_range_succ]

private lemma term_rec (m : ℕ) :
    ((m : ℚ) + 2) * ((-2 : ℚ) ^ (m + 1) / ((m + 2).factorial : ℚ))
      = -2 * ((-2 : ℚ) ^ m / ((m + 1).factorial : ℚ)) := by
  have h : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ (m + 1)]; push_cast; ring
  have h1 : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  rw [h, pow_succ]
  field_simp

private lemma a_two : a 2 = 1 := by
  norm_num [a, Finset.sum_range_succ, Nat.factorial]

private lemma a_three : a 3 = 5 / 3 := by
  norm_num [a, Finset.sum_range_succ, Nat.factorial]

private lemma a_four : a 4 = 2 := by
  norm_num [a, Finset.sum_range_succ, Nat.factorial]

private lemma a_five : a 5 = 37 / 15 := by
  norm_num [a, Finset.sum_range_succ, Nat.factorial]

private lemma a_six : a 6 = 26 / 9 := by
  norm_num [a, Finset.sum_range_succ, Nat.factorial]

private lemma dl_aux (n : ℕ) : ((n : ℚ) + 3) * dl (n + 3) = 1 + a (n + 1) - dl (n + 2) := by
  induction n with
  | zero => norm_num [a, dl, Finset.sum_range_succ, Nat.factorial]
  | succ n ih =>
    have h1 := dl_succ (n + 3)
    have h2 := dl_succ (n + 2)
    have h3 := a_succ (n + 1)
    have h4 := term_rec (n + 2)
    push_cast at h4 ⊢
    rw [show n + 1 + 3 = n + 3 + 1 from rfl, show n + 1 + 2 = n + 2 + 1 from rfl,
      show n + 1 + 1 = n + 2 from rfl, h1, h3]
    rw [h2] at ih ⊢
    rw [show n + 2 + 2 = n + 4 from rfl, show n + 2 + 1 = n + 3 from rfl] at h4
    linear_combination ih + h4

theorem a_zero : a 0 = 0 := by
  simp [a]

theorem a_one : a 1 = 1 := by
  simp [a]

/-- The path recurrence `n a_n = n + 2 ∑_{j ≤ n-2} a_j` (equation (3) of the paper). -/
theorem a_rec (n : ℕ) :
    ((n : ℚ) + 2) * a (n + 2) = ((n : ℚ) + 2) + 2 * ∑ j ∈ range (n + 1), a j := by
  induction n with
  | zero => norm_num [a, Finset.sum_range_succ, Nat.factorial]
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := a_succ (n + 2)
    have h2 := a_succ (n + 1)
    have h3 := dl_aux n
    push_cast
    rw [show n + 1 + 2 = n + 2 + 1 from rfl, h1]
    rw [show n + 1 + 1 = n + 2 from rfl] at h2
    linear_combination ih + h3 + h2

/-! ### The analytic part: the alternating tail of the exponential series -/

/-- `H n = 2^n / (n+1)!`, the absolute value of the `n`-th term of `δ`. -/
private noncomputable def H (n : ℕ) : ℝ := 2 ^ n / ((n + 1).factorial : ℝ)

private lemma H_pos (n : ℕ) : 0 < H n := by unfold H; positivity

private lemma H_succ (n : ℕ) : H (n + 1) * ((n : ℝ) + 2) = 2 * H n := by
  unfold H
  have h : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (n + 1)]; push_cast; ring
  have h1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [h, pow_succ]
  field_simp

private lemma H_antitone : Antitone H := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  have h := H_succ n
  have hp := H_pos n
  have hp' := H_pos (n + 1)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma dl_cast (n : ℕ) : ((dl n : ℚ) : ℝ) = ∑ i ∈ range n, (-1 : ℝ) ^ i * H i := by
  unfold dl H
  push_cast
  refine sum_congr rfl (fun i _ => ?_)
  rw [neg_pow, mul_div_assoc]

private lemma dl_cast' (n : ℕ) :
    ((dl n : ℚ) : ℝ) = (1 - ∑ i ∈ range (n + 1), (-2 : ℝ) ^ i / (i.factorial : ℝ)) / 2 := by
  rw [sum_range_succ']
  have h : ∀ i : ℕ, (-2 : ℝ) ^ (i + 1) / ((i + 1).factorial : ℝ)
      = -2 * ((-2 : ℝ) ^ i / ((i + 1).factorial : ℝ)) := by
    intro i; rw [pow_succ]; ring
  simp only [h, ← mul_sum]
  unfold dl
  push_cast
  simp

private lemma tendsto_dl : Tendsto (fun n => ((dl n : ℚ) : ℝ)) atTop (𝓝 lam) := by
  have h1 : HasSum (fun n : ℕ => (-2 : ℝ) ^ n / (n.factorial : ℝ)) η := by
    have := NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this
  have h2 := h1.tendsto_sum_nat
  have h3 : Tendsto (fun n => ∑ i ∈ range (n + 1), (-2 : ℝ) ^ i / (i.factorial : ℝ))
      atTop (𝓝 η) := h2.comp (tendsto_add_atTop_nat 1)
  have h4 : Tendsto (fun n => (1 - ∑ i ∈ range (n + 1), (-2 : ℝ) ^ i / (i.factorial : ℝ)) / 2)
      atTop (𝓝 ((1 - η) / 2)) := (tendsto_const_nhds.sub h3).div_const 2
  exact h4.congr (fun n => (dl_cast' n).symm)

/-- `ρ_n = δ_n - λ`. -/
private noncomputable def rho (n : ℕ) : ℝ := ((dl n : ℚ) : ℝ) - lam

private lemma rho_succ (n : ℕ) : rho (n + 1) = rho n + (-1 : ℝ) ^ n * H n := by
  unfold rho
  rw [dl_cast, dl_cast, sum_range_succ]; ring

private lemma tendsto_alt : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * H i) atTop (𝓝 lam) := by
  have := tendsto_dl
  simp only [dl_cast] at this
  exact this

private lemma rho_even (k : ℕ) : rho (2 * k) ≤ 0 := by
  have := Antitone.alternating_series_le_tendsto tendsto_alt H_antitone k
  unfold rho; rw [dl_cast]; linarith

private lemma rho_odd (k : ℕ) : 0 ≤ rho (2 * k + 1) := by
  have := Antitone.tendsto_le_alternating_series tendsto_alt H_antitone k
  unfold rho; rw [dl_cast]; linarith

/-- `R n = |ρ_n|`. -/
private noncomputable def R (n : ℕ) : ℝ := (-1 : ℝ) ^ (n + 1) * rho n

private lemma R_nonneg (n : ℕ) : 0 ≤ R n := by
  unfold R
  rcases Nat.even_or_odd n with h | h
  · have h' : Odd (n + 1) := h.add_one
    rw [h'.neg_one_pow]
    obtain ⟨k, rfl⟩ := h
    have := rho_even k
    rw [two_mul] at this
    linarith
  · have h' : Even (n + 1) := h.add_one
    rw [h'.neg_one_pow]
    obtain ⟨k, rfl⟩ := h
    have := rho_odd k
    linarith

private lemma R_add (n : ℕ) : R n + R (n + 1) = H n := by
  unfold R
  have hs : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [rho_succ, pow_succ, pow_succ]
  linear_combination (H n) * hs

private lemma e_succ (n : ℕ) : e (n + 1) = e n + rho (n + 1) := by
  unfold e rho
  rw [a_succ]; push_cast; ring

private lemma e_eq_rho (n : ℕ) : e (n + 1) = ((n : ℝ) + 2) * rho (n + 1) + 2 * rho n := by
  induction n with
  | zero =>
    simp [e, rho, a_one, dl, lam, kap]
    ring
  | succ n ih =>
    have h0 := e_succ (n + 1)
    have h1 := rho_succ (n + 1)
    have h2 := rho_succ n
    have hH := H_succ n
    push_cast
    linear_combination h0 + ih - ((n : ℝ) + 2) * h1 - 2 * h2 + (-1 : ℝ) ^ n * hH

/-- `u n = |e_n|` (for `n ≥ 1`). -/
private noncomputable def u (n : ℕ) : ℝ := (-1 : ℝ) ^ (n + 1) * e n

private lemma e_eq_u (n : ℕ) : e n = (-1 : ℝ) ^ (n + 1) * u n := by
  unfold u
  have hs : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-e n) * hs

private lemma u_eq_R (n : ℕ) : u (n + 1) = ((n : ℝ) + 2) * R (n + 1) - 2 * R n := by
  unfold u R
  rw [e_eq_rho]
  ring

private lemma u_eq1 (n : ℕ) : u (n + 1) = H (n + 2) - ((n : ℝ) + 4) * R (n + 4) := by
  have e0 := u_eq_R n
  have r0 := R_add n
  have r1 := R_add (n + 1)
  have r2 := R_add (n + 2)
  have r3 := R_add (n + 3)
  have f0 := H_succ n
  have f1 := H_succ (n + 1)
  have f2 := H_succ (n + 2)
  push_cast at f1 f2
  linear_combination e0 - 2 * r0 + ((n : ℝ) + 4) * r1 - ((n : ℝ) + 4) * r2
    + ((n : ℝ) + 4) * r3 + f0 - f1 + f2

private lemma u_le (n : ℕ) : u (n + 1) ≤ H (n + 2) := by
  have h1 := u_eq1 n
  have h := R_nonneg (n + 4)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma u_ge (n : ℕ) : ((n : ℝ) + 1) * H (n + 2) ≤ ((n : ℝ) + 5) * u (n + 1) := by
  have e1 := u_eq1 n
  have r4 := R_add (n + 4)
  have f2 := H_succ (n + 2)
  have f3 := H_succ (n + 3)
  push_cast at f2 f3
  have h := R_nonneg (n + 5)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : ((n : ℝ) + 5) * u (n + 1)
      = ((n : ℝ) + 1) * H (n + 2) + ((n : ℝ) + 4) * ((n : ℝ) + 5) * R (n + 5) := by
    linear_combination ((n : ℝ) + 5) * e1 - ((n : ℝ) + 4) * ((n : ℝ) + 5) * r4
      - ((n : ℝ) + 4) * f3 - 2 * f2
  rw [key]
  have : 0 ≤ ((n : ℝ) + 4) * ((n : ℝ) + 5) * R (n + 5) := by positivity
  linarith

private lemma u_pos (n : ℕ) : 0 < u (n + 1) := by
  have h1 := u_ge n
  have h2 := H_pos (n + 2)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 : (0 : ℝ) < (n : ℝ) + 5 := by positivity
  have h3 : 0 < ((n : ℝ) + 1) * H (n + 2) := by positivity
  by_contra hcon
  have hcon' : u (n + 1) ≤ 0 := not_lt.1 hcon
  have : ((n : ℝ) + 5) * u (n + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h5.le hcon'
  linarith

private lemma u_anti_tail (n : ℕ) : u (n + 4) ≤ u (n + 3) := by
  have h1 := u_le (n + 3)
  have h2 := u_ge (n + 2)
  have h3 := H_succ (n + 4)
  push_cast at h2 h3
  have hH := H_pos (n + 5)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3' : 2 * ((n : ℝ) + 3) * H (n + 4) = ((n : ℝ) + 3) * ((n : ℝ) + 6) * H (n + 5) := by
    linear_combination -((n : ℝ) + 3) * h3
  have h4 : ((n : ℝ) + 7) * H (n + 5) ≤ ((n : ℝ) + 7) * u (n + 3) := by
    nlinarith [mul_nonneg hn hH.le, mul_nonneg (mul_nonneg hn hn) hH.le]
  have h7 : (0 : ℝ) < (n : ℝ) + 7 := by positivity
  have h5 : ((n : ℝ) + 7) * u (n + 4) ≤ ((n : ℝ) + 7) * H (n + 5) :=
    mul_le_mul_of_nonneg_left h1 h7.le
  exact le_of_mul_le_mul_left (h5.trans h4) h7

/-! ### Explicit values -/

private lemma eta_bounds : (0.13533 : ℝ) < η ∧ η < 0.13534 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : η * (Real.exp 1 * Real.exp 1) = 1 := by
    unfold η
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have hpos : 0 < η := Real.exp_pos _
  generalize Real.exp 1 = x at h1 h2 h3
  have hx1 : (7.389 : ℝ) < x * x := by nlinarith
  have hx2 : x * x < (7.3891 : ℝ) := by nlinarith
  constructor
  · nlinarith [mul_pos hpos (sub_pos.2 hx2)]
  · nlinarith [mul_pos hpos (sub_pos.2 hx1)]

private lemma e_one : e 1 = 2 * η := by
  unfold e lam kap; rw [a_one]; push_cast; ring

private lemma e_two : e 2 = -1 / 2 + 5 / 2 * η := by
  unfold e lam kap; rw [a_two]; push_cast; ring

private lemma e_three : e 3 = -1 / 3 + 3 * η := by
  unfold e lam kap; rw [a_three]; push_cast; ring

private lemma e_four : e 4 = -1 / 2 + 7 / 2 * η := by
  unfold e lam kap; rw [a_four]; push_cast; ring

private lemma e_five : e 5 = -8 / 15 + 4 * η := by
  unfold e lam kap; rw [a_five]; push_cast; ring

private lemma e_six : e 6 = -11 / 18 + 9 / 2 * η := by
  unfold e lam kap; rw [a_six]; push_cast; ring

private lemma E_zero : E 0 = 0 := by simp [E]

private lemma E_succ (m : ℕ) : E (m + 1) = E m + e (m + 1) := by
  unfold E; rw [sum_range_succ]

private lemma E_one : E 1 = 2 * η := by
  have h := E_succ 0
  norm_num at h
  rw [h, E_zero, e_one]; ring

private lemma E_two : E 2 = -1 / 2 + 9 / 2 * η := by
  have h := E_succ 1
  norm_num at h
  rw [h, E_one, e_two]; ring

private lemma E_three : E 3 = -5 / 6 + 15 / 2 * η := by
  have h := E_succ 2
  norm_num at h
  rw [h, E_two, e_three]; ring

private lemma E_four : E 4 = -4 / 3 + 11 * η := by
  have h := E_succ 3
  norm_num at h
  rw [h, E_three, e_four]; ring

private lemma E_five : E 5 = -28 / 15 + 15 * η := by
  have h := E_succ 4
  norm_num at h
  rw [h, E_four, e_five]; ring

private lemma u_anti (n : ℕ) : u (n + 2) ≤ u (n + 1) := by
  obtain ⟨h1, h2⟩ := eta_bounds
  rcases n with _ | _ | n
  · have hu1 : u 1 = 2 * η := by unfold u; rw [e_one]; ring
    have hu2 : u 2 = 1 / 2 - 5 / 2 * η := by unfold u; rw [e_two]; ring
    show u 2 ≤ u 1
    rw [hu1, hu2]; linarith
  · have hu2 : u 2 = 1 / 2 - 5 / 2 * η := by unfold u; rw [e_two]; ring
    have hu3 : u 3 = -1 / 3 + 3 * η := by unfold u; rw [e_three]; ring
    show u 3 ≤ u 2
    rw [hu2, hu3]; linarith
  · exact u_anti_tail n

private lemma u_anti_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : u j ≤ u i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    exact (u_anti n).trans ih

/-! ### Sign pattern and monotonicity of the errors -/

private lemma e_sign (n : ℕ) :
    (Even n → 0 < e (n + 1) ∧ 0 ≤ e (n + 1) + e (n + 1 + 1)) ∧
    (Odd n → e (n + 1) < 0 ∧ e (n + 1) + e (n + 1 + 1) ≤ 0) := by
  have h1 := e_eq_u (n + 1)
  have h2 := e_eq_u (n + 1 + 1)
  have hp := u_pos n
  have ha := u_anti n
  constructor
  · intro hn
    simp only [pow_succ, hn.neg_one_pow] at h1 h2
    constructor <;> linarith
  · intro hn
    simp only [pow_succ, hn.neg_one_pow] at h1 h2
    constructor <;> linarith

private lemma block (m : ℕ) : ∀ n : ℕ,
    (Even n → 0 ≤ ∑ k ∈ range m, e (n + 1 + k) ∧ ∑ k ∈ range m, e (n + 1 + k) ≤ e (n + 1)) ∧
    (Odd n → e (n + 1) ≤ ∑ k ∈ range m, e (n + 1 + k) ∧ ∑ k ∈ range m, e (n + 1 + k) ≤ 0) := by
  induction m with
  | zero =>
    intro n
    have := e_sign n
    simp only [range_zero, sum_empty]
    exact ⟨fun h => ⟨le_refl _, (this.1 h).1.le⟩, fun h => ⟨(this.2 h).1.le, le_refl _⟩⟩
  | succ m ih =>
    intro n
    have hs := e_sign n
    have hi := ih (n + 1)
    have hsum : ∑ k ∈ range (m + 1), e (n + 1 + k)
        = e (n + 1) + ∑ k ∈ range m, e (n + 1 + 1 + k) := by
      rw [sum_range_succ', add_comm]
      congr 1
      refine sum_congr rfl (fun k _ => ?_)
      congr 1; omega
    rw [hsum]
    constructor
    · intro h
      have h' : Odd (n + 1) := h.add_one
      obtain ⟨hs1, hs2⟩ := hs.1 h
      obtain ⟨hi1, hi2⟩ := hi.2 h'
      constructor <;> linarith
    · intro h
      have h' : Even (n + 1) := h.add_one
      obtain ⟨hs1, hs2⟩ := hs.2 h
      obtain ⟨hi1, hi2⟩ := hi.1 h'
      constructor <;> linarith

private lemma E_add (p m : ℕ) : E (p + m) = E p + ∑ k ∈ range m, e (p + 1 + k) := by
  unfold E
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl (fun k _ => ?_)
  congr 1; omega

private lemma e_even {i : ℕ} (hi : Even i) : e i = -u i := by
  have h := e_eq_u i
  rw [hi.add_one.neg_one_pow] at h
  linarith

private lemma neg_u_le_e {j : ℕ} (hj : 1 ≤ j) : -u j ≤ e j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h := e_eq_u (n + 1)
  have hp := u_pos n
  rcases neg_one_pow_eq_or ℝ (n + 1 + 1) with h' | h' <;> rw [h'] at h <;> linarith

private lemma e_ge_of_even {i j : ℕ} (hi : Even i) (hi1 : 1 ≤ i) (hij : i ≤ j) : e i ≤ e j := by
  have h1 := e_even hi
  have h2 := u_anti_le hi1 hij
  have h3 := neg_u_le_e (hi1.trans hij)
  linarith

private lemma e_ge_e2 {j : ℕ} (hj : 1 ≤ j) : e 2 ≤ e j := by
  obtain ⟨h1, h2⟩ := eta_bounds
  rcases Nat.lt_or_ge j 2 with h | h
  · obtain rfl : j = 1 := by omega
    rw [e_one, e_two]; linarith
  · exact e_ge_of_even (by decide) (by norm_num) h

private lemma e_ge_e4 {j : ℕ} (hj : 3 ≤ j) : e 4 ≤ e j := by
  obtain ⟨h1, h2⟩ := eta_bounds
  rcases Nat.lt_or_ge j 4 with h | h
  · obtain rfl : j = 3 := by omega
    rw [e_three, e_four]; linarith
  · exact e_ge_of_even (by decide) (by norm_num) h

private lemma e_ge_e6 {j : ℕ} (hj : 5 ≤ j) : e 6 ≤ e j := by
  obtain ⟨h1, h2⟩ := eta_bounds
  rcases Nat.lt_or_ge j 6 with h | h
  · obtain rfl : j = 5 := by omega
    rw [e_five, e_six]; linarith
  · exact e_ge_of_even (by decide) (by norm_num) h

private lemma E_ge_E2 {j : ℕ} (hj : 2 ≤ j) : E 2 ≤ E j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [E_add]
  have := ((block m 2).1 (by decide)).1
  linarith

private lemma E_le_E3 {j : ℕ} (hj : 2 ≤ j) : E j ≤ E 3 := by
  obtain ⟨h1, h2⟩ := eta_bounds
  rcases Nat.lt_or_ge j 3 with h | h
  · obtain rfl : j = 2 := by omega
    rw [E_two, E_three]; linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [E_add]
    have := ((block m 3).2 (by decide)).2
    linarith

private lemma E_ge_E4 {j : ℕ} (hj : 3 ≤ j) : E 4 ≤ E j := by
  obtain ⟨h1, h2⟩ := eta_bounds
  rcases Nat.lt_or_ge j 4 with h | h
  · obtain rfl : j = 3 := by omega
    rw [E_three, E_four]; linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [E_add]
    have := ((block m 4).1 (by decide)).1
    linarith

private lemma E_le_E5 {j : ℕ} (hj : 4 ≤ j) : E j ≤ E 5 := by
  obtain ⟨h1, h2⟩ := eta_bounds
  rcases Nat.lt_or_ge j 5 with h | h
  · obtain rfl : j = 4 := by omega
    rw [E_four, E_five]; linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [E_add]
    have := ((block m 5).2 (by decide)).2
    linarith

/-! ### The numerical statements used by the combinatorial part -/

/-- Lemma 4.2 (incoming contributions) in numerical form: `A` is the number of vertices
behind the thread (`A = 1` for a leaf, `A ≥ 3` for a branch vertex), `m` the number of inner
vertices of the thread and `d ≥ 3` the degree of its head. -/
theorem thread_bound (A m d : ℕ) (hd : 3 ≤ d) (hA : A = 1 ∨ 3 ≤ A) :
    e 1 + ((d : ℝ) - 1) * e 2
      ≤ (∑ k ∈ range m, e (A + k)) + ((d : ℝ) - 1) * e (A + m) := by
  obtain ⟨hη1, hη2⟩ := eta_bounds
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hη0 : (0 : ℝ) ≤ η := by linarith
  rcases hA with rfl | hA
  · have hS : ∑ k ∈ range m, e (1 + k) = E m := by
      unfold E; exact sum_congr rfl (fun k _ => by rw [add_comm])
    rw [hS]
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · show e 1 + ((d : ℝ) - 1) * e 2 ≤ E 0 + ((d : ℝ) - 1) * e 1
        rw [E_zero, e_one, e_two]
        nlinarith [mul_nonneg (sub_nonneg.2 hd') (by linarith : (0 : ℝ) ≤ 1 - 3 * η)]
      · show e 1 + ((d : ℝ) - 1) * e 2 ≤ E 1 + ((d : ℝ) - 1) * e 2
        rw [E_one, e_one]
    · have h1 := E_ge_E2 hm
      have h2 := e_ge_e4 (j := 1 + m) (by omega)
      have h3 : ((d : ℝ) - 1) * e 4 ≤ ((d : ℝ) - 1) * e (1 + m) :=
        mul_le_mul_of_nonneg_left h2 hd1
      rw [E_two] at h1
      rw [e_four] at h3
      rw [e_one, e_two]
      nlinarith [mul_nonneg (sub_nonneg.2 hd') hη0]
  · obtain ⟨n, rfl⟩ : ∃ n, A = n + 1 := ⟨A - 1, by omega⟩
    have hb := block m n
    have he4 := e_ge_e4 (j := n + 1 + m) (by omega)
    have h4 : ((d : ℝ) - 1) * e 4 ≤ ((d : ℝ) - 1) * e (n + 1 + m) :=
      mul_le_mul_of_nonneg_left he4 hd1
    have key : 0 ≤ ∑ k ∈ range m, e (n + 1 + k) →
        e 1 + ((d : ℝ) - 1) * e 2
          ≤ (∑ k ∈ range m, e (n + 1 + k)) + ((d : ℝ) - 1) * e (n + 1 + m) := by
      intro hS
      rw [e_four] at h4
      rw [e_one, e_two]
      nlinarith [mul_nonneg (sub_nonneg.2 hd') hη0]
    rcases Nat.even_or_odd n with hn | hn
    · exact key (hb.1 hn).1
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact key (by simp)
      · obtain ⟨hS1, hS2⟩ := hb.2 hn
        have hn3 : 3 ≤ n := by
          obtain ⟨k, hk⟩ := hn; omega
        have he4' := e_ge_e4 (j := n + 1) (by omega)
        have he6 := e_ge_e6 (j := n + 1 + m) (by omega)
        have h6 : ((d : ℝ) - 1) * e 6 ≤ ((d : ℝ) - 1) * e (n + 1 + m) :=
          mul_le_mul_of_nonneg_left he6 hd1
        rw [e_six] at h6
        rw [e_four] at he4'
        rw [e_one, e_two]
        nlinarith [mul_nonneg (sub_nonneg.2 hd') (by linarith : (0 : ℝ) ≤ 2 * η - 1 / 9)]

/-- A block of consecutive errors starting at an index `≥ 5` is at least `e 6`. -/
theorem tail_ge_e6 (p q : ℕ) (hp : 4 ≤ p) (hpq : p ≤ q) : e 6 ≤ E q - E p := by
  obtain ⟨hη1, hη2⟩ := eta_bounds
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [E_add]
  have hb := block m p
  rcases Nat.even_or_odd p with h | h
  · have := (hb.1 h).1
    have h6 := e_six
    linarith
  · have := (hb.2 h).1
    have h6 := e_ge_e6 (j := p + 1) (by omega)
    linarith

/-- The local surplus of a branch vertex of degree `d` in a tree with at least two branch
vertices is bounded below by a positive constant (Proposition 4.4). -/
theorem psi_bound (d : ℕ) (hd : 3 ≤ d) :
    (1 / 5 : ℝ) ≤ kap * ((d : ℝ) - 1) * ((d : ℝ) - 2)
        - c0 * (((d : ℝ) + 1) * ((d : ℝ) - 2) + (d : ℝ) * ((d : ℝ) - 1))
        + (d : ℝ) * (e 1 + ((d : ℝ) - 1) * e 2) + (d : ℝ) * e 6 := by
  obtain ⟨hη1, hη2⟩ := eta_bounds
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [e_one, e_two, e_six]
  unfold kap c0
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (d : ℝ) = 3 + x := ⟨d - 3, by ring⟩
  have hx0 : 0 ≤ x := by linarith
  rw [hx]
  nlinarith [mul_nonneg hx0 hx0, mul_nonneg hx0 (sub_nonneg.2 hη1.le),
    mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.2 hη1.le)]

theorem E_le (j : ℕ) (hj : 4 ≤ j) : E j ≤ 17 / 100 := by
  obtain ⟨hη1, hη2⟩ := eta_bounds
  have := E_le_E5 hj
  rw [E_five] at this
  linarith

/-! ### Spiders -/

private lemma list_sum_ge (ls : List ℕ) (f : ℕ → ℝ) (c : ℝ) (h : ∀ ℓ ∈ ls, c ≤ f ℓ) :
    (ls.length : ℝ) * c ≤ (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun ℓ hℓ => h ℓ (List.mem_cons_of_mem _ hℓ))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    linarith

private lemma sum_ge_of_mem (ls : List ℕ) (hpos : ∀ ℓ ∈ ls, 1 ≤ ℓ) (ℓ : ℕ) (hℓ : ℓ ∈ ls) :
    ℓ + (ls.length - 1) ≤ ls.sum := by
  induction ls with
  | nil => simp at hℓ
  | cons x xs ih =>
    have hxs : xs.length ≤ xs.sum :=
      List.length_le_sum_of_one_le xs (fun i hi => hpos i (List.mem_cons_of_mem _ hi))
    have hx : 1 ≤ x := hpos x (List.mem_cons_self ..)
    simp only [List.length_cons, List.sum_cons, Nat.add_sub_cancel]
    rcases List.mem_cons.1 hℓ with rfl | h
    · omega
    · have := ih (fun i hi => hpos i (List.mem_cons_of_mem _ hi)) h
      omega

private lemma Phi_pos (x : ℝ) (hx : 4 ≤ x) :
    0 < (1 - 3 * η) / 2 * (x - 1) * (x - 2) - 2 / 105 * ((x + 1) * (x - 2) + x)
      + x * (2 * η + (x - 1) * (-1 / 2 + 5 / 2 * η) - (-5 / 6 + 15 / 2 * η))
      + (x - 2) * (-4 / 3 + 11 * η) := by
  obtain ⟨hη1, hη2⟩ := eta_bounds
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, x = 4 + y := ⟨x - 4, by ring⟩
  have hy : 0 ≤ y := by linarith
  nlinarith [mul_nonneg hy hy, mul_nonneg hy (sub_nonneg.2 hη1.le),
    mul_nonneg (mul_nonneg hy hy) (sub_nonneg.2 hη1.le)]

private lemma spider_ge4 (ls : List ℕ) (hd : 4 ≤ ls.length) (hpos : ∀ ℓ ∈ ls, 1 ≤ ℓ) :
    0 < spiderExpr ls := by
  have hd' : (4 : ℝ) ≤ (ls.length : ℝ) := by exact_mod_cast hd
  have hsd : ls.length ≤ ls.sum := List.length_le_sum_of_one_le ls hpos
  have hterm : ∀ ℓ ∈ ls, e 1 + ((ls.length : ℝ) - 1) * e 2 + E (ls.sum - 1) - E 3
      ≤ E (ℓ - 1) + ((ls.length : ℝ) - 1) * e ℓ + E (ls.sum - 1) - E (ls.sum - ℓ) := by
    intro ℓ hℓ
    have h1 := hpos ℓ hℓ
    have h2 := sum_ge_of_mem ls hpos ℓ hℓ
    have h3 := thread_bound 1 (ℓ - 1) ls.length (by omega) (Or.inl rfl)
    have h4 : ∑ k ∈ range (ℓ - 1), e (1 + k) = E (ℓ - 1) := by
      unfold E; exact sum_congr rfl (fun k _ => by rw [add_comm])
    have h5 : 1 + (ℓ - 1) = ℓ := by omega
    rw [h4, h5] at h3
    have h6 := E_le_E3 (j := ls.sum - ℓ) (by omega)
    linarith
  have hsum := list_sum_ge ls _ _ hterm
  have hN : (((ls.filter (2 ≤ ·)).length : ℕ) : ℝ) ≤ (ls.length : ℝ) := by
    exact_mod_cast List.length_filter_le _ _
  have hE4 := E_ge_E4 (j := ls.sum - 1) (by omega)
  have h7 : ((ls.length : ℝ) - 2) * E 4 ≤ ((ls.length : ℝ) - 2) * E (ls.sum - 1) :=
    mul_le_mul_of_nonneg_left hE4 (by linarith)
  have hΦ := Phi_pos (ls.length : ℝ) hd'
  unfold spiderExpr
  rw [e_one, e_two, E_three] at hsum
  rw [E_four] at h7
  unfold kap c0
  linarith

/-- `γ(ℓ) = E_{ℓ-1} + 2 e_ℓ`, the contribution of a leg of length `ℓ` at a centre of degree 3. -/
private noncomputable def gam (ℓ : ℕ) : ℝ := E (ℓ - 1) + 2 * e ℓ

private lemma gam_two : gam 2 = -1 + 7 * η := by
  unfold gam; rw [show (2 - 1 : ℕ) = 1 from rfl, E_one, e_two]; ring

private lemma gam_ge_two {ℓ : ℕ} (h : 1 ≤ ℓ) : -1 + 7 * η ≤ gam ℓ := by
  have h3 := thread_bound 1 (ℓ - 1) 3 (le_refl 3) (Or.inl rfl)
  have h4 : ∑ k ∈ range (ℓ - 1), e (1 + k) = E (ℓ - 1) := by
    unfold E; exact sum_congr rfl (fun k _ => by rw [add_comm])
  have h5 : 1 + (ℓ - 1) = ℓ := by omega
  rw [h4, h5, e_one, e_two] at h3
  unfold gam
  push_cast at h3
  linarith

private lemma gam_ge {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≠ 2) : -11 / 6 + 29 / 2 * η ≤ gam ℓ := by
  obtain ⟨hη1, hη2⟩ := eta_bounds
  unfold gam
  obtain rfl | rfl | rfl | h5 : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 4 ∨ 5 ≤ ℓ := by omega
  · rw [show (1 - 1 : ℕ) = 0 from rfl, E_zero, e_one]; linarith
  · rw [show (3 - 1 : ℕ) = 2 from rfl, E_two, e_three]; linarith
  · rw [show (4 - 1 : ℕ) = 3 from rfl, E_three, e_four]; linarith
  · have hE := E_ge_E4 (j := ℓ - 1) (by omega)
    have he := e_ge_e6 h5
    rw [E_four] at hE; rw [e_six] at he
    linarith

private lemma legs_two_two {z s : ℕ} (hz : 1 ≤ z) (hz2 : z ≠ 2) (hs : s = z + 4) :
    2 / 15 < 2 * kap + gam 2 + gam 2 + gam z - E (s - 2) - E (s - 2) - E (s - z) + E (s - 1) := by
  obtain ⟨hη1, hη2⟩ := eta_bounds
  subst hs
  have h1 : z + 4 - 2 = z + 2 := by omega
  have h2 : z + 4 - z = 4 := by omega
  have h3 : z + 4 - 1 = z + 3 := by omega
  rw [h1, h2, h3, gam_two, E_four]
  unfold kap
  rcases Nat.lt_or_ge z 2 with h | h
  · obtain rfl : z = 1 := by omega
    have hg : gam 1 = 4 * η := by
      unfold gam; rw [show (1 - 1 : ℕ) = 0 from rfl, E_zero, e_one]; ring
    rw [hg, show (1 + 2 : ℕ) = 3 from rfl, show (1 + 3 : ℕ) = 4 from rfl, E_three, E_four]
    linarith
  · have hg := gam_ge hz hz2
    have hE5 := E_le_E5 (j := z + 2) (by omega)
    have hE4 := E_ge_E4 (j := z + 3) (by omega)
    rw [E_five] at hE5; rw [E_four] at hE4
    linarith

private lemma legs_le_one {x y z s : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hs : s = x + y + z) (hx2 : x ≠ 2) (hy2 : y ≠ 2) :
    2 / 15 < 2 * kap + gam x + gam y + gam z - E (s - x) - E (s - y) - E (s - z) + E (s - 1) := by
  obtain ⟨hη1, hη2⟩ := eta_bounds
  have g1 := gam_ge hx hx2
  have g2 := gam_ge hy hy2
  have g3 := gam_ge_two hz
  have h1 := E_le_E3 (j := s - x) (by omega)
  have h2 := E_le_E3 (j := s - y) (by omega)
  have h3 := E_le_E3 (j := s - z) (by omega)
  have h4 := E_ge_E2 (j := s - 1) (by omega)
  rw [E_three] at h1 h2 h3
  rw [E_two] at h4
  unfold kap
  linarith

private lemma three_legs {x y z s : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hs : s = x + y + z) (hne : ¬(x = 2 ∧ y = 2 ∧ z = 2)) :
    2 / 15 < 2 * kap + gam x + gam y + gam z - E (s - x) - E (s - y) - E (s - z) + E (s - 1) := by
  by_cases hx2 : x = 2
  · by_cases hy2 : y = 2
    · have hz2 : z ≠ 2 := fun h => hne ⟨hx2, hy2, h⟩
      subst hx2 hy2
      have := legs_two_two hz hz2 (s := s) (by omega)
      linarith
    · by_cases hz2 : z = 2
      · subst hx2 hz2
        have := legs_two_two hy hy2 (s := s) (by omega)
        linarith
      · have := legs_le_one hy hz hx (s := s) (by omega) hy2 hz2
        linarith
  · by_cases hy2 : y = 2
    · by_cases hz2 : z = 2
      · subst hy2 hz2
        have := legs_two_two hx hx2 (s := s) (by omega)
        linarith
      · have := legs_le_one hx hz hy (s := s) (by omega) hx2 hz2
        linarith
    · exact legs_le_one hx hy hz hs hx2 hy2

private lemma spider_222 : spiderExpr [2, 2, 2] = 0 := by
  unfold spiderExpr
  norm_num [E_one, e_two, E_four, E_five, kap, c0]
  ring

private lemma spider_pos_aux (ls : List ℕ) (hd : 3 ≤ ls.length) (hpos : ∀ ℓ ∈ ls, 1 ≤ ℓ)
    (hne : ls ≠ [2, 2, 2]) : 0 < spiderExpr ls := by
  rcases Nat.lt_or_ge ls.length 4 with h | h
  · have h3 : ls.length = 3 := by omega
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 h3
    have hx : 1 ≤ x := hpos x (by simp)
    have hy : 1 ≤ y := hpos y (by simp)
    have hz : 1 ≤ z := hpos z (by simp)
    have hne' : ¬(x = 2 ∧ y = 2 ∧ z = 2) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    have key := three_legs hx hy hz (s := x + (y + z)) (by ring) hne'
    have hN : (((List.filter (fun t => decide (2 ≤ t)) [x, y, z]).length : ℕ) : ℝ) ≤ 3 := by
      have := List.length_filter_le (fun t => decide (2 ≤ t)) [x, y, z]
      exact_mod_cast this
    unfold spiderExpr
    unfold gam at key
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, add_zero]
    unfold c0
    push_cast
    linarith
  · exact spider_ge4 ls h hpos

/-- Proposition 4.5 (spiders). -/
theorem spider_nonneg (ls : List ℕ) (hd : 3 ≤ ls.length) (hpos : ∀ ℓ ∈ ls, 1 ≤ ℓ) :
    0 ≤ spiderExpr ls := by
  by_cases h : ls = [2, 2, 2]
  · rw [h, spider_222]
  · exact (spider_pos_aux ls hd hpos h).le

/-- Proposition 4.5, equality case: only the spider `S(2,2,2)` gives equality. -/
theorem spider_pos (ls : List ℕ) (hd : 3 ≤ ls.length) (hpos : ∀ ℓ ∈ ls, 1 ≤ ℓ)
    (hne : ls ≠ [2, 2, 2]) : 0 < spiderExpr ls :=
  spider_pos_aux ls hd hpos hne

end Leaf

#print axioms Leaf.a_rec
#print axioms Leaf.u_anti
#print axioms Leaf.e_sign
#print axioms Leaf.thread_bound
#print axioms Leaf.psi_bound
#print axioms Leaf.spider_nonneg
#print axioms Leaf.spider_pos
