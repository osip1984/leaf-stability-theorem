/-
Trees without branch vertices are the paths. For them `X = a_n`: this identifies the
sequence `a` of `Defs.lean`, given there in closed form, with the expected size of the greedy
independent set of the path, so that `D T = X T - a n` really is `X(T) - X(P_n)`.

Also: the number of leaves, and `b(T) = L(T) - 2`.
-/
import Leaf.OneStep

namespace Leaf

namespace T

/-! ### Paths -/

theorem nbranch_le_stat (γ : T) : nbranch γ ≤ stat w3 γ := by
  have h := (stat_views_aux w3 γ []).2
  cases γ with
  | node ds =>
    simp only [children_node, List.length_nil, add_zero] at h
    unfold nbranch
    rw [h, stat_node]
    have h1 : w3 ds.length ≤ w3 (ds.length + 1) := by
      by_cases h3 : 3 ≤ ds.length
      · rw [w3_of_le h3, w3_of_le (by omega)]
      · have h0 : w3 ds.length = 0 := by
          unfold w3
          rw [ite_eq_right h3]
        omega
    omega

/-- Removing a closed neighbourhood from a path leaves paths. -/
theorem nbranch_comps {t : T} (hK : nbranch t = 0) {cs : List T} (hcs : cs ∈ comps t)
    {γ : T} (hγ : γ ∈ cs) : nbranch γ = 0 := by
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hcs
  obtain ⟨β, hβ, hγβ⟩ := List.mem_flatMap.mp hγ
  have hst := stat_view_w3 t hbs
  have h1 := le_sum_map_of_mem (stat w3) hβ
  have h2 : stat w3 β = 0 := by omega
  cases β with
  | node ds =>
    rw [stat_node] at h2
    rw [children_node] at hγβ
    have h3 := le_sum_map_of_mem (stat w3) hγβ
    have h4 := nbranch_le_stat γ
    omega

theorem b_path (t : T) (hK : nbranch t = 0) : b t = 0 := by
  rw [b_def]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hx
  have h4 := not_branch_of_path t hK hbs
  unfold bw
  omega

theorem Bq_path (t : T) (hK : nbranch t = 0) : Bq t = 0 := by
  rw [Bq_eq]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hx
  have h4 := not_branch_of_path t hK hbs
  have hbw : bw bs.length = 0 := by
    unfold bw
    omega
  have hst := stat_view_w3 t hbs
  have hc2 : c2 bs = 0 := by
    unfold c2
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hy
    have h1 := le_sum_map_of_mem (stat w3) hβ
    rw [ite_eq_right (lc_children β (lc_of_stat (by omega))).1]
  rw [hbw, hc2]
  simp

theorem H_path (t : T) (hK : nbranch t = 0) : H t = 0 := by
  by_cases hn : 2 ≤ t.size
  · have hf := onestep_formula t hn
    rw [Bq_path t hK, Psi3_sum_path t hK, SU1_sum_path t hn hK] at hf
    linarith
  · rw [single_of_size hn]
    exact H_Bq_single.1

theorem D_path (t : T) (hK : nbranch t = 0) : D t = 0 := by
  induction' hn : t.size using Nat.strong_induction_on with n ih generalizing t
  subst hn
  have hD := size_mul_D t
  have hc : csum t D = 0 := by
    unfold csum
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hx
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hy
    exact ih γ.size (size_lt_of_mem_comps hcs hγ) γ (nbranch_comps hK hcs hγ) rfl
  rw [H_path t hK, hc] at hD
  have hpos : (0 : ℝ) < t.size := by exact_mod_cast size_pos t
  have h0 : (t.size : ℝ) * D t = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · linarith
  · exact h

/-- **The path value.** On every tree without a vertex of degree at least three (that is,
on the path with `n` vertices, whichever way it is rooted), the greedy expectation is `a n`. -/
theorem X_path (t : T) (hK : nbranch t = 0) : X t = a t.size := by
  have h := D_path t hK
  unfold D at h
  have h1 : ((X t : ℚ) : ℝ) = ((a t.size : ℚ) : ℝ) := by linarith
  exact_mod_cast h1

/-- The path written as a chain: `chain k` has `k + 1` vertices. -/
def chain : ℕ → T
  | 0 => node []
  | k + 1 => node [chain k]

theorem chain_size (k : ℕ) : (chain k).size = k + 1 := by
  induction k with
  | zero => simp [chain, size_node]
  | succ k ih =>
    rw [chain, size_node]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ih]
    omega

theorem chain_lc (k : ℕ) : lc (chain k) = true := by
  induction k with
  | zero => simp [chain]
  | succ k ih => rw [chain, lc_single, ih]

theorem chain_nbranch (k : ℕ) : nbranch (chain k) = 0 := by
  have h1 := nbranch_le_stat (chain k)
  have h2 := (lc_iff_stat (chain k)).mp (chain_lc k)
  omega

/-- `X(P_n) = a_n`. -/
theorem X_chain (k : ℕ) : X (chain k) = a (k + 1) := by
  rw [X_path _ (chain_nbranch k), chain_size]

/-! ### Leaves -/

/-- The number of leaves (vertices of degree one). -/
def leaves (t : T) : ℕ := ((views [] t).map fun bs => if bs.length = 1 then 1 else 0).sum

/-- `∑_v (deg v - 2)⁺ = L - 2` for a tree with at least two vertices. -/
theorem b_add_two (t : T) (hn : 2 ≤ t.size) : b t + 2 = leaves t := by
  have h1 : ((views [] t).map fun bs => bw bs.length + 2)
      = (views [] t).map fun bs => bs.length + (if bs.length = 1 then 1 else 0) := by
    apply List.map_congr_left
    intro bs hbs
    have hne := view_ne_nil t hn hbs
    have h0 : bs.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
    unfold bw
    by_cases h : bs.length = 1
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega
  have h2 := congrArg List.sum h1
  rw [List.sum_map_add, List.sum_map_add, sum_map_const', length_views, smul_eq_mul] at h2
  have h3 := sum_length_views t
  have h4 : ((views [] t).map fun bs => bs.length).sum = ((views [] t).map List.length).sum :=
    rfl
  unfold leaves
  rw [b_def]
  omega

theorem one_le_b (t : T) (hK : 1 ≤ nbranch t) : 1 ≤ b t := by
  obtain ⟨bs, hbs, h3⟩ := exists_branch_view t hK
  have h1 : bw bs.length ≤ b t := le_sum_map_of_mem (fun bs : List T => bw bs.length) hbs
  unfold bw at h1
  omega

end T

end Leaf

#print axioms Leaf.T.X_chain
