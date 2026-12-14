/-
The expected size `X` of the random greedy independent set on a tree, the quantities `D`,
`H`, `B` of Section 3 of the paper, and the reduction of the stability theorem to the
one-step inequality `H ≥ (2/105) B` (Lemma 3.1 and the proof of Theorem 1.1).
-/
import Leaf.Tree
import Leaf.NumFacts

namespace Leaf

namespace T

/-- For every vertex `v` of `t`, the list of the connected components of `t - N[v]`
(each one a tree): they are the subtrees hanging below the neighbours of `v`. -/
def comps (t : T) : List (List T) := (views [] t).map fun bs => bs.flatMap children

theorem size_lt_of_mem_comps {t : T} {cs : List T} {γ : T} (h : cs ∈ comps t) (hγ : γ ∈ cs) :
    γ.size < t.size := by
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp h
  obtain ⟨β, hβ, hγβ⟩ := List.mem_flatMap.mp hγ
  have h1 := view_size t hbs
  have h2 := le_sum_map_of_mem size hβ
  have h3 : γ.size < β.size := by
    cases β with
    | node ds => exact size_lt_of_mem hγβ
  omega

/-- The expected size of the random greedy maximal independent set of the tree `t`, defined
by the first-vertex recurrence (Lemma 2.1 of the paper):
`X(T) = 1 + (1/n) ∑_v ∑_{C a component of T - N[v]} X(C)`. -/
def X (t : T) : ℚ :=
  1 + ((comps t).attach.map fun cs => (cs.1.attach.map fun γ => X γ.1).sum).sum / t.size
termination_by t.size
decreasing_by exact size_lt_of_mem_comps cs.2 γ.2

theorem attach_map_val' {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun p => f p.1) = l.map f := by
  conv_rhs => rw [← List.attach_map_subtype_val l]
  rw [List.map_map]
  rfl

/-- `csum t f = ∑_v ∑_{C a component of t - N[v]} f C`. -/
def csum {M : Type*} [AddCommMonoid M] (t : T) (f : T → M) : M :=
  ((comps t).map fun cs => (cs.map f).sum).sum

/-- The defining recurrence of `X` (Lemma 2.1 of the paper). -/
theorem X_eq (t : T) : X t = 1 + csum t X / t.size := by
  rw [X, csum]
  congr 3
  rw [attach_map_val' (comps t) fun cs => (cs.attach.map fun γ => X γ.1).sum]
  apply List.map_congr_left
  intro cs _
  rw [attach_map_val' cs X]

theorem csum_add {M : Type*} [AddCommMonoid M] (t : T) (f g : T → M) :
    csum t (fun γ => f γ + g γ) = csum t f + csum t g := by
  unfold csum
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro cs _
  rw [List.sum_map_add]

theorem csum_congr {M : Type*} [AddCommMonoid M] {t : T} {f g : T → M}
    (h : ∀ cs ∈ comps t, ∀ γ ∈ cs, f γ = g γ) : csum t f = csum t g := by
  unfold csum
  congr 1
  apply List.map_congr_left
  intro cs hcs
  congr 1
  exact List.map_congr_left (h cs hcs)

theorem csum_le {t : T} {f g : T → ℝ} (h : ∀ cs ∈ comps t, ∀ γ ∈ cs, f γ ≤ g γ) :
    csum t f ≤ csum t g := by
  unfold csum
  apply List.sum_le_sum
  intro cs hcs
  apply List.sum_le_sum
  intro γ hγ
  exact h cs hcs γ hγ

theorem csum_mul_left (t : T) (c : ℝ) (f : T → ℝ) :
    csum t (fun γ => c * f γ) = c * csum t f := by
  unfold csum
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro cs _
  rw [List.sum_map_mul_left]

theorem csum_cast (t : T) (f : T → ℚ) :
    ((csum t f : ℚ) : ℝ) = csum t fun γ => (f γ : ℝ) := by
  unfold csum
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro cs _
  simp [Rat.cast_list_sum, List.map_map, Function.comp_def]

/-- Edge-split formula (Lemma 3.2, first part): a sum over the components of all the forests
`t - N[v]` is a sum over the branches of all views, the branches at a vertex of degree `d`
being counted `d - 1` times. -/
theorem csum_eq {M : Type*} [AddCommMonoid M] (t : T) (f : T → M) :
    csum t f + ((views [] t).map fun bs => (bs.map f).sum).sum
      = ((views [] t).map fun bs => bs.length • (bs.map f).sum).sum := by
  have h1 : csum t f
      = ((views [] t).map (esum fun x _ => (x.children.map f).sum)).sum := by
    unfold csum comps esum
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro bs _
    simp only [Function.comp_def]
    rw [sum_map_flatMap, sum_mid_splits bs fun x => (x.children.map f).sum]
  rw [h1, swap_sum, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro bs _
  simp only [esum, children_node]
  exact sum_rest_splits bs f

/-! ### The quantities of Section 3 -/

/-- The branching excess `b(T) = ∑_v (deg v - 2)⁺`; it equals `L(T) - 2` when `T` has at
least two vertices (see `b_eq_leaves`). -/
def b (t : T) : ℕ := ((views [] t).map fun bs => bs.length - 2).sum

/-- The gain `D(T) = X(T) - X(P_n)`. -/
noncomputable def D (t : T) : ℝ := (X t : ℝ) - (a t.size : ℝ)

/-- `H(T) = n (1 - a_n) + ∑_v ∑_{C} a_{|C|}`. -/
noncomputable def H (t : T) : ℝ :=
  (t.size : ℝ) * (1 - (a t.size : ℝ)) + csum t fun γ => (a γ.size : ℝ)

/-- `B(T) = n b(T) - ∑_v b(T - N[v])`. -/
noncomputable def Bq (t : T) : ℝ :=
  (t.size : ℝ) * (b t : ℝ) - csum t fun γ => (b γ : ℝ)

/-- Lemma 3.1: `n D(T) = H(T) + ∑_v ∑_C D(C)`. -/
theorem size_mul_D (t : T) : (t.size : ℝ) * D t = H t + csum t D := by
  have hpos : (0 : ℝ) < t.size := by exact_mod_cast size_pos t
  have hX : (X t : ℝ) = 1 + (csum t fun γ => (X γ : ℝ)) / t.size := by
    rw [X_eq t, ← csum_cast]
    push_cast
    ring
  have hsplit : (csum t fun γ => (X γ : ℝ)) = (csum t fun γ => (a γ.size : ℝ)) + csum t D := by
    rw [← csum_add]
    apply csum_congr
    intro cs _ γ _
    simp [D]
  change (t.size : ℝ) * ((X t : ℝ) - (a t.size : ℝ))
    = ((t.size : ℝ) * (1 - (a t.size : ℝ)) + csum t fun γ => (a γ.size : ℝ)) + csum t D
  rw [hX, hsplit]
  field_simp
  ring

/-- **Reduction to one step.** If `H(T) ≥ (2/105) B(T)` for every tree, then
`D(T) ≥ (2/105) b(T)` for every tree. -/
theorem stability_of_onestep (h1 : ∀ t : T, c0 * Bq t ≤ H t) (t : T) :
    c0 * (b t : ℝ) ≤ D t := by
  induction' hn : t.size using Nat.strong_induction_on with n ih generalizing t
  subst hn
  have hD := size_mul_D t
  have hIH : (csum t fun γ => c0 * (b γ : ℝ)) ≤ csum t D :=
    csum_le fun cs hcs γ hγ => ih γ.size (size_lt_of_mem_comps hcs hγ) γ rfl
  rw [csum_mul_left] at hIH
  have h1t := h1 t
  unfold Bq at h1t
  have hpos : (0 : ℝ) < t.size := by exact_mod_cast size_pos t
  have h2 : (t.size : ℝ) * (c0 * (b t : ℝ)) ≤ (t.size : ℝ) * D t := by
    rw [hD]
    linarith
  exact le_of_mul_le_mul_left h2 hpos

end T

end Leaf

#print axioms Leaf.T.csum_eq
#print axioms Leaf.T.size_mul_D
