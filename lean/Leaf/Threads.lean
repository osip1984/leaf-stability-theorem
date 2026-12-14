/-
Sections 4.2 and 4.3 of the paper: threads and the local surplus (Lemma 4.3).

For a branch `β` hanging at a vertex `u`, the thread entering `β` is the maximal chain of
vertices with exactly one child starting at the root of `β`.
* `down β` collects the contributions of the inner vertices of that thread, each looking
  away from `u`;
* if the thread ends in a leaf (`lc β`), `cup n β` collects their contributions looking
  towards `u` (`n` is the number of vertices of the whole tree).
The main result is `onestep_formula`: `H - (2/105) B` is the sum of the local surpluses of
the branch vertices, minus `2 E_{n-2}`.
-/
import Leaf.Linear

namespace Leaf

namespace T

/-! ### Threads -/

/-- Contributions of the inner vertices of the thread entering `β`, looking down. -/
noncomputable def down : T → ℝ
  | node [] => 0
  | node [γ] => e γ.size + down γ
  | node (_ :: _ :: _) => 0

/-- `lc β`: the branch `β` is a path hanging by one of its ends ("leaf chain"). -/
def lc : T → Bool
  | node [] => true
  | node [γ] => lc γ
  | node (_ :: _ :: _) => false

/-- Contributions of the inner vertices of the thread entering `β`, looking up, in a tree
with `n` vertices. -/
noncomputable def cup (n : ℕ) : T → ℝ
  | node [] => 0
  | node [γ] => e (n - 1 - γ.size) + cup n γ
  | node (_ :: _ :: _) => 0

/-- The reversed thread `Γ(u → p)` of the paper: it is charged to `u` when the thread ends in
a leaf `p`. -/
noncomputable def U (n : ℕ) (β : T) : ℝ := if lc β then cup n β else 0

@[simp] theorem down_nil : down (node []) = 0 := by rw [down]

@[simp] theorem down_single (γ : T) : down (node [γ]) = e γ.size + down γ := by rw [down]

theorem down_two_le {l : List T} (h : 2 ≤ l.length) : down (node l) = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at h
  · simp at h
  · rw [down]

@[simp] theorem lc_nil : lc (node []) = true := by rw [lc]

@[simp] theorem lc_single (γ : T) : lc (node [γ]) = lc γ := by rw [lc]

theorem lc_two_le {l : List T} (h : 2 ≤ l.length) : lc (node l) = false := by
  rcases l with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at h
  · simp at h
  · rw [lc]

@[simp] theorem cup_nil (n : ℕ) : cup n (node []) = 0 := by rw [cup]

@[simp] theorem cup_single (n : ℕ) (γ : T) :
    cup n (node [γ]) = e (n - 1 - γ.size) + cup n γ := by rw [cup]

@[simp] theorem U_nil (n : ℕ) : U n (node []) = 0 := by simp [U]

theorem U_single (n : ℕ) (γ : T) :
    U n (node [γ]) = (if lc γ then e (n - 1 - γ.size) else 0) + U n γ := by
  simp only [U, lc_single, cup_single]
  split_ifs <;> ring

theorem U_two_le (n : ℕ) {l : List T} (h : 2 ≤ l.length) : U n (node l) = 0 := by
  simp [U, lc_two_le h]

/-! ### The per-vertex identities -/

theorem lsum_neg {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- `∑_{β ∈ bs} down β`. -/
noncomputable def Sd (bs : List T) : ℝ := (bs.map down).sum

/-- `∑_{β ∈ bs} U n β`. -/
noncomputable def SU (n : ℕ) (bs : List T) : ℝ := (bs.map (U n)).sum

/-- The function whose edge reversal moves the contributions of the degree-two vertices to
the ends of their threads. -/
noncomputable def Gc (n : ℕ) (x y : T) : ℝ := -down x + (if lc y then down x else 0) - U n x

theorem rest_two_le {bs : List T} (h : 3 ≤ bs.length) {p : List T × T × List T}
    (hp : p ∈ splits bs) : 2 ≤ (p.1 ++ p.2.2).length := by
  have := length_rest hp
  omega

theorem view_threads (n : ℕ) (bs : List T) (hsz : 1 + (bs.map size).sum = n) :
    ((bs.length : ℝ) - 1) * Se bs
      = (if 3 ≤ bs.length then ((bs.length : ℝ) - 1) * Se bs + Sd bs + SU n bs else 0)
        + (if bs.length = 1 then SU n bs else 0)
        + (esum (Gc n) bs - esum (fun x y => Gc n y x) bs) := by
  by_cases h3 : 3 ≤ bs.length
  · have e1 : esum (Gc n) bs = -Sd bs - SU n bs := by
      unfold esum
      have h := sum_mid_splits bs fun β => -down β - U n β
      have h4 : (bs.map fun β => -down β - U n β).sum = -Sd bs - SU n bs := by
        rw [lsum_sub, lsum_neg]
        rfl
      have h' : ((splits bs).map fun p => Gc n p.2.1 (node (p.1 ++ p.2.2)))
          = (splits bs).map fun p => -down p.2.1 - U n p.2.1 := by
        apply List.map_congr_left
        intro p hp
        simp [Gc, lc_two_le (rest_two_le h3 hp)]
      rw [h', h, h4]
    have e2 : esum (fun x y => Gc n y x) bs = 0 := by
      unfold esum
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      simp [Gc, down_two_le (rest_two_le h3 hp), U_two_le n (rest_two_le h3 hp)]
    have h1 : bs.length ≠ 1 := by omega
    rw [ite_eq_left h3, ite_eq_right h1, e1, e2]
    ring
  · rcases bs with _ | ⟨β₁, _ | ⟨β₂, _ | ⟨β₃, r⟩⟩⟩
    · simp [Se, esum]
    · simp [Se, SU, esum, splits_cons, Gc]
    · have h1 : n - 1 - β₂.size = β₁.size := by
        simp at hsz
        omega
      have h2 : n - 1 - β₁.size = β₂.size := by
        simp at hsz
        omega
      simp only [Se, SU, esum, splits_cons, splits_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Gc, List.nil_append, List.append_nil,
        down_single, lc_single, U_single, h1, h2, List.length_cons, List.length_nil]
      norm_num
      cases lc β₁ <;> cases lc β₂ <;> simp <;> ring
    · simp at h3

/-- The function whose edge reversal moves the charge of an edge between a degree-two vertex
and a branch vertex to the branch vertex. -/
noncomputable def Gb (x y : T) : ℝ :=
  if 2 ≤ x.children.length ∧ y.children.length = 1 then 1 else 0

/-- Number of branches at a vertex whose root has exactly one child (a neighbour of degree
two). -/
noncomputable def c1 (bs : List T) : ℝ :=
  (bs.map fun β => if β.children.length = 1 then (1 : ℝ) else 0).sum

/-- The quantity `β(u)` of the paper, for a branch vertex with branches `bs`. -/
noncomputable def betaf (bs : List T) : ℝ :=
  ((bs.length : ℝ) + 1) * ((bs.length : ℝ) - 2) + c1 bs + ((bs.length : ℝ) - 1) * c2 bs

theorem view_beta (bs : List T) (hne : bs ≠ []) :
    ((bs.length : ℝ) + 1) * (bw bs.length : ℝ) + ((bs.length : ℝ) - 1) * c2 bs
      = (if 3 ≤ bs.length then betaf bs else 0)
        + (esum Gb bs - esum (fun x y => Gb y x) bs) := by
  by_cases h3 : 3 ≤ bs.length
  · have e1 : esum Gb bs = 0 := by
      unfold esum
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have h2 := rest_two_le h3 hp
      rw [List.length_append] at h2
      have h' : ¬ (p.1.length + p.2.2.length = 1) := by omega
      simp [Gb, h']
    have e2 : esum (fun x y => Gb y x) bs = c1 bs := by
      unfold esum
      have h := sum_mid_splits bs fun β => if β.children.length = 1 then (1 : ℝ) else 0
      rw [c1, ← h]
      congr 1
      apply List.map_congr_left
      intro p hp
      have h2 := rest_two_le h3 hp
      rw [List.length_append] at h2
      simp [Gb, h2]
    have hbw : (bw bs.length : ℝ) = (bs.length : ℝ) - 2 := by
      unfold bw
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [ite_eq_left h3, e1, e2, betaf, hbw]
    ring
  · rcases bs with _ | ⟨β₁, _ | ⟨β₂, _ | ⟨β₃, r⟩⟩⟩
    · exact absurd rfl hne
    · simp [bw, esum, splits_cons, Gb]
    · simp only [bw, esum, splits_cons, splits_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Gb, c2, List.nil_append, List.append_nil,
        children_node, List.length_cons, List.length_nil]
      norm_num
    · simp at h3

/-! ### Lemma 4.3 -/

/-- The local surplus `Ψ(u)` of a branch vertex with branches `bs`, and `0` at the other
vertices. -/
noncomputable def Psi3 (n : ℕ) (bs : List T) : ℝ :=
  if 3 ≤ bs.length then
    kap * ((bs.length : ℝ) - 1) * ((bs.length : ℝ) - 2) - c0 * betaf bs
      + ((bs.length : ℝ) - 1) * Se bs + Sd bs + SU n bs
  else 0

/-- The reversed thread at a leaf (it vanishes unless the tree is a path). -/
noncomputable def SU1 (n : ℕ) (bs : List T) : ℝ := if bs.length = 1 then SU n bs else 0

theorem view_ne_nil (t : T) (hn : 2 ≤ t.size) {bs : List T} (h : bs ∈ views [] t) :
    bs ≠ [] := by
  rintro rfl
  have := view_size t h
  simp at this
  omega

theorem swap_sum_sub (G : T → T → ℝ) (t : T) :
    ((views [] t).map fun bs => esum G bs - esum (fun x y => G y x) bs).sum = 0 := by
  rw [lsum_sub, swap_sum G t]
  ring

/-- Lemma 4.3: `H(T) - (2/105) B(T) = ∑_{u branch vertex} Ψ(u) + (leaf terms) - 2 E_{n-2}`. -/
theorem onestep_formula (t : T) (hn : 2 ≤ t.size) :
    H t - c0 * Bq t
      = ((views [] t).map (Psi3 t.size)).sum + ((views [] t).map (SU1 t.size)).sum
        - 2 * E (t.size - 2) := by
  have key : ((views [] t).map fun bs =>
        (kap * ((bs.length : ℝ) - 1) * ((bs.length : ℝ) - 2) + ((bs.length : ℝ) - 1) * Se bs)
          - c0 * (((bs.length : ℝ) + 1) * (bw bs.length : ℝ) + ((bs.length : ℝ) - 1) * c2 bs))
      = (views [] t).map fun bs =>
        (Psi3 t.size bs + SU1 t.size bs)
          + ((esum (Gc t.size) bs - esum (fun x y => Gc t.size y x) bs)
            - c0 * (esum Gb bs - esum (fun x y => Gb y x) bs)) := by
    apply List.map_congr_left
    intro bs hbs
    have hne := view_ne_nil t hn hbs
    have h1 := view_threads t.size bs (view_size t hbs)
    have h2 := view_beta bs hne
    rw [h2]
    unfold Psi3 SU1
    by_cases h3 : 3 ≤ bs.length
    · have h1' : bs.length ≠ 1 := by omega
      rw [ite_eq_left h3, ite_eq_right h1'] at h1 ⊢
      rw [ite_eq_left h3]
      linarith
    · have hd : bs.length = 1 ∨ bs.length = 2 := by
        have : bs.length ≠ 0 := by
          intro h0
          exact hne (List.length_eq_zero_iff.mp h0)
        omega
      rw [ite_eq_right h3] at h1 ⊢
      rw [ite_eq_right h3]
      rcases hd with hd | hd
      · rw [ite_eq_left hd] at h1 ⊢
        rw [hd] at h1 ⊢
        norm_num at h1 ⊢
        linarith
      · have hd' : bs.length ≠ 1 := by omega
        rw [ite_eq_right hd'] at h1 ⊢
        rw [hd] at h1 ⊢
        norm_num at h1 ⊢
        linarith
  rw [H_lin t hn, Bq_eq t]
  have e1 := swap_sum_sub (Gc t.size) t
  have e2 := swap_sum_sub Gb t
  have h3 : ((views [] t).map fun bs =>
        kap * ((bs.length : ℝ) - 1) * ((bs.length : ℝ) - 2) + ((bs.length : ℝ) - 1) * Se bs).sum
      - c0 * ((views [] t).map fun bs =>
        ((bs.length : ℝ) + 1) * (bw bs.length : ℝ) + ((bs.length : ℝ) - 1) * c2 bs).sum
      = ((views [] t).map fun bs =>
        (kap * ((bs.length : ℝ) - 1) * ((bs.length : ℝ) - 2) + ((bs.length : ℝ) - 1) * Se bs)
          - c0 * (((bs.length : ℝ) + 1) * (bw bs.length : ℝ)
            + ((bs.length : ℝ) - 1) * c2 bs)).sum := by
    rw [lsum_sub, List.sum_map_mul_left]
  have h4 : ((views [] t).map fun bs =>
        (Psi3 t.size bs + SU1 t.size bs)
          + ((esum (Gc t.size) bs - esum (fun x y => Gc t.size y x) bs)
            - c0 * (esum Gb bs - esum (fun x y => Gb y x) bs))).sum
      = ((views [] t).map (Psi3 t.size)).sum + ((views [] t).map (SU1 t.size)).sum := by
    rw [List.sum_map_add, List.sum_map_add, lsum_sub, List.sum_map_mul_left, e1, e2]
    ring
  rw [← h4, ← key]
  linarith

end T

end Leaf

#print axioms Leaf.T.onestep_formula
