/-
# The equality case, for graphs

`Main.lean` describes the equality case of the theorem for rose trees: equality forces the
tree to have no branch vertex, or to have a vertex with exactly three branches of two
vertices each.  This module restates it for graphs of Mathlib:

* `Rep.nonempty_iso`: two graphs that are the same rose tree are isomorphic, so a rose tree
  determines the graph it describes;
* `spider222`: the spider `S(2,2,2)` as a graph on `Fin 7`, and `rep_spider222`: it is the
  rose tree `s222`;
* `degree_le_two_iff_iso_pathGraph`: a finite tree has all degrees at most two if and only
  if it is isomorphic to the path graph of Mathlib;
* `equality_iff_path_or_spider`: for a finite tree `G`, equality holds in the theorem if and
  only if `G` is isomorphic to the path graph or to `spider222`;
* `leaf_stability_theorem`: Theorem 1.1 of the paper, as a statement about graphs;
* `eq_pathGraph_iff_iso`, `gap_of_not_iso_pathGraph`, `gap_eq_iff_iso_spider`: Corollary 1.2 of
  the paper (the path is the unique minimiser; every other tree exceeds it by at least
  `2/105`, with equality only for the spider).
-/
import Leaf.SanityGraph

namespace Leaf

open T

/-! ## Small rose trees -/

theorem size_eq_one {t : T} (h : t.size = 1) : t = node [] := by
  cases t with
  | node cs =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [size_node, List.map_cons, List.sum_cons] at h
      have := size_pos c
      omega

theorem size_eq_two {t : T} (h : t.size = 2) : t = chain 1 := by
  cases t with
  | node cs =>
    cases cs with
    | nil =>
      rw [size_node] at h
      simp at h
    | cons c cs =>
      cases cs with
      | nil =>
        rw [size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
        have hc : c = node [] := size_eq_one (by omega)
        rw [hc]
        rfl
      | cons d ds =>
        rw [size_node, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at h
        have := size_pos c
        have := size_pos d
        omega

/-- A vertex with exactly three branches of two vertices each: the tree, written from that
vertex, is the spider `S(2,2,2)`. -/
theorem eq_s222_of_sizes {l : List T} (h : l.map size = [2, 2, 2]) : node l = s222 := by
  have hlen : l.length = 3 := by
    have := congrArg List.length h
    simpa using this
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨hx, hy, hz⟩ := h
  rw [size_eq_two hx, size_eq_two hy, size_eq_two hz]
  rfl

/-- A tree whose root has at most one child and where every vertex has at most two branches
is a chain.  (`up` is the branch above the root of a subtree.) -/
theorem eq_chain_of_views (t : T) : ∀ up : List T, up.length = 1 →
    (∀ bs ∈ views up t, bs.length ≤ 2) → ∃ k, t = chain k := by
  induction t using T.ind with
  | h cs ih =>
    intro up hup hv
    have h0 : (cs ++ up).length ≤ 2 := hv _ (by rw [views_node]; exact List.mem_cons_self)
    rw [List.length_append, hup] at h0
    cases cs with
    | nil => exact ⟨0, rfl⟩
    | cons c cs' =>
      cases cs' with
      | nil =>
        obtain ⟨k, hk⟩ := ih c List.mem_cons_self [node ([] ++ ([] ++ up))] rfl (by
          intro bs hbs
          apply hv
          rw [views_node]
          refine List.mem_cons_of_mem _ ?_
          rw [List.mem_flatMap]
          exact ⟨([], c, []), by simp [splits_cons], hbs⟩)
        exact ⟨k + 1, by rw [hk]; rfl⟩
      | cons d ds =>
        simp at h0

theorem eq_chain_of_root_le_one {t : T} (hroot : t.children.length ≤ 1)
    (hv : ∀ bs ∈ views [] t, bs.length ≤ 2) : t = chain (t.size - 1) := by
  have key : ∃ k, t = chain k := by
    cases t with
    | node cs =>
      rw [children_node] at hroot
      cases cs with
      | nil => exact ⟨0, rfl⟩
      | cons c cs' =>
        cases cs' with
        | nil =>
          obtain ⟨k, hk⟩ := eq_chain_of_views c [node ([] ++ ([] ++ []))] rfl (by
            intro bs hbs
            apply hv
            rw [views_node]
            refine List.mem_cons_of_mem _ ?_
            rw [List.mem_flatMap]
            exact ⟨([], c, []), by simp [splits_cons], hbs⟩)
          exact ⟨k + 1, by rw [hk]; rfl⟩
        | cons d ds =>
          simp at hroot
  obtain ⟨k, rfl⟩ := key
  rw [chain_size, Nat.add_sub_cancel]

/-- Without branch vertices, every vertex has at most two branches. -/
theorem length_le_two_of_nbranch {t : T} (h : nbranch t = 0) :
    ∀ bs ∈ views [] t, bs.length ≤ 2 := by
  intro bs hbs
  have h1 : w3 bs.length ≤ nbranch t :=
    le_sum_map_of_mem (fun bs : List T => w3 bs.length) hbs
  by_contra hcon
  rw [w3_of_le (by omega)] at h1
  omega

/-! ## From a view to a vertex -/

section Views

variable {V : Type*} [DecidableEq V]

/-- Every element of `views up t` is the list of branches at some vertex of the graph. -/
theorem exists_branches_of_mem_views {adj : V → V → Prop} {S : Finset V} (t : T) :
    ∀ (up : List T) (r : V) (ps pu : List (Finset V × V × T)),
      Branches adj S r (ps ++ pu) → (ps.map fun p => p.2.2) = t.children →
      (pu.map fun p => p.2.2) = up →
      ∀ bs ∈ views up t, ∃ (v : V) (qs : List (Finset V × V × T)),
        Branches adj S v qs ∧ (qs.map fun p => p.2.2) = bs := by
  induction t using T.ind with
  | h cs ih =>
    intro up r ps pu hB hps hpu bs hbs
    rw [children_node] at hps
    subst hps hpu
    rw [views_node, List.mem_cons] at hbs
    rcases hbs with rfl | hbs
    · exact ⟨r, ps ++ pu, hB, by rw [List.map_append]⟩
    · rw [List.mem_flatMap] at hbs
      obtain ⟨q', hq', hbs⟩ := hbs
      rw [splits_map, List.mem_map] at hq'
      obtain ⟨q, hq, rfl⟩ := hq'
      have hqeq := mem_splits hq
      have hxmem : q.2.1 ∈ ps := mid_mem_of_mem_splits hq
      obtain ⟨psc, hBc, hc⟩ := rep_iff.mp (hB.rep q.2.1 (List.mem_append_left _ hxmem))
      have hB' : Branches adj S r
          (q.1 ++ (q.2.1.1, q.2.1.2.1, q.2.1.2.2) :: (q.2.2 ++ pu)) := by
        have e : q.1 ++ (q.2.1.1, q.2.1.2.1, q.2.1.2.2) :: (q.2.2 ++ pu) = ps ++ pu := by
          rw [← hqeq]
          simp
        rw [e]
        exact hB
      have hrot := Branches.rotate hB' hBc
      refine ih q.2.1.2.2 (List.mem_map.mpr ⟨q.2.1, hxmem, rfl⟩)
        [T.node ((q.1 ++ (q.2.2 ++ pu)).map fun p => p.2.2)] q.2.1.2.1 psc
        [(S \ q.2.1.1, r, T.node ((q.1 ++ (q.2.2 ++ pu)).map fun p => p.2.2))] hrot
        (by rw [hc, children_node]) rfl bs ?_
      rw [List.map_append, List.map_append]
      exact hbs

theorem Rep.exists_branches_of_mem_views {adj : V → V → Prop} {S : Finset V} {r : V}
    {t : T} (h : Rep adj S r t) {bs : List T} (hbs : bs ∈ views [] t) :
    ∃ (v : V) (qs : List (Finset V × V × T)),
      Branches adj S v qs ∧ (qs.map fun p => p.2.2) = bs := by
  obtain ⟨ps, hb, rfl⟩ := rep_iff.mp h
  exact Leaf.exists_branches_of_mem_views (T.node (ps.map fun p => p.2.2)) [] r ps []
    (by simpa using hb) (by rw [children_node]) rfl bs hbs

end Views

/-! ## A rose tree determines its graph -/

section Iso

variable {V W : Type*}

/-- `f` is an isomorphism from the graph `adj` on the vertices satisfying `P` onto the graph
`adj'` on the vertices satisfying `P'`.  Loops are ignored. -/
structure IsIsoOn (adj : V → V → Prop) (adj' : W → W → Prop) (P : V → Prop) (P' : W → Prop)
    (f : V → W) : Prop where
  maps : ∀ x, P x → P' (f x)
  inj : ∀ x y, P x → P y → f x = f y → x = y
  surj : ∀ y, P' y → ∃ x, P x ∧ f x = y
  adj_iff : ∀ x y, P x → P y → x ≠ y → (adj' (f x) (f y) ↔ adj x y)

/-- In a list of separated parts, a vertex of a part is the root of that part exactly when it
is the root of some part. -/
theorem root_iff_of_sep {adj : V → V → Prop} {ps : List (Finset V × V × T)}
    (hsep : ps.Pairwise fun p q => Sep adj p.1 q.1) (hroot : ∀ p ∈ ps, p.2.1 ∈ p.1)
    {p : Finset V × V × T} (hp : p ∈ ps) {x : V} (hx : x ∈ p.1) :
    x = p.2.1 ↔ ∃ q ∈ ps, x = q.2.1 := by
  constructor
  · exact fun h => ⟨p, hp, h⟩
  · rintro ⟨q, hq, hxq⟩
    by_cases hqp : q = p
    · rw [hxq, hqp]
    · have : Std.Symm (fun p q : Finset V × V × T => Sep adj p.1 q.1) :=
        ⟨fun _ _ h => h.symm⟩
      have hs : Sep adj q.1 p.1 := hsep.forall hq hp hqp
      have hxq' : x ∈ q.1 := by
        rw [hxq]
        exact hroot q hq
      exact absurd hx (Finset.disjoint_left.mp hs.1 hxq')

/-- Isomorphisms between corresponding parts are glued into an isomorphism between the
unions of the parts, which sends roots of parts to roots of parts. -/
theorem glue_parts (adj : V → V → Prop) (adj' : W → W → Prop) (w0 : W) :
    ∀ (ps : List (Finset V × V × T)) (ps' : List (Finset W × W × T)),
      (ps.map fun p => p.2.2) = (ps'.map fun p => p.2.2) →
      ps.Pairwise (fun p q => Sep adj p.1 q.1) →
      ps'.Pairwise (fun p q => Sep adj' p.1 q.1) →
      (∀ p ∈ ps, p.2.1 ∈ p.1) → (∀ p ∈ ps', p.2.1 ∈ p.1) →
      (∀ p ∈ ps, ∀ (S' : Finset W) (r' : W), Rep adj' S' r' p.2.2 →
        ∃ f : V → W, IsIsoOn adj adj' (fun x => x ∈ p.1) (fun y => y ∈ S') f ∧ f p.2.1 = r') →
      (∀ p ∈ ps', Rep adj' p.1 p.2.1 p.2.2) →
      ∃ f : V → W,
        IsIsoOn adj adj' (fun x => ∃ p ∈ ps, x ∈ p.1) (fun y => ∃ p ∈ ps', y ∈ p.1) f ∧
        ∀ x, (∃ p ∈ ps, x ∈ p.1) → ((∃ p ∈ ps, x = p.2.1) ↔ ∃ p ∈ ps', f x = p.2.1) := by
  intro ps
  induction ps with
  | nil =>
    intro ps' hmap _ _ _ _ _ _
    have hps' : ps' = [] := by
      cases ps' with
      | nil => rfl
      | cons a l => simp at hmap
    subst hps'
    refine ⟨fun _ => w0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro x ⟨p, hp, -⟩
      simp at hp
    · rintro x y ⟨p, hp, -⟩
      simp at hp
    · rintro y ⟨p, hp, -⟩
      simp at hp
    · rintro x y ⟨p, hp, -⟩
      simp at hp
    · rintro x ⟨p, hp, -⟩
      simp at hp
  | cons p qs ih =>
    intro ps' hmap hsep hsep' hroot hroot' hih hrep'
    cases ps' with
    | nil => simp at hmap
    | cons p' qs' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at hmap
      obtain ⟨hp, hq⟩ := hmap
      rw [List.pairwise_cons] at hsep hsep'
      obtain ⟨hsp, hsq⟩ := hsep
      obtain ⟨hsp', hsq'⟩ := hsep'
      obtain ⟨f0, hf0, hr0⟩ := hih p List.mem_cons_self p'.1 p'.2.1
        (by rw [hp]; exact hrep' p' List.mem_cons_self)
      obtain ⟨g, hg, hgr⟩ := ih qs' hq hsq hsq'
        (fun q hq => hroot q (List.mem_cons_of_mem _ hq))
        (fun q hq => hroot' q (List.mem_cons_of_mem _ hq))
        (fun q hq => hih q (List.mem_cons_of_mem _ hq))
        (fun q hq => hrep' q (List.mem_cons_of_mem _ hq))
      have hrp : p.2.1 ∈ p.1 := hroot p List.mem_cons_self
      have hrp' : p'.2.1 ∈ p'.1 := hroot' p' List.mem_cons_self
      -- a vertex of the first part is in no other part
      have hD : ∀ x, x ∈ p.1 → ¬ ∃ q ∈ qs, x ∈ q.1 := by
        rintro x hx ⟨q, hq, hxq⟩
        exact Finset.disjoint_left.mp (hsp q hq).1 hx hxq
      have hD' : ∀ y, y ∈ p'.1 → ¬ ∃ q ∈ qs', y ∈ q.1 := by
        rintro y hy ⟨q, hq, hyq⟩
        exact Finset.disjoint_left.mp (hsp' q hq).1 hy hyq
      have hsplit : ∀ x, (∃ q ∈ p :: qs, x ∈ q.1) → x ∈ p.1 ∨ ∃ q ∈ qs, x ∈ q.1 := by
        rintro x ⟨q, hq, hx⟩
        rcases List.mem_cons.mp hq with hqp | hq
        · rw [hqp] at hx
          exact Or.inl hx
        · exact Or.inr ⟨q, hq, hx⟩
      have hsplit' : ∀ y, (∃ q ∈ p' :: qs', y ∈ q.1) → y ∈ p'.1 ∨ ∃ q ∈ qs', y ∈ q.1 := by
        rintro y ⟨q, hq, hy⟩
        rcases List.mem_cons.mp hq with hqp | hq
        · rw [hqp] at hy
          exact Or.inl hy
        · exact Or.inr ⟨q, hq, hy⟩
      have hm0 : ∀ x, x ∈ p.1 → f0 x ∈ p'.1 := fun x hx => hf0.maps x hx
      have hmg : ∀ x, (∃ q ∈ qs, x ∈ q.1) → ∃ q ∈ qs', g x ∈ q.1 := fun x hx => hg.maps x hx
      classical
      obtain ⟨f, hf1, hf2'⟩ : ∃ f : V → W, (∀ x, x ∈ p.1 → f x = f0 x) ∧
          (∀ x, x ∉ p.1 → f x = g x) :=
        ⟨fun x => if x ∈ p.1 then f0 x else g x, fun x hx => by simp [hx],
          fun x hx => by simp [hx]⟩
      have hf2 : ∀ x, (∃ q ∈ qs, x ∈ q.1) → f x = g x :=
        fun x hx => hf2' x fun h => hD x h hx
      refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · -- `f` maps parts to parts
        intro x hx
        rcases hsplit x hx with hx | hx
        · rw [hf1 x hx]
          exact ⟨p', List.mem_cons_self, hm0 x hx⟩
        · rw [hf2 x hx]
          obtain ⟨q', hq', hy⟩ := hmg x hx
          exact ⟨q', List.mem_cons_of_mem _ hq', hy⟩
      · -- `f` is injective
        intro x y hx hy hxy
        rcases hsplit x hx with hx | hx <;> rcases hsplit y hy with hy | hy
        · rw [hf1 x hx, hf1 y hy] at hxy
          exact hf0.inj x y hx hy hxy
        · rw [hf1 x hx, hf2 y hy] at hxy
          obtain ⟨q', hq', hgy⟩ := hmg y hy
          rw [← hxy] at hgy
          exact absurd ⟨q', hq', hgy⟩ (hD' _ (hm0 x hx))
        · rw [hf2 x hx, hf1 y hy] at hxy
          obtain ⟨q', hq', hgx⟩ := hmg x hx
          rw [hxy] at hgx
          exact absurd ⟨q', hq', hgx⟩ (hD' _ (hm0 y hy))
        · rw [hf2 x hx, hf2 y hy] at hxy
          exact hg.inj x y hx hy hxy
      · -- `f` is surjective
        intro y hy
        rcases hsplit' y hy with hy | hy
        · obtain ⟨x, hx, hxy⟩ := hf0.surj y hy
          exact ⟨x, ⟨p, List.mem_cons_self, hx⟩, by rw [hf1 x hx]; exact hxy⟩
        · obtain ⟨x, hx, hxy⟩ := hg.surj y hy
          obtain ⟨q, hq, hxq⟩ := hx
          exact ⟨x, ⟨q, List.mem_cons_of_mem _ hq, hxq⟩,
            by rw [hf2 x ⟨q, hq, hxq⟩]; exact hxy⟩
      · -- `f` preserves adjacency and non-adjacency
        intro x y hx hy hne
        rcases hsplit x hx with hx | hx <;> rcases hsplit y hy with hy | hy
        · rw [hf1 x hx, hf1 y hy]
          exact hf0.adj_iff x y hx hy hne
        · rw [hf1 x hx, hf2 y hy]
          obtain ⟨q', hq', hgy⟩ := hmg y hy
          obtain ⟨q, hq, hyq⟩ := hy
          have h1 := ((hsp q hq).2 x hx y hyq).1
          have h2 := ((hsp' q' hq').2 (f0 x) (hm0 x hx) (g y) hgy).1
          exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
        · rw [hf2 x hx, hf1 y hy]
          obtain ⟨q', hq', hgx⟩ := hmg x hx
          obtain ⟨q, hq, hxq⟩ := hx
          have h1 := ((hsp q hq).2 y hy x hxq).2
          have h2 := ((hsp' q' hq').2 (f0 y) (hm0 y hy) (g x) hgx).2
          exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
        · rw [hf2 x hx, hf2 y hy]
          exact hg.adj_iff x y hx hy hne
      · -- roots of parts correspond to roots of parts
        intro x hx
        rcases hsplit x hx with hx | hx
        · rw [hf1 x hx]
          constructor
          · rintro ⟨q, hq, hxq⟩
            rcases List.mem_cons.mp hq with hqp | hq
            · refine ⟨p', List.mem_cons_self, ?_⟩
              rw [hxq, hqp]
              exact hr0
            · have hxq' : x ∈ q.1 := by
                rw [hxq]
                exact hroot q (List.mem_cons_of_mem _ hq)
              exact absurd ⟨q, hq, hxq'⟩ (hD x hx)
          · rintro ⟨q', hq', hfx⟩
            rcases List.mem_cons.mp hq' with hqp | hq'
            · refine ⟨p, List.mem_cons_self, ?_⟩
              rw [hqp, ← hr0] at hfx
              exact hf0.inj x p.2.1 hx hrp hfx
            · have hfx' : f0 x ∈ q'.1 := by
                rw [hfx]
                exact hroot' q' (List.mem_cons_of_mem _ hq')
              exact absurd ⟨q', hq', hfx'⟩ (hD' _ (hm0 x hx))
        · rw [hf2 x hx]
          constructor
          · rintro ⟨q, hq, hxq⟩
            rcases List.mem_cons.mp hq with hqp | hq
            · have hxp : x ∈ p.1 := by
                rw [hxq, hqp]
                exact hrp
              exact absurd hx (hD x hxp)
            · obtain ⟨q', hq', h⟩ := (hgr x hx).mp ⟨q, hq, hxq⟩
              exact ⟨q', List.mem_cons_of_mem _ hq', h⟩
          · rintro ⟨q', hq', hgx⟩
            rcases List.mem_cons.mp hq' with hqp | hq'
            · have hgp : g x ∈ p'.1 := by
                rw [hgx, hqp]
                exact hrp'
              exact absurd (hmg x hx) (hD' _ hgp)
            · obtain ⟨q, hq, h⟩ := (hgr x hx).mpr ⟨q', hq', hgx⟩
              exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- **A rose tree determines its graph.**  If two graphs are the same rose tree, there is an
isomorphism between them that sends the root to the root. -/
theorem Rep.exists_isIsoOn {adj : V → V → Prop} {adj' : W → W → Prop} {S : Finset V} {r : V}
    {t : T} (h : Rep adj S r t) :
    ∀ (S' : Finset W) (r' : W), Rep adj' S' r' t →
      ∃ f : V → W, IsIsoOn adj adj' (fun x => x ∈ S) (fun y => y ∈ S') f ∧ f r = r' := by
  induction h with
  | mk S r ps mem root sep rep adj_root ih =>
    intro S' r' h'
    obtain ⟨ps', hb', heq⟩ := rep_iff.mp h'
    have hmap : (ps.map fun p => p.2.2) = (ps'.map fun p => p.2.2) := T.node.inj heq
    have hroots : ∀ p ∈ ps, p.2.1 ∈ p.1 := fun p hp => (rep p hp).root_mem
    have hroots' : ∀ p ∈ ps', p.2.1 ∈ p.1 := fun p hp => (hb'.rep p hp).root_mem
    obtain ⟨g, hg, hgr⟩ := glue_parts adj adj' r' ps ps' hmap sep hb'.sep hroots hroots'
      (fun p hp S'' r'' h'' => ih p hp S'' r'' h'') hb'.rep
    have hmg : ∀ x, (∃ q ∈ ps, x ∈ q.1) → ∃ q ∈ ps', g x ∈ q.1 := fun x hx => hg.maps x hx
    classical
    obtain ⟨f, hfr, hfo⟩ : ∃ f : V → W, f r = r' ∧ ∀ x, x ≠ r → f x = g x :=
      ⟨fun x => if x = r then r' else g x, by simp, fun x hx => by simp [hx]⟩
    have hpart : ∀ x, (∃ p ∈ ps, x ∈ p.1) → x ≠ r := by
      rintro x ⟨p, hp, hx⟩ hxr
      rw [hxr] at hx
      exact root p hp hx
    have hpart' : ∀ y, (∃ p ∈ ps', y ∈ p.1) → y ≠ r' := by
      rintro y ⟨p, hp, hy⟩ hyr
      rw [hyr] at hy
      exact hb'.root p hp hy
    refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, hfr⟩
    · intro x hx
      rcases (mem x).mp hx with hxr | hx
      · rw [hxr, hfr]
        exact hb'.root_mem
      · rw [hfo x (hpart x hx)]
        exact (hb'.mem _).mpr (Or.inr (hmg x hx))
    · intro x y hx hy hxy
      rcases (mem x).mp hx with hxr | hx <;> rcases (mem y).mp hy with hyr | hy
      · rw [hxr, hyr]
      · rw [hxr, hfr, hfo y (hpart y hy)] at hxy
        exact absurd hxy.symm (hpart' _ (hmg y hy))
      · rw [hyr, hfr, hfo x (hpart x hx)] at hxy
        exact absurd hxy (hpart' _ (hmg x hx))
      · rw [hfo x (hpart x hx), hfo y (hpart y hy)] at hxy
        exact hg.inj x y hx hy hxy
    · intro y hy
      rcases (hb'.mem y).mp hy with hyr | hy
      · exact ⟨r, (mem r).mpr (Or.inl rfl), by rw [hfr, hyr]⟩
      · obtain ⟨x, hx, hxy⟩ := hg.surj y hy
        exact ⟨x, (mem x).mpr (Or.inr hx), by rw [hfo x (hpart x hx)]; exact hxy⟩
    · intro x y hx hy hne
      rcases (mem x).mp hx with hxr | hx <;> rcases (mem y).mp hy with hyr | hy
      · exact absurd (hxr.trans hyr.symm) hne
      · -- the root and a vertex of a branch
        obtain ⟨p', hp', hgy⟩ := hmg y hy
        have hy' := hy
        obtain ⟨p, hp, hyp⟩ := hy
        have e1 := (hb'.adj_root p' hp' (g y) hgy).1
        have e2 := root_iff_of_sep hb'.sep hroots' hp' hgy
        have e3 := hgr y hy'
        have e4 := root_iff_of_sep sep hroots hp hyp
        have e5 := (adj_root p hp y hyp).1
        rw [hxr, hfr, hfo y (hpart y hy')]
        exact e1.trans (e2.trans (e3.symm.trans (e4.symm.trans e5.symm)))
      · -- a vertex of a branch and the root
        obtain ⟨p', hp', hgx⟩ := hmg x hx
        have hx' := hx
        obtain ⟨p, hp, hxp⟩ := hx
        have e1 := (hb'.adj_root p' hp' (g x) hgx).2
        have e2 := root_iff_of_sep hb'.sep hroots' hp' hgx
        have e3 := hgr x hx'
        have e4 := root_iff_of_sep sep hroots hp hxp
        have e5 := (adj_root p hp x hxp).2
        rw [hyr, hfr, hfo x (hpart x hx')]
        exact e1.trans (e2.trans (e3.symm.trans (e4.symm.trans e5.symm)))
      · rw [hfo x (hpart x hx), hfo y (hpart y hy)]
        exact hg.adj_iff x y hx hy hne

/-- Two graphs of Mathlib that are the same rose tree are isomorphic. -/
theorem Rep.nonempty_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {r' : W} {t : T} (h : Rep G.Adj Finset.univ r t)
    (h' : Rep H.Adj Finset.univ r' t) : Nonempty (G ≃g H) := by
  obtain ⟨f, hf, -⟩ := h.exists_isIsoOn Finset.univ r' h'
  have hinj : Function.Injective f :=
    fun x y hxy => hf.inj x y (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨x, -, hx⟩ := hf.surj y (Finset.mem_univ y)
    exact ⟨x, hx⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩⟩
  intro x y
  show H.Adj (f x) (f y) ↔ G.Adj x y
  by_cases hxy : x = y
  · rw [hxy]
    exact ⟨fun h => absurd h H.irrefl, fun h => absurd h G.irrefl⟩
  · exact hf.adj_iff x y (Finset.mem_univ x) (Finset.mem_univ y) hxy

end Iso

/-! ## The spider `S(2,2,2)` as a graph -/

/-- The spider `S(2,2,2)` on the vertices `0, …, 6`: the centre is `0` and the three legs are
`0 - 1 - 2`, `0 - 3 - 4` and `0 - 5 - 6`. -/
def spider222 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun x y =>
    (x.val, y.val) ∈ [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]

instance : DecidableRel spider222.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun x y : Fin 7 =>
    (x.val, y.val) ∈ [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]).Adj)

/-- The graph `spider222` is the rose tree `s222`, rooted at the centre. -/
theorem rep_spider222 : Rep spider222.Adj Finset.univ 0 s222 := by
  have hleaf : ∀ v : Fin 7, Rep spider222.Adj {v} v (node []) := fun v =>
    Rep.mk {v} v [] (by simp) (by simp) List.Pairwise.nil (by simp) (by simp)
  have hleg : ∀ u w : Fin 7, u ≠ w → spider222.Adj u w →
      Rep spider222.Adj {u, w} u (chain 1) := by
    intro u w huw hadj
    refine Rep.mk {u, w} u [({w}, w, node [])] (by simp) (by simpa using huw) (by simp)
      (by simpa using hleaf w) ?_
    intro p hp x hx
    rw [List.mem_singleton] at hp
    rw [hp] at hx ⊢
    have hxw : x = w := Finset.mem_singleton.mp hx
    rw [hxw]
    exact ⟨⟨fun _ => rfl, fun _ => hadj⟩, ⟨fun _ => rfl, fun _ => hadj.symm⟩⟩
  have hsep : ∀ A B : Finset (Fin 7),
      (Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ spider222.Adj x y ∧ ¬ spider222.Adj y x) →
      Sep spider222.Adj A B := fun _ _ h => h
  refine Rep.mk Finset.univ 0
    [({1, 2}, 1, chain 1), ({3, 4}, 3, chain 1), ({5, 6}, 5, chain 1)] ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      List.Pairwise.nil))
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl <;> exact hsep _ _ (by decide)
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl
      exact hsep _ _ (by decide)
    · intro q hq
      simp at hq
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hleg 1 2 (by decide) (by decide)
    · exact hleg 3 4 (by decide) (by decide)
    · exact hleg 5 6 (by decide) (by decide)
  · decide

/-- The graph `spider222` is a tree. -/
theorem isTree_spider222 : spider222.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun w => ?_⟩
    have h1 : spider222.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
    have h2 : spider222.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
    have h3 : spider222.Reachable 0 3 := SimpleGraph.Adj.reachable (by decide)
    have h4 : spider222.Reachable 3 4 := SimpleGraph.Adj.reachable (by decide)
    have h5 : spider222.Reachable 0 5 := SimpleGraph.Adj.reachable (by decide)
    have h6 : spider222.Reachable 5 6 := SimpleGraph.Adj.reachable (by decide)
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact h1
    · exact h1.trans h2
    · exact h3
    · exact h3.trans h4
    · exact h5
    · exact h5.trans h6
  · have hdeg : ∑ v, spider222.degree v = 12 := by
      simp only [degree_eq_card_filter]
      decide
    have h2 := spider222.sum_degrees_eq_twice_card_edges
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega

/-! ## Paths -/

section Paths

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite tree with all degrees at most two is a chain, when it is rooted at an end. -/
theorem exists_rep_chain (hG : G.IsTree) (hdeg : ∀ v, G.degree v ≤ 2) :
    ∃ r : V, Rep G.Adj Finset.univ r (chain (Fintype.card V - 1)) := by
  obtain ⟨r, hr⟩ : ∃ r : V, G.degree r ≤ 1 := by
    rcases subsingleton_or_nontrivial V with hs | hnt
    · obtain ⟨r⟩ := hG.connected.nonempty
      have h1 := G.degree_lt_card_verts r
      have h2 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hs
      exact ⟨r, by omega⟩
    · obtain ⟨r, hr⟩ := hG.exists_vert_degree_one_of_nontrivial
      exact ⟨r, le_of_eq hr⟩
  obtain ⟨t, ht⟩ := exists_rep_of_isTree G hG r
  have hsize : t.size = Fintype.card V := by rw [← ht.card_eq, Finset.card_univ]
  have hbr : nbranch t = 0 := by
    have h1 : ∑ v, w3 (Finset.univ.filter fun x => G.Adj v x).card = nbranch t :=
      ht.sum_degree (fun _ => G.irrefl) w3
    rw [← h1]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [← degree_eq_card_filter, w3]
    have := hdeg v
    split_ifs with h
    · omega
    · rfl
  have hroot : t.children.length ≤ 1 := by
    obtain ⟨ps, hb, rfl⟩ := rep_iff.mp ht
    rw [children_node, List.length_map, ← hb.card_nbrs G.irrefl, ← degree_eq_card_filter]
    exact hr
  have hchain := eq_chain_of_root_le_one hroot (length_le_two_of_nbranch hbr)
  rw [hsize] at hchain
  rw [hchain] at ht
  exact ⟨r, ht⟩

/-- A finite tree with all degrees at most two is isomorphic to the path graph. -/
theorem iso_pathGraph_of_degree_le_two (hG : G.IsTree) (hdeg : ∀ v, G.degree v ≤ 2) (n : ℕ)
    (hn : Fintype.card V = n + 1) [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj] :
    Nonempty (G ≃g SimpleGraph.pathGraph (n + 1)) := by
  obtain ⟨r, hr⟩ := exists_rep_chain G hG hdeg
  obtain ⟨r', hr'⟩ := exists_rep_chain (SimpleGraph.pathGraph (n + 1))
    (SimpleGraph.isTree_pathGraph_add_one n) (pathGraph_degree_le_two (n + 1))
  rw [hn] at hr
  rw [Fintype.card_fin] at hr'
  exact hr.nonempty_iso hr'

omit [DecidableEq V] in
/-- A graph isomorphic to a path graph has all degrees at most two. -/
theorem degree_le_two_of_iso_pathGraph (n : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj]
    (φ : G ≃g SimpleGraph.pathGraph n) (v : V) : G.degree v ≤ 2 := by
  have h1 : G.degree v ≤ (SimpleGraph.pathGraph n).degree (φ v) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn φ ?_ φ.injective.injOn
    intro x hx
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx ⊢
    exact φ.map_rel_iff.mpr hx
  exact le_trans h1 (pathGraph_degree_le_two n (φ v))

/-- **Paths.**  A finite tree has all degrees at most two if and only if it is isomorphic to
the path graph of Mathlib with the same number of vertices. -/
theorem degree_le_two_iff_iso_pathGraph (hG : G.IsTree) (n : ℕ)
    (hn : Fintype.card V = n + 1) [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj] :
    (∀ v, G.degree v ≤ 2) ↔ Nonempty (G ≃g SimpleGraph.pathGraph (n + 1)) :=
  ⟨fun h => iso_pathGraph_of_degree_le_two G hG h n hn,
    fun ⟨φ⟩ v => degree_le_two_of_iso_pathGraph G (n + 1) φ v⟩

end Paths

/-! ## The equality case, and Theorem 1.1 for graphs -/

section Final

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Equality case, for graphs.**  For a finite tree `G`, equality holds in
`E(G) - a n ≥ (2/105) ∑_v (deg v - 2)⁺` if and only if all the degrees are at most two or `G`
is isomorphic to the spider `S(2,2,2)`. -/
theorem equality_case_graph (hG : G.IsTree) :
    ((expGreedy G.Adj Finset.univ : ℚ) : ℝ) - (a (Fintype.card V) : ℝ)
        = (2 / 105 : ℝ) * ((∑ v, (G.degree v - 2) : ℕ) : ℝ)
      ↔ (∀ v, G.degree v ≤ 2) ∨ Nonempty (G ≃g spider222) := by
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨t, ht⟩ := exists_rep_of_isTree G hG r
  have hX : expGreedy G.Adj Finset.univ = X t := expGreedy_eq_X G.Adj ht
  have hsize : t.size = Fintype.card V := by rw [← ht.card_eq, Finset.card_univ]
  have hsum := fun f : ℕ → ℕ => ht.sum_degree (fun _ => G.irrefl) f
  have hb : b t = ∑ v, (G.degree v - 2) := by
    have h1 : ∑ v, ((Finset.univ.filter fun x => G.Adj v x).card - 2) = b t :=
      hsum fun d => d - 2
    rw [← h1]
    exact Finset.sum_congr rfl fun v _ => by rw [degree_eq_card_filter]
  have hbr : nbranch t = (Finset.univ.filter fun v => 3 ≤ G.degree v).card := by
    have h1 : ∑ v, w3 (Finset.univ.filter fun x => G.Adj v x).card = nbranch t := hsum w3
    rw [← h1, Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ => by rw [degree_eq_card_filter, w3]
  constructor
  · intro heq
    rw [hX, ← hsize, ← hb] at heq
    rcases equality_case t heq with h0 | ⟨bs, hbs, h222⟩
    · left
      intro v
      by_contra hcon
      have hv : v ∈ Finset.univ.filter fun v => 3 ≤ G.degree v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
      have := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    · right
      obtain ⟨v, qs, hq, hqs⟩ := ht.exists_branches_of_mem_views hbs
      have hs : T.node (qs.map fun p => p.2.2) = s222 :=
        eq_s222_of_sizes (by rw [hqs]; exact h222)
      have hrep : Rep G.Adj Finset.univ v s222 := rep_iff.mpr ⟨qs, hq, hs.symm⟩
      exact hrep.nonempty_iso rep_spider222
  · rintro (hdeg | ⟨⟨φ⟩⟩)
    · have h0 : ∑ v, (G.degree v - 2) = 0 := Finset.sum_eq_zero fun v _ => by
        have := hdeg v
        omega
      rw [expGreedy_of_degree_le_two G hG hdeg, h0]
      simp
    · have hrep : Rep G.Adj Finset.univ (φ.symm 0) s222 := by
        have h := rep_spider222.map (adj' := G.Adj) φ.symm φ.symm.injective
          (fun x y => φ.symm.map_rel_iff)
        rwa [Finset.image_univ_of_surjective φ.symm.surjective] at h
      obtain ⟨hX', hs', hb', -, -⟩ := Rep.invariants (fun _ => G.irrefl) ht hrep
      rw [hX, ← hsize, ← hb, hX', hs', hb']
      exact s222_equality

/-- The equality case with both extremal trees given up to isomorphism: equality holds if and
only if `G` is isomorphic to the path graph or to the spider `S(2,2,2)`. -/
theorem equality_iff_path_or_spider (hG : G.IsTree) (n : ℕ) (hn : Fintype.card V = n + 1)
    [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj] :
    ((expGreedy G.Adj Finset.univ : ℚ) : ℝ) - (a (Fintype.card V) : ℝ)
        = (2 / 105 : ℝ) * ((∑ v, (G.degree v - 2) : ℕ) : ℝ)
      ↔ Nonempty (G ≃g SimpleGraph.pathGraph (n + 1)) ∨ Nonempty (G ≃g spider222) := by
  rw [equality_case_graph G hG, degree_le_two_iff_iso_pathGraph G hG n hn]

/-- In a finite tree with at least two vertices, `L = ∑_v (deg v - 2)⁺ + 2`. -/
theorem leaves_eq_excess_add_two (hG : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    (Finset.univ.filter fun v => G.degree v = 1).card = ∑ v, (G.degree v - 2) + 2 := by
  obtain ⟨t, -, hsize, hleaves, hb, -⟩ := exists_tree_data G hG
  rw [← hleaves, ← hb]
  exact (b_add_two t (by omega)).symm

/-- **Theorem 1.1 of the paper, for graphs.**  Let `G` be a finite tree with `n + 1 ≥ 2`
vertices and `L` leaves, and let `E` be the expected size of the random greedy independent
set.  Then `E(G) - E(P_{n+1}) ≥ (2/105) (L - 2)`, and equality holds if and only if `G` is
isomorphic to the path graph `P_{n+1}` or to the spider `S(2,2,2)`. -/
theorem leaf_stability_theorem (hG : G.IsTree) (n : ℕ) (hn : Fintype.card V = n + 1)
    (h2 : 1 ≤ n) [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj] :
    (2 / 105 : ℝ) * (((Finset.univ.filter fun v => G.degree v = 1).card : ℝ) - 2)
        ≤ ((expGreedy G.Adj Finset.univ : ℚ) : ℝ)
          - ((expGreedy (SimpleGraph.pathGraph (n + 1)).Adj Finset.univ : ℚ) : ℝ) ∧
      (((expGreedy G.Adj Finset.univ : ℚ) : ℝ)
          - ((expGreedy (SimpleGraph.pathGraph (n + 1)).Adj Finset.univ : ℚ) : ℝ)
        = (2 / 105 : ℝ) * (((Finset.univ.filter fun v => G.degree v = 1).card : ℝ) - 2)
        ↔ Nonempty (G ≃g SimpleGraph.pathGraph (n + 1)) ∨ Nonempty (G ≃g spider222)) := by
  have hL : ((Finset.univ.filter fun v => G.degree v = 1).card : ℝ) - 2
      = ((∑ v, (G.degree v - 2) : ℕ) : ℝ) := by
    rw [leaves_eq_excess_add_two G hG (by omega), Nat.cast_add, Nat.cast_ofNat]
    ring
  have hP : expGreedy (SimpleGraph.pathGraph (n + 1)).Adj Finset.univ
      = a (Fintype.card V) := by
    rw [expGreedy_pathGraph, hn]
  rw [hL, hP]
  exact ⟨leaf_stability_excess_graph G hG, equality_iff_path_or_spider G hG n hn⟩

end Final

/-- Equality does hold for the spider `S(2,2,2)`, which has seven vertices and three leaves:
the second alternative of the equality case is not vacuous. -/
theorem spider222_equality :
    ((expGreedy spider222.Adj Finset.univ : ℚ) : ℝ)
        - ((expGreedy (SimpleGraph.pathGraph 7).Adj Finset.univ : ℚ) : ℝ)
      = (2 / 105 : ℝ) * (((Finset.univ.filter fun v => spider222.degree v = 1).card : ℝ) - 2) :=
  (leaf_stability_theorem spider222 isTree_spider222 6 (Fintype.card_fin 7) (by norm_num)).2.mpr
    (Or.inr ⟨SimpleGraph.Iso.refl⟩)

/-! ## Corollary 1.2 of the paper, for graphs -/

section Corollary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite tree that is not isomorphic to the path graph exceeds it by at least `2/105`. -/
theorem gap_of_not_iso_pathGraph (hG : G.IsTree) (n : ℕ) (hn : Fintype.card V = n + 1)
    [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj]
    (h : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (n + 1))) :
    ((expGreedy (SimpleGraph.pathGraph (n + 1)).Adj Finset.univ : ℚ) : ℝ) + 2 / 105
      ≤ ((expGreedy G.Adj Finset.univ : ℚ) : ℝ) := by
  rw [← degree_le_two_iff_iso_pathGraph G hG n hn] at h
  obtain ⟨v, hv⟩ := not_forall.mp h
  rw [expGreedy_pathGraph, ← hn]
  exact path_unique_minimiser_graph G hG (v := v) (by omega)

/-- **The path is the unique minimiser.**  A finite tree has the same expected size as the
path graph on the same number of vertices if and only if it is isomorphic to it.  (That the
path graph is a minimiser is `pathGraph_minimises`.) -/
theorem eq_pathGraph_iff_iso (hG : G.IsTree) (n : ℕ) (hn : Fintype.card V = n + 1)
    [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj] :
    expGreedy G.Adj Finset.univ = expGreedy (SimpleGraph.pathGraph (n + 1)).Adj Finset.univ
      ↔ Nonempty (G ≃g SimpleGraph.pathGraph (n + 1)) := by
  constructor
  · intro heq
    by_contra hcon
    have h := gap_of_not_iso_pathGraph G hG n hn hcon
    rw [heq] at h
    linarith
  · intro hiso
    have hdeg := (degree_le_two_iff_iso_pathGraph G hG n hn).mpr hiso
    rw [expGreedy_of_degree_le_two G hG hdeg, expGreedy_pathGraph, hn]

/-- A finite tree exceeds the path graph by exactly `2/105` if and only if it is isomorphic
to the spider `S(2,2,2)`. -/
theorem gap_eq_iff_iso_spider (hG : G.IsTree) (n : ℕ) (hn : Fintype.card V = n + 1)
    [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj] :
    ((expGreedy G.Adj Finset.univ : ℚ) : ℝ)
        = ((expGreedy (SimpleGraph.pathGraph (n + 1)).Adj Finset.univ : ℚ) : ℝ) + 2 / 105
      ↔ Nonempty (G ≃g spider222) := by
  have hP : expGreedy (SimpleGraph.pathGraph (n + 1)).Adj Finset.univ
      = a (Fintype.card V) := by
    rw [expGreedy_pathGraph, hn]
  rw [hP]
  constructor
  · intro heq
    have hnot : ¬ ∀ v, G.degree v ≤ 2 := by
      intro hdeg
      rw [expGreedy_of_degree_le_two G hG hdeg] at heq
      linarith
    obtain ⟨v, hv⟩ := not_forall.mp hnot
    have hge : 1 ≤ ∑ v, (G.degree v - 2) := by
      have h1 : G.degree v - 2 ≤ ∑ v, (G.degree v - 2) :=
        Finset.single_le_sum (f := fun v => G.degree v - 2) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)
      omega
    have hle := leaf_stability_excess_graph G hG
    rw [heq] at hle
    have hle' : ((∑ v, (G.degree v - 2) : ℕ) : ℝ) ≤ 1 := by linarith
    have hle'' : ∑ v, (G.degree v - 2) ≤ 1 := by exact_mod_cast hle'
    have hsum : ∑ v, (G.degree v - 2) = 1 := by omega
    have hEq : ((expGreedy G.Adj Finset.univ : ℚ) : ℝ) - (a (Fintype.card V) : ℝ)
        = (2 / 105 : ℝ) * ((∑ v, (G.degree v - 2) : ℕ) : ℝ) := by
      rw [heq, hsum]
      push_cast
      ring
    rcases (equality_case_graph G hG).mp hEq with hdeg | hiso
    · exact absurd (hdeg v) (by omega)
    · exact hiso
  · rintro ⟨φ⟩
    have hrep : Rep G.Adj Finset.univ (φ.symm 0) s222 := by
      have h := rep_spider222.map (adj' := G.Adj) φ.symm φ.symm.injective
        (fun x y => φ.symm.map_rel_iff)
      rwa [Finset.image_univ_of_surjective φ.symm.surjective] at h
    have hX : expGreedy G.Adj Finset.univ = X s222 := expGreedy_eq_X G.Adj hrep
    have hcard : Fintype.card V = 7 := by
      rw [← Finset.card_univ, hrep.card_eq, size_s222]
    rw [hX, X_s222, hcard, a_seven]
    norm_num

end Corollary

/-! ## Evaluated checks -/

-- the expected size on the spider, computed from the definition over the 5040 orderings
#guard expGreedy spider222.Adj Finset.univ = 117 / 35
#guard expGreedy (SimpleGraph.pathGraph 7).Adj Finset.univ = 349 / 105
-- three leaves, one vertex of degree three, six edges
#guard (Finset.univ.filter fun v => spider222.degree v = 1).card = 3
#guard (Finset.univ.filter fun v => spider222.degree v = 3).card = 1
#guard ∑ v, spider222.degree v = 12
-- 117/35 - 349/105 = 2/105 = (2/105) (3 - 2)
#guard (117 / 35 - 349 / 105 : ℚ) = 2 / 105

end Leaf

#print axioms Leaf.Rep.nonempty_iso
#print axioms Leaf.rep_spider222
#print axioms Leaf.isTree_spider222
#print axioms Leaf.degree_le_two_iff_iso_pathGraph
#print axioms Leaf.equality_case_graph
#print axioms Leaf.equality_iff_path_or_spider
#print axioms Leaf.leaf_stability_theorem
#print axioms Leaf.spider222_equality
#print axioms Leaf.gap_of_not_iso_pathGraph
#print axioms Leaf.eq_pathGraph_iff_iso
#print axioms Leaf.gap_eq_iff_iso_spider
