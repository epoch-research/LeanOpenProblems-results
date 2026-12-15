import Mathlib

/-! Independent component lemmas, not importing the 713 specification. -/
open SimpleGraph Finset Filter Asymptotics Topology
open scoped BigOperators

namespace OrbitAgeComponents

universe u v w

/-- A copy of `F` and a disjoint copy of `J` give an ordinary copy of their sum. -/
theorem sum_contained_of_disjoint {U : Type u} {W : Type v} {V : Type w}
    (F : SimpleGraph U) (J : SimpleGraph W) (G : SimpleGraph V) (f : F.Copy G)
    (S : Set V) (hf : ∀ a, f a ∉ S) (hJ : J ⊑ G.induce S) : F ⊕g J ⊑ G := by
  obtain ⟨g⟩ := hJ
  let r : W → V := fun b => (g b).val
  have hr : Function.Injective r := Subtype.val_injective.comp g.injective
  have hdisj : ∀ a b, f a ≠ r b := by
    intro a b hab
    exact hf a (hab ▸ (g b).property)
  let h : F ⊕g J →g G := ⟨Sum.elim f r, by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact f.toHom.map_adj hab
      | inr b => exact False.elim (not_adj_sum_inl_inr a b hab)
    | inr a =>
      cases b with
      | inl b => exact False.elim (not_adj_sum_inl_inr b a hab.symm)
      | inr b => exact g.toHom.map_adj hab⟩
  exact ⟨⟨h, f.injective.sumElim hr hdisj⟩⟩

open scoped Classical in
/-- Removing a finite vertex set destroys at most its size times the order of the host. -/
theorem edge_card_le_induce_compl_add {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.edgeFinset.card ≤ (G.induce (↑Sᶜ : Set V)).edgeFinset.card + S.card * Fintype.card V := by
  classical
  let good : Finset (Sym2 V) := G.edgeFinset.filter (fun e => e.toFinset ⊆ Sᶜ)
  let bad : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ¬ e.toFinset ⊆ Sᶜ)
  let inc : Finset (Sym2 V) := S.biUnion (fun v => G.incidenceFinset v)
  have hgood : good.card = (G.induce (↑Sᶜ : Set V)).edgeFinset.card := by
    exact G.card_filter_edgeFinset_toFinset_subset Sᶜ
  have hsplit : good.card + bad.card = G.edgeFinset.card := by
    simpa [good, bad] using (Finset.card_filter_add_card_filter_not
      (s := G.edgeFinset) (fun e => e.toFinset ⊆ Sᶜ))
  have hbad : bad ⊆ inc := by
    intro e he
    have he' : e ∈ G.edgeFinset ∧ ¬ e.toFinset ⊆ Sᶜ := by simpa [bad] using he
    obtain ⟨v, hv, hvnot⟩ := Finset.not_subset.mp he'.2
    have hvS : v ∈ S := by simpa using hvnot
    have hve : v ∈ e := Sym2.mem_toFinset.mp hv
    have hvi : e ∈ G.incidenceFinset v := by
      rw [G.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨he'.1, hve⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvS, hvi⟩
  have hinc : inc.card ≤ S.card * Fintype.card V := by
    calc
      inc.card ≤ ∑ v ∈ S, (G.incidenceFinset v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ S, G.degree v := by simp
      _ ≤ ∑ _v ∈ S, Fintype.card V := by
        apply Finset.sum_le_sum
        intro v hv
        exact (G.degree_lt_card_verts v).le
      _ = S.card * Fintype.card V := by simp
  have hb := (Finset.card_le_card hbad).trans hinc
  omega

/-- Both components have smaller extremal numbers than the disjoint sum. -/
theorem extremal_sum_lower {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (J : SimpleGraph W) (n : ℕ) :
    max (extremalNumber n F) (extremalNumber n J) ≤ extremalNumber n (F ⊕g J) := by
  apply max_le
  · exact IsContained.extremalNumber_le ⟨(Embedding.sumInl (G := F) (H := J)).toCopy⟩
  · exact IsContained.extremalNumber_le ⟨(Embedding.sumInr (G := F) (H := J)).toCopy⟩


open scoped Classical in
/-- Deleting a copy of `F` leaves a `J`-free graph, giving a general
max-plus-linear upper bound, with the second graph at the smaller order. -/
theorem extremal_sum_upper {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (J : SimpleGraph W) (n : ℕ) :
    extremalNumber n (F ⊕g J) ≤
      max (extremalNumber n F)
        (extremalNumber (n - Fintype.card U) J + Fintype.card U * n) := by
  classical
  have h := extremalNumber_le_iff (V := Fin n) (F ⊕g J)
    (max (extremalNumber n F)
      (extremalNumber (n - Fintype.card U) J + Fintype.card U * n))
  simp only [Fintype.card_fin] at h
  apply h.mpr
  intro G _ hfree
  by_cases hF : F.Free G
  · have hF' := card_edgeFinset_le_extremalNumber hF
    simp only [Fintype.card_fin] at hF'
    exact hF'.trans (le_max_left _ _)
  · have hcopy : F ⊑ G := by
      exact not_not.mp hF
    obtain ⟨f⟩ := hcopy
    let S : Finset (Fin n) := Finset.univ.map f.toEmbedding
    have hS : S.card = Fintype.card U := by simp [S]
    have hf : ∀ a, f a ∉ (↑Sᶜ : Set (Fin n)) := by
      intro a
      simp only [Finset.mem_coe, Finset.mem_compl, not_not]
      exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hJfree : J.Free (G.induce (↑Sᶜ : Set (Fin n))) := by
      intro hJ
      exact hfree (sum_contained_of_disjoint F J G f _ hf hJ)
    have hcard : Fintype.card ↥(↑Sᶜ : Set (Fin n)) = n - Fintype.card U := by
      calc
        Fintype.card ↥(↑Sᶜ : Set (Fin n)) = Sᶜ.card := Fintype.card_coe Sᶜ
        _ = Fintype.card (Fin n) - S.card := Finset.card_compl S
        _ = n - Fintype.card U := by rw [Fintype.card_fin, hS]
    have hbound := card_edgeFinset_le_extremalNumber hJfree
    rw [hcard] at hbound
    have hdel := edge_card_le_induce_compl_add G S
    simp only [hS, Fintype.card_fin] at hdel
    have he : G.edgeFinset.card ≤
        extremalNumber (n - Fintype.card U) J + Fintype.card U * n := by omega
    exact he.trans (le_max_right _ _)


/-- Adding isolated vertices preserves freeness when the forbidden graph has
no isolated vertices. -/
theorem free_map_of_no_isolates {U : Type u} {V : Type v} {W : Type w}
    (J : SimpleGraph U) (G : SimpleGraph V) (f : V ↪ W)
    (hneigh : ∀ a, ∃ b, J.Adj a b) (hfree : J.Free G) : J.Free (G.map f) := by
  classical
  rintro ⟨g⟩
  have hrange : ∀ a, g a ∈ Set.range f := by
    intro a
    obtain ⟨b, hab⟩ := hneigh a
    have hadj := g.toHom.map_adj hab
    obtain ⟨x, y, hxy, hx, hy⟩ := (SimpleGraph.map_adj f G (g a) (g b)).mp hadj
    exact ⟨x, hx⟩
  choose k hk using hrange
  have hadj : ∀ a b, J.Adj a b → G.Adj (k a) (k b) := by
    intro a b hab
    have h := g.toHom.map_adj hab
    change (G.map f).Adj (g a) (g b) at h
    rw [← hk a, ← hk b, SimpleGraph.map_adj_apply] at h
    exact h
  have hinj : Function.Injective k := by
    intro a b hab
    apply g.injective
    change g a = g b
    rw [← hk a, ← hk b, hab]
  exact hfree ⟨⟨⟨k, by intro a b hab; exact hadj a b hab⟩, hinj⟩⟩

set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- Forbidding a graph without isolated vertices gives a nondecreasing
extremal-number sequence. -/
theorem extremal_mono_of_no_isolates {U : Type u} [Fintype U]
    (J : SimpleGraph U) (hneigh : ∀ a, ∃ b, J.Adj a b) :
    Monotone (fun n => extremalNumber n J) := by
  classical
  intro m n hmn
  have h := extremalNumber_le_iff (V := Fin m) J (extremalNumber n J)
  simp only [Fintype.card_fin] at h
  apply h.mpr
  intro G _ hfree
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have hmap := free_map_of_no_isolates J G f hneigh hfree
  have hbound := card_edgeFinset_le_extremalNumber hmap
  have hcard : (G.map f).edgeFinset.card = G.edgeFinset.card := by
    have hs : (G.map f).edgeFinset = G.edgeFinset.map f.sym2Map := by
      apply Finset.coe_injective
      simp only [coe_edgeFinset, Finset.coe_map, edgeSet_map]
    rw [hs, Finset.card_map]
  rw [hcard] at hbound
  simpa using hbound

open scoped Classical in
/-- Max-plus-linear bound for a disjoint sum when the second graph has
no isolated vertices. -/
theorem extremal_sum_upper_unshifted {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W)
    (hneigh : ∀ a, ∃ b, J.Adj a b) (n : ℕ) :
    extremalNumber n (F ⊕g J) ≤
      max (extremalNumber n F) (extremalNumber n J) + Fintype.card U * n := by
  have h := extremal_sum_upper F J n
  have hmono := extremal_mono_of_no_isolates J hneigh (Nat.sub_le n (Fintype.card U))
  change extremalNumber (n - Fintype.card U) J ≤ extremalNumber n J at hmono
  omega

open scoped Classical in
/-- If the second forbidden graph embeds in the first and has no isolated
vertices, their disjoint sum changes the extremal number by at most `|F| n`. -/
theorem extremal_sum_when_contained {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W)
    (hJF : J ⊑ F) (hneigh : ∀ a, ∃ b, J.Adj a b) (n : ℕ) :
    extremalNumber n F ≤ extremalNumber n (F ⊕g J) ∧
    extremalNumber n (F ⊕g J) ≤ extremalNumber n F + Fintype.card U * n := by
  have hlo := extremal_sum_lower F J n
  have hJ := IsContained.extremalNumber_le (n := n) hJF
  have hup := extremal_sum_upper_unshifted F J hneigh n
  rw [max_eq_left hJ] at hlo hup
  exact ⟨hlo, hup⟩

/-- A linear toll is little-o of every positive superlinear power. -/
theorem linear_isLittleO_power (q : ℕ) {a c : ℝ} (ha : 1 < a) (hc : 0 < c) :
    (fun n : ℕ => (q : ℝ) * (n : ℝ)) =o[atTop] (fun n : ℕ => c * (n : ℝ) ^ a) := by
  apply (isLittleO_iff_tendsto' ?_).2
  · have hneg : (1 : ℝ) - a = -(a - 1) := by ring
    have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht' : Tendsto (fun n : ℕ => ((q : ℝ) / c) * (n : ℝ) ^ ((1 : ℝ) - a))
        atTop (𝓝 0) := by
      simpa only [hneg, mul_zero, Function.comp_apply] using ht.const_mul ((q : ℝ) / c)
    apply ht'.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.rpow_sub hn', Real.rpow_one]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp : 0 < c * (n : ℝ) ^ a := mul_pos hc (Real.rpow_pos_of_pos hn' a)
    intro hzero
    exact (ne_of_gt hp hzero).elim


/-- Any two natural sequences at a linear additive distance share every
positive superlinear sharp power asymptotic. -/
theorem power_iff_of_linear_gap (f g : ℕ → ℕ) (K : ℕ)
    (hgap : ∀ n, f n ≤ g n ∧ g n ≤ f n + K * n) {a c : ℝ}
    (ha : 1 < a) (hc : 0 < c) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (g n : ℝ))
      (fun n => c * (n : ℝ) ^ a) ↔
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (f n : ℝ))
      (fun n => c * (n : ℝ) ^ a) := by
  have hlin := linear_isLittleO_power K ha hc
  have hdiff : (fun n : ℕ => (g n : ℝ) - (f n : ℝ)) =o[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ a) := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hlin.bound hε] with n hn
    have hlo : (f n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast (hgap n).1
    have hup : (g n : ℝ) ≤ (f n : ℝ) + (K : ℝ) * (n : ℝ) := by
      exact_mod_cast (hgap n).2
    have hd : ‖(g n : ℝ) - (f n : ℝ)‖ ≤ ‖(K : ℝ) * (n : ℝ)‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo),
        abs_of_nonneg (by positivity)]
      linarith
    exact hd.trans hn
  constructor
  · intro hg
    have h := hg.sub_isLittleO hdiff
    apply h.congr_left
    filter_upwards [] with n
    simp only [Pi.sub_apply]
    ring
  · intro hf
    have h := hf.add_isLittleO hdiff
    apply h.congr_left
    filter_upwards [] with n
    simp only [Pi.add_apply]
    ring

open scoped Classical in
/-- A linearly bounded secondary graph adds only a linear error to the
extremal number of a disjoint sum. The linear bound holds, for example,
for any fixed forest. -/
theorem extremal_sum_when_secondary_linear {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W) (K : ℕ)
    (hlinear : ∀ n, extremalNumber n J ≤ K * n) (n : ℕ) :
    extremalNumber n F ≤ extremalNumber n (F ⊕g J) ∧
    extremalNumber n (F ⊕g J) ≤ extremalNumber n F + (K + Fintype.card U) * n := by
  have hlo := extremal_sum_lower F J n
  have hup := extremal_sum_upper F J n
  have hJ := (hlinear (n - Fintype.card U)).trans
    (Nat.mul_le_mul_left K (Nat.sub_le n (Fintype.card U)))
  constructor
  · exact (le_max_left _ _).trans hlo
  · rw [Nat.add_mul]
    omega

open scoped Classical in
/-- A linearly bounded secondary component cannot change the exponent or
leading constant of a sharp superlinear power law. -/
theorem extremal_sum_power_iff_of_linear_secondary {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W) (K : ℕ)
    (hlinear : ∀ n, extremalNumber n J ≤ K * n) {a c : ℝ}
    (ha : 1 < a) (hc : 0 < c) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n (F ⊕g J) : ℝ))
      (fun n => c * (n : ℝ) ^ a) ↔
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n => c * (n : ℝ) ^ a) := by
  exact power_iff_of_linear_gap (fun n => extremalNumber n F)
    (fun n => extremalNumber n (F ⊕g J)) (K + Fintype.card U)
    (extremal_sum_when_secondary_linear F J K hlinear) ha hc

open scoped Classical in
/-- The difference between the two extremal numbers is negligible on every
positive superlinear power scale. -/
theorem extremal_sum_difference_isLittleO {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W)
    (hJF : J ⊑ F) (hneigh : ∀ a, ∃ b, J.Adj a b) {a c : ℝ}
    (ha : 1 < a) (hc : 0 < c) :
    (fun n : ℕ => (extremalNumber n (F ⊕g J) : ℝ) - (extremalNumber n F : ℝ))
      =o[atTop] (fun n : ℕ => c * (n : ℝ) ^ a) := by
  have hlin := linear_isLittleO_power (Fintype.card U) ha hc
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hlin.bound hε] with n hn
  have hb := extremal_sum_when_contained F J hJF hneigh n
  have hlo : (extremalNumber n F : ℝ) ≤ (extremalNumber n (F ⊕g J) : ℝ) := by
    exact_mod_cast hb.1
  have hup : (extremalNumber n (F ⊕g J) : ℝ) ≤
      (extremalNumber n F : ℝ) + (Fintype.card U : ℝ) * (n : ℝ) := by
    exact_mod_cast hb.2
  have hd : ‖(extremalNumber n (F ⊕g J) : ℝ) - (extremalNumber n F : ℝ)‖ ≤
      ‖(Fintype.card U : ℝ) * (n : ℝ)‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo),
      abs_of_nonneg (by positivity)]
    linarith
  exact hd.trans hn

open scoped Classical in
/-- For a contained second component, a superlinear sharp power law transfers
with the same coefficient and exponent to the disjoint sum. -/
theorem extremal_sum_power_equivalent {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W)
    (hJF : J ⊑ F) (hneigh : ∀ a, ∃ b, J.Adj a b) {a c : ℝ}
    (ha : 1 < a) (hc : 0 < c)
    (hF : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F : ℝ)) (fun n => c * (n : ℝ) ^ a)) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n (F ⊕g J) : ℝ))
      (fun n => c * (n : ℝ) ^ a) := by
  have hdiff := extremal_sum_difference_isLittleO F J hJF hneigh (a := a) (c := c) ha hc
  have h := hF.add_isLittleO hdiff
  apply h.congr_left
  filter_upwards [] with n
  simp only [Pi.add_apply]
  ring

open scoped Classical in
/-- The same reduction works in both directions, with no rationality
assumption and with the identical leading constant. -/
theorem extremal_sum_power_iff {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W)
    (hJF : J ⊑ F) (hneigh : ∀ a, ∃ b, J.Adj a b) {a c : ℝ}
    (ha : 1 < a) (hc : 0 < c) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n (F ⊕g J) : ℝ))
      (fun n => c * (n : ℝ) ^ a) ↔
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n => c * (n : ℝ) ^ a) := by
  constructor
  · intro hsum
    have hdiff := extremal_sum_difference_isLittleO F J hJF hneigh (a := a) (c := c) ha hc
    have h := hsum.sub_isLittleO hdiff
    apply h.congr_left
    filter_upwards [] with n
    simp only [Pi.sub_apply]
    ring
  · exact extremal_sum_power_equivalent F J hJF hneigh ha hc



end OrbitAgeComponents
