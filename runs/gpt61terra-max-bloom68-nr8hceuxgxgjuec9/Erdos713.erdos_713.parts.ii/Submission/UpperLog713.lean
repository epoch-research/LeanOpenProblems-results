import Submission.UniversalComponents713

/-!
# Upper logarithmic exponents and finite maxima

This module develops the elementary upper-logarithmic growth profile used in
`Decomposition713.md`.  It is independent of `Submission.Spec`.
-/

open SimpleGraph Filter Asymptotics Topology

namespace UpperLog713

universe u v

/-- The added linear term treats zero and linear sequences uniformly. -/
noncomputable def profile (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log ((f n : ℝ) + (n : ℝ)) / Real.log (n : ℝ)

/-- The upper logarithmic growth exponent. -/
noncomputable def upperLog (f : ℕ → ℕ) : ℝ := limsup (profile f) atTop

/-- Every graph extremal number is bounded by the square of the order. -/
theorem extremal_le_square {U : Type u} (F : SimpleGraph U) (n : ℕ) :
    extremalNumber n F ≤ n ^ 2 := by
  classical
  have h : extremalNumber (Fintype.card (Fin n)) F ≤ n ^ 2 := by
    apply (extremalNumber_le_iff (V := Fin n) F (n ^ 2)).2
    intro G _ _
    have hg : G.edgeFinset.card ≤ n.choose 2 := by
      simpa using G.card_edgeFinset_le_card_choose_two
    exact hg.trans (Nat.choose_le_pow n 2)
  simpa using h

/-- Polynomially bounded nonnegative natural sequences have a bounded upper-log
profile. The constants are intentionally coarse and hold eventually. -/
theorem profile_eventually_bounds (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n ^ 2) :
    ∀ᶠ n in atTop, 1 ≤ profile f n ∧ profile f n ≤ 3 := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsq : (f n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hf n
  have hmul := mul_nonneg (sq_nonneg (n : ℝ)) (show 0 ≤ (n : ℝ) - 2 by linarith)
  have hpow : (f n : ℝ) + n ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hnonneg : 0 ≤ (f n : ℝ) := by positivity
  have hlow : Real.log (n : ℝ) ≤ Real.log ((f n : ℝ) + n) :=
    Real.log_le_log hnpos (by linarith)
  have hhigh : Real.log ((f n : ℝ) + n) ≤ Real.log ((n : ℝ) ^ 3) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hhigh
  unfold profile
  constructor
  · rw [le_div_iff₀ hlog]
    simpa using hlow
  · rw [div_le_iff₀ hlog]
    simpa using hhigh

/-- An eventually bounded profile is bounded above in the filter sense. -/
theorem profile_bounded (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n ^ 2) :
    atTop.IsBoundedUnder (· ≤ ·) (profile f) := by
  apply isBoundedUnder_of_eventually_le (a := (3 : ℝ))
  filter_upwards [profile_eventually_bounds f hf] with n h
  exact h.2

/-- An eventually lower-bounded profile is cobounded from above as required by
Mathlib's conditionally complete limsup theorems. -/
theorem profile_cobounded (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n ^ 2) :
    atTop.IsCoboundedUnder (· ≤ ·) (profile f) := by
  apply isCoboundedUnder_le_of_eventually_le atTop
  filter_upwards [profile_eventually_bounds f hf] with n h
  exact h.1

/-- Taking a pointwise maximum commutes with the normalized logarithm at all
large orders. -/
theorem profile_max_eventually (f g : ℕ → ℕ) :
    (profile (fun n => max (f n) (g n))) =ᶠ[atTop]
      (fun n => max (profile f n) (profile g n)) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rcases le_total (f n) (g n) with hfg | hgf
  · have hprof : profile f n ≤ profile g n := by
      unfold profile
      apply div_le_div_of_nonneg_right _ hlog.le
      apply Real.log_le_log (by positivity)
      have : (f n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hfg
      linarith
    rw [max_eq_right hprof]
    simp [profile, max_eq_right hfg]
  · have hprof : profile g n ≤ profile f n := by
      unfold profile
      apply div_le_div_of_nonneg_right _ hlog.le
      apply Real.log_le_log (by positivity)
      have : (g n : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hgf
      linarith
    rw [max_eq_left hprof]
    simp [profile, max_eq_left hgf]

/-- Finite switching of two polynomially bounded sequences cannot hide the
larger upper logarithmic exponent. -/
theorem upperLog_max (f g : ℕ → ℕ)
    (hf : ∀ n, f n ≤ n ^ 2) (hg : ∀ n, g n ≤ n ^ 2) :
    upperLog (fun n => max (f n) (g n)) = max (upperLog f) (upperLog g) := by
  unfold upperLog
  rw [limsup_congr (profile_max_eventually f g)]
  exact limsup_max (profile_cobounded f hf) (profile_cobounded g hg)
    (profile_bounded f hf) (profile_bounded g hg)

/-- A linear additive gap becomes a logarithmic-profile gap of order
`1 / log n`. -/
theorem profile_linear_gap (f g : ℕ → ℕ) (K : ℕ)
    (hgap : ∀ n, f n ≤ g n ∧ g n ≤ f n + K * n) :
    ∀ᶠ n in atTop, profile f n ≤ profile g n ∧
      profile g n ≤ profile f n + Real.log ((K : ℝ) + 1) / Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hFpos : 0 < (f n : ℝ) + (n : ℝ) := by positivity
  have hGpos : 0 < (g n : ℝ) + (n : ℝ) := by positivity
  have hKpos : 0 < (K : ℝ) + 1 := by positivity
  have hfg : (f n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast (hgap n).1
  have hgb : (g n : ℝ) ≤ (f n : ℝ) + (K : ℝ) * (n : ℝ) := by
    exact_mod_cast (hgap n).2
  have hprod : 0 ≤ (K : ℝ) * (f n : ℝ) := by positivity
  have hscale : (g n : ℝ) + n ≤ ((K : ℝ) + 1) * ((f n : ℝ) + n) := by
    nlinarith
  have hlo : Real.log ((f n : ℝ) + n) ≤ Real.log ((g n : ℝ) + n) :=
    Real.log_le_log hFpos (by linarith)
  have hup : Real.log ((g n : ℝ) + n) ≤
      Real.log ((K : ℝ) + 1) + Real.log ((f n : ℝ) + n) := by
    have h := Real.log_le_log hGpos hscale
    rw [Real.log_mul (ne_of_gt hKpos) (ne_of_gt hFpos)] at h
    exact h
  constructor
  · exact div_le_div_of_nonneg_right hlo hlog.le
  · have h := div_le_div_of_nonneg_right hup hlog.le
    simpa [profile, add_div, add_comm] using h

/-- Two polynomially bounded sequences at linear additive distance have
identical upper logarithmic exponents, even if neither has a sharp law. -/
theorem upperLog_of_linear_gap (f g : ℕ → ℕ) (K : ℕ)
    (hgap : ∀ n, f n ≤ g n ∧ g n ≤ f n + K * n)
    (hf : ∀ n, f n ≤ n ^ 2) (hg : ∀ n, g n ≤ n ^ 2) :
    upperLog g = upperLog f := by
  have hlower : upperLog f ≤ upperLog g := by
    apply limsup_le_limsup _ (profile_cobounded f hf) (profile_bounded g hg)
    filter_upwards [profile_linear_gap f g K hgap] with n hn
    exact hn.1
  have hlogt : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => Real.log ((K : ℝ) + 1) / Real.log (n : ℝ))
      atTop (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds hlogt
  have hupper : upperLog g ≤ upperLog f := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hevent : ∀ᶠ n in atTop, profile g n ≤ profile f n + ε := by
      filter_upwards [profile_linear_gap f g K hgap, herr.eventually_lt_const hε]
        with n hn he
      linarith
    have hbounded : atTop.IsBoundedUnder (· ≤ ·) (fun n => profile f n + ε) := by
      apply isBoundedUnder_of_eventually_le (a := (3 : ℝ) + ε)
      filter_upwards [profile_eventually_bounds f hf] with n hn
      linarith
    have h := limsup_le_limsup hevent (profile_cobounded g hg) hbounded
    rw [limsup_add_const atTop (profile f) ε (profile_bounded f hf)
      (profile_cobounded f hf)] at h
    exact h
  exact le_antisymm hupper hlower

/-- Finite maxima cannot conceal a larger upper logarithmic exponent. -/
theorem upperLog_finset_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℕ → ℕ) (hf : ∀ i ∈ s, ∀ n, f i n ≤ n ^ 2) :
    upperLog (fun n => s.sup' hs (fun i => f i n)) =
      s.sup' hs (fun i => upperLog (f i)) := by
  have hprofile : profile (fun n => s.sup' hs (fun i => f i n)) =ᶠ[atTop]
      (fun n => s.sup' hs (fun i => profile (f i) n)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hmono : Monotone (fun k : ℕ => profile (fun _ => k) n) := by
      intro k l hkl
      unfold profile
      apply div_le_div_of_nonneg_right _ hlog.le
      apply Real.log_le_log (by positivity)
      have hk : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
      linarith
    simpa only [Function.comp_apply, profile] using
      (Finset.apply_sup'_eq_sup'_comp hs (fun k : ℕ => profile (fun _ => k) n)
        (fun x y => hmono.map_sup x y))
  unfold upperLog
  rw [limsup_congr hprofile]
  exact limsup_finset_sup' hs (fun i hi => profile_cobounded (f i) (hf i hi))
    (fun i hi => profile_bounded (f i) (hf i hi))

/-- A positive two-sided power envelope determines the logarithmic profile. -/
theorem profile_tendsto_of_power_bounds (f : ℕ → ℕ) (a L U : ℝ)
    (hL : 0 < L) (hU : 0 < U)
    (hbound : ∀ᶠ n : ℕ in atTop,
      L * (n : ℝ) ^ a ≤ (f n : ℝ) + (n : ℝ) ∧
        (f n : ℝ) + (n : ℝ) ≤ U * (n : ℝ) ^ a) :
    Tendsto (profile f) atTop (𝓝 a) := by
  have hlogt : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have haux (C : ℝ) : Tendsto (fun n : ℕ => a + C / Real.log (n : ℝ)) atTop (𝓝 a) := by
    have h := Tendsto.div_atTop (tendsto_const_nhds (x := C)) hlogt
    simpa using tendsto_const_nhds.add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (haux (Real.log L)) (haux (Real.log U))
  · filter_upwards [hbound, eventually_ge_atTop 2] with n hn hn2
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnpos : 0 < (n : ℝ) := by linarith
    have hp : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hnpos a
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlog := Real.log_le_log (mul_pos hL hp) hn.1
    rw [Real.log_mul (ne_of_gt hL) (ne_of_gt hp), Real.log_rpow hnpos] at hlog
    unfold profile
    rw [le_div_iff₀ hl]
    have hlogne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hl
    field_simp
    linarith
  · filter_upwards [hbound, eventually_ge_atTop 2] with n hn hn2
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnpos : 0 < (n : ℝ) := by linarith
    have hp : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hnpos a
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hpos : 0 < (f n : ℝ) + (n : ℝ) := by positivity
    have hlog := Real.log_le_log hpos hn.2
    rw [Real.log_mul (ne_of_gt hU) (ne_of_gt hp), Real.log_rpow hnpos] at hlog
    unfold profile
    rw [div_le_iff₀ hl]
    have hlogne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hl
    field_simp
    linarith

/-- Sharp positive superlinear powers determine the upper logarithmic exponent. -/
theorem upperLog_of_sharp_power (f : ℕ → ℕ) {a c : ℝ} (ha : 1 < a) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (f n : ℝ))
      (fun n => c * (n : ℝ) ^ a)) : upperLog f = a := by
  have hden : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (mul_pos hc (Real.rpow_pos_of_pos hnpos a))
  have hratio := (isEquivalent_iff_tendsto_one hden).mp heq
  have hlow := (tendsto_order.mp hratio).1 (1 / 2 : ℝ) (by norm_num)
  have hhigh := (tendsto_order.mp hratio).2 (2 : ℝ) (by norm_num)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (c / 2) * (n : ℝ) ^ a ≤ (f n : ℝ) + (n : ℝ) ∧
        (f n : ℝ) + (n : ℝ) ≤ (2 * c + 1) * (n : ℝ) ^ a := by
    filter_upwards [hlow, hhigh, eventually_ge_atTop 2] with n hlo hhi hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : 0 < (n : ℝ) := by linarith
    have hp : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hnpos a
    have hcp : 0 < c * (n : ℝ) ^ a := mul_pos hc hp
    change (1 / 2 : ℝ) < (f n : ℝ) / (c * (n : ℝ) ^ a) at hlo
    change (f n : ℝ) / (c * (n : ℝ) ^ a) < (2 : ℝ) at hhi
    rw [lt_div_iff₀ hcp] at hlo
    rw [div_lt_iff₀ hcp] at hhi
    have hnle : (n : ℝ) ≤ (n : ℝ) ^ a := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n : ℝ) by linarith) ha.le
    constructor <;> nlinarith
  exact (profile_tendsto_of_power_bounds f a (c / 2) (2 * c + 1)
    (by positivity) (by positivity) hbound).limsup_eq


/-- An arbitrary finite maximum plus a linear toll cannot hide the upper
logarithmic exponent of a sharp superlinear envelope.  This does not claim a
sharp power law for any of the maximizing terms. -/
theorem sharp_envelope_has_upperLog_term {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℕ → ℕ) (g : ℕ → ℕ) (K : ℕ)
    (hf : ∀ i ∈ s, ∀ n, f i n ≤ n ^ 2) (hg : ∀ n, g n ≤ n ^ 2)
    (hgap : ∀ n, s.sup' hs (fun i => f i n) ≤ g n ∧
      g n ≤ s.sup' hs (fun i => f i n) + K * n)
    {a c : ℝ} (ha : 1 < a) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (g n : ℝ))
      (fun n => c * (n : ℝ) ^ a)) :
    ∃ i ∈ s, upperLog (f i) = a := by
  have hmax : ∀ n, s.sup' hs (fun i => f i n) ≤ n ^ 2 := by
    intro n
    exact Finset.sup'_le hs (fun i => f i n) (fun i hi => hf i hi n)
  have hsharp := upperLog_of_sharp_power g ha hc heq
  rw [upperLog_of_linear_gap _ _ K hgap hmax hg,
    upperLog_finset_max s hs f hf] at hsharp
  obtain ⟨i, hi, hmaxeq⟩ := Finset.exists_mem_eq_sup' hs (fun i => upperLog (f i))
  exact ⟨i, hi, hmaxeq.symm.trans hsharp⟩

/-- The upper logarithmic exponent of a disjoint sum is exactly the maximum of
those of its two summands, with no restriction on isolated vertices. -/
theorem disjoint_sum_upperLog {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (J : SimpleGraph W) :
    upperLog (fun n => extremalNumber n (F ⊕g J)) =
      max (upperLog (fun n => extremalNumber n F))
        (upperLog (fun n => extremalNumber n J)) := by
  have hgap := upperLog_of_linear_gap
    (fun n => max (extremalNumber n F) (extremalNumber n J))
    (fun n => extremalNumber n (F ⊕g J))
    (Fintype.card U + Fintype.card W * (Fintype.card W - 2))
    (UniversalComponents713.disjoint_sum_linear_bounds F J)
    (fun n => max_le (extremal_le_square F n) (extremal_le_square J n))
    (fun n => extremal_le_square (F ⊕g J) n)
  rw [hgap, upperLog_max _ _ (extremal_le_square F) (extremal_le_square J)]

/-- A sharp superlinear power law for any disjoint sum supplies the identical
upper-logarithmic exponent for at least one summand, with no isolate
hypotheses and no claim of a sharp law for that summand. -/
theorem sharp_disjoint_sum_has_upperLog_summand
    {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (J : SimpleGraph W) {a c : ℝ} (ha : 1 < a) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n (F ⊕g J) : ℝ))
      (fun n => c * (n : ℝ) ^ a)) :
    upperLog (fun n => extremalNumber n F) = a ∨
      upperLog (fun n => extremalNumber n J) = a := by
  have h := upperLog_of_sharp_power (fun n => extremalNumber n (F ⊕g J)) ha hc heq
  rw [disjoint_sum_upperLog F J] at h
  rcases le_total (upperLog (fun n => extremalNumber n F))
      (upperLog (fun n => extremalNumber n J)) with hle | hge
  · exact Or.inr ((max_eq_right hle).symm.trans h)
  · exact Or.inl ((max_eq_left hge).symm.trans h)

/-- Passing to the unique 2-core preserves upper logarithmic growth. -/
theorem two_core_upperLog {U : Type u} [Fintype U] (H : SimpleGraph U)
    (S : Set U) (hS : LeafPeeling.IsTwoCore H S) :
    upperLog (fun n => extremalNumber n H) =
      upperLog (fun n => extremalNumber n (H.induce S)) := by
  classical
  exact upperLog_of_linear_gap
    (fun n => extremalNumber n (H.induce S)) (fun n => extremalNumber n H)
    (Fintype.card U * (Fintype.card U - 2)) (LeafPeeling.two_core_extremal_bounds H S hS)
    (extremal_le_square (H.induce S)) (extremal_le_square H)

end UpperLog713

#print axioms UpperLog713.upperLog_max
#print axioms UpperLog713.upperLog_finset_max
#print axioms UpperLog713.profile_linear_gap
#print axioms UpperLog713.upperLog_of_linear_gap
#print axioms UpperLog713.profile_tendsto_of_power_bounds
#print axioms UpperLog713.upperLog_of_sharp_power
#print axioms UpperLog713.sharp_envelope_has_upperLog_term
#print axioms UpperLog713.disjoint_sum_upperLog
#print axioms UpperLog713.sharp_disjoint_sum_has_upperLog_summand
#print axioms UpperLog713.two_core_upperLog
