import FormalConjecturesUtil

/-! # Simultaneous upper quotas for a vertex sample, by linear rounding. -/

namespace Erdos184Aux

open Finset Set Filter
open scoped BigOperators Topology Classical

section
variable {A B : Type*} [Fintype A] [Fintype B]

/-- The vector `p` on a finite set can be replaced by a vector having the same linear measurements
and no more fractional coordinates than the number of measurements. -/
theorem fractional_reduce (w : A → B → ℝ) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ∃ x : A → ℝ, (∀ a, x a ∈ Set.Icc 0 1) ∧
      (∀ b, ∑ a, x a * w a b = ∑ a, p * w a b) ∧
      (Finset.univ.filter (fun a ↦ x a ∈ Set.Ioo 0 1)).card ≤ Fintype.card B := by
  classical
  let K : Set (A → ℝ) := Set.Icc 0 1 ∩ ⋂ b, {x | ∑ a, x a * w a b = ∑ a, p * w a b}
  have hK : IsCompact K := by
    refine isCompact_Icc.inter_right (isClosed_iInter (fun b ↦ ?_))
    apply isClosed_eq _ continuous_const
    fun_prop
  have hn : K.Nonempty := by
    refine ⟨fun _ ↦ p, ⟨fun _ ↦ hp.1, fun _ ↦ hp.2⟩, mem_iInter.mpr fun _ ↦ rfl⟩
  obtain ⟨x, hx⟩ := hK.extremePoints_nonempty hn
  have hbox (a : A) : x a ∈ Set.Icc 0 1 := ⟨hx.1.1.1 a, hx.1.1.2 a⟩
  have hmeas (b : B) : ∑ a, x a * w a b = ∑ a, p * w a b := mem_iInter.mp hx.1.2 b
  refine ⟨x, hbox, hmeas, ?_⟩
  let s := Finset.univ.filter (fun a ↦ x a ∈ Set.Ioo 0 1)
  change s.card ≤ _
  by_contra! h
  have hdep : ¬LinearIndependent ℝ (fun a : s ↦ w a.1) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨g, hg, z, hz⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let y (a : A) : ℝ := if h : a ∈ s then g ⟨a,h⟩ else 0
  have hg0 (b : B) : ∑ a, y a * w a b = 0 := by
    calc
      _ = ∑ a ∈ s, y a * w a b := by
        refine (sum_subset (subset_univ _) (fun a _ h ↦ ?_)).symm
        simp [y,h]
      _ = _ := by
        rw [← sum_attach]
        simpa [y, Finset.sum_apply, Pi.smul_apply] using congrFun hg b
  have hev (a : A) : ∀ᶠ t : ℝ in 𝓝 0,
      x a - t * y a ∈ Set.Icc 0 1 ∧ x a + t * y a ∈ Set.Icc 0 1 := by
    by_cases ha : a ∈ s
    · have hxa : x a ∈ Set.Ioo 0 1 := (mem_filter.mp ha).2
      have hsub : Continuous (fun t : ℝ ↦ x a - t*y a) := by fun_prop
      have hadd : Continuous (fun t : ℝ ↦ x a + t*y a) := by fun_prop
      have hs := hsub.continuousAt (x := 0) |>.eventually (isOpen_Ioo.mem_nhds (by simpa using hxa))
      have ht := hadd.continuousAt (x := 0) |>.eventually (isOpen_Ioo.mem_nhds (by simpa using hxa))
      filter_upwards [hs, ht] with t ht₁ ht₂ using ⟨Ioo_subset_Icc_self ht₁, Ioo_subset_Icc_self ht₂⟩
    · exact Filter.Eventually.of_forall (fun _ ↦ by simp [y, ha, hbox])
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hev)
  let t := d / 2
  have ht : 0 < t := by dsimp only [t]; positivity
  have hdist : dist t 0 < d := by rw [Real.dist_0_eq_abs, abs_of_pos ht]; dsimp [t]; linarith
  specialize hd' hdist
  have hs : x - t • y ∈ K := by
    refine ⟨⟨fun a ↦ (hd' a).1.1, fun a ↦ (hd' a).1.2⟩, mem_iInter.mpr (fun b ↦ ?_)⟩
    change ∑ a, (x a - t * y a) * w a b = _
    simp_rw [sub_mul, mul_assoc t]
    rw [sum_sub_distrib, ← mul_sum, hg0, mul_zero, sub_zero, hmeas]
  have ha : x + t • y ∈ K := by
    refine ⟨⟨fun a ↦ (hd' a).2.1, fun a ↦ (hd' a).2.2⟩, mem_iInter.mpr (fun b ↦ ?_)⟩
    change ∑ a, (x a + t * y a) * w a b = _
    simp_rw [add_mul, mul_assoc t]
    rw [sum_add_distrib, ← mul_sum, hg0, mul_zero, add_zero, hmeas]
  have heq := hx.2 hs ha (mem_openSegment_sub_add x (t • y))
  have he : x z - t * g z = x z := by simpa [y,z.2] using congrFun heq z
  have : t * g z ≠ 0 := mul_ne_zero ht.ne' hz
  exact this (by linarith)

/-- Rounding down a basic feasible solution loses no more than one point per linear
measurement (and one for the cardinality measurement). -/
theorem near_quota_subset (w : B → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) :
    ∃ X : Finset A, p * (Fintype.card A : ℝ) ≤ X.card + Fintype.card B + 1 ∧
      ∀ i, ∑ a ∈ X, w i a ≤ p * ∑ a, w i a := by
  classical
  let W (a : A) : Option B → ℝ | none => 1 | some b => w b a
  obtain ⟨x, hx, hmeas, hnum⟩ := fractional_reduce W p hp
  let X := Finset.univ.filter (fun a ↦ x a = 1)
  let F := Finset.univ.filter (fun a ↦ x a ∈ Set.Ioo 0 1)
  have hsum : ∑ a, x a = p * Fintype.card A := by
    simpa [W,mul_comm] using hmeas none
  refine ⟨X, ?_, fun i ↦ ?_⟩
  · have hbound (a : A) : x a ≤ (if a ∈ X then (1:ℝ) else 0) + (if a ∈ F then 1 else 0) := by
      by_cases he : x a = 1
      · simp [he, X, F]
      by_cases ho : x a = 0
      · simp [ho, X,F]
      have hfa : a ∈ F := mem_filter.mpr ⟨mem_univ _, (hx a).1.lt_of_ne (Ne.symm ho), (hx a).2.lt_of_ne he⟩
      simp [hfa, X, he, (hx a).2]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ hbound a)
    rw [hsum, Finset.sum_add_distrib] at hh
    simp at hh
    have hnum' : F.card ≤ Fintype.card B + 1 := by simpa [F] using hnum
    have hnumR : (F.card : ℝ) ≤ Fintype.card B + 1 := by exact_mod_cast hnum'
    linarith
  · calc
      ∑ a ∈ X, w i a = ∑ a ∈ X, x a * w i a := Finset.sum_congr rfl (fun a ha ↦ by rw [(mem_filter.mp ha).2, one_mul])
      _ ≤ ∑ a, x a * w i a := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ ↦ mul_nonneg (hx a).1 (hw _ _))
      _ = _ := by simpa [W, Finset.mul_sum] using hmeas (some i)

end

/-- Given nonnegative integral incidence weights, choose a subset of approximately a `1/b`
fraction of the eligible set which uses at most `1/b` of each eligible weight total. -/
theorem quota_sample {V I : Type*} [Fintype I] (E : Finset V) (w : I → V → ℕ)
    (b : ℕ) (hb : 0 < b) :
    ∃ X : Finset V, X ⊆ E ∧ E.card ≤ b * (X.card + Fintype.card I + 1) ∧
      ∀ i, b * (∑ v ∈ X, w i v) ≤ ∑ v ∈ E, w i v := by
  classical
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hbR1 : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  obtain ⟨S, hS, hQ⟩ := near_quota_subset (fun i (v : E) ↦ (w i v.1 : ℝ))
      (fun _ _ ↦ by positivity) ((b:ℝ)⁻¹) ⟨inv_nonneg.mpr hbR.le, inv_le_one_of_one_le₀ hbR1⟩
  let f : E ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨S.map f, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hv
    exact v.property
  · rw [Fintype.card_coe] at hS
    rw [Finset.card_map]
    have h := mul_le_mul_of_nonneg_left hS hbR.le
    rw [← mul_assoc, mul_inv_cancel₀ hbR.ne', one_mul] at h
    exact_mod_cast h
  · intro i
    specialize hQ i
    rw [Finset.sum_map]
    have h := mul_le_mul_of_nonneg_left hQ hbR.le
    rw [← mul_assoc, mul_inv_cancel₀ hbR.ne', one_mul] at h
    have h' : b * (∑ v ∈ S, w i (f v)) ≤ ∑ v : E, w i v.1 := by exact_mod_cast h
    rwa [Finset.sum_coe_sort E (w i)] at h'

end Erdos184Aux
