import FormalConjecturesUtil

/-! Bilateral change from all successor clocks to a positive-density retained
    subset. `change_drift` is the quantitative input to the discrete ordinal
    disk telescope; its hypotheses need only pointwise Birkhoff on the original
    row, not an arclength suspension or a Kac moment theorem. -/
namespace Erdos101.ClockChange

open Filter
open scoped Classical
noncomputable section

/-- Uniform additive-constant form of a bilateral sublinear error. -/
def Sublinear (f : ℤ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, ∀ k : ℤ, f k ≤ B+δ*|(k:ℝ)|

/-- Direct adapter from the usual two-sided, outside-a-finite-window estimate. -/
lemma sublinear_of_tail {f : ℤ → ℝ}
    (h : ∀ δ > 0, ∃ N : ℕ, ∀ k : ℤ, (N:ℝ) ≤ |(k:ℝ)| → f k ≤ δ*|(k:ℝ)|) : Sublinear f := by
  intro δ hδ
  obtain ⟨N,hN⟩ := h δ hδ
  let B := ∑ i ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), |f i|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B,fun k => ?_⟩
  by_cases hk : (N:ℝ) ≤ |(k:ℝ)|
  · linarith [hN k hk]
  · obtain ⟨hl,hr⟩ := abs_lt.mp (lt_of_not_ge hk)
    have hm : k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ) := Finset.mem_Icc.mpr ⟨by exact_mod_cast hl.le,by exact_mod_cast hr.le⟩
    have h' : |f k| ≤ B := Finset.single_le_sum (fun i _ => abs_nonneg (f i)) hm
    linarith [le_abs_self (f k),mul_nonneg hδ.le (abs_nonneg (k:ℝ))]

/-- Exact signed count of marked times between zero and the given clock. -/
def count (H : Set ℤ) (t : ℤ) : ℤ :=
  (((Finset.Ico 0 t).filter (· ∈ H)).card:ℤ) - (((Finset.Ico t 0).filter (· ∈ H)).card:ℤ)

structure Enumeration (H : Set ℤ) where
  visit : ℤ → ℤ
  first : visit 0 = 0
  mono : StrictMono visit
  range_eq : Set.range visit = H

/-- A retained bilateral subsequence has a strictly increasing enumeration
    rooted at any retained site (here adjusted to clock zero). -/
theorem exists_enum {H : Set ℤ} (h0 : 0 ∈ H) (hi : ∀ t : ℤ, ∃ u ∈ H, t < u)
    (lo : ∀ t : ℤ, ∃ u ∈ H, u < t) : Nonempty (Enumeration H) := by
  classical
  let : Nonempty H := ⟨⟨0,h0⟩⟩
  let : NoMaxOrder H := ⟨fun a => by obtain ⟨u,hu,ha⟩ := hi a; exact ⟨⟨u,hu⟩,ha⟩⟩
  let : NoMinOrder H := ⟨fun a => by obtain ⟨u,hu,ha⟩ := lo a; exact ⟨⟨u,hu⟩,ha⟩⟩
  let := LinearLocallyFiniteOrder.succOrder H
  let := LinearLocallyFiniteOrder.predOrder H
  let ψ : H ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  let b := ψ ⟨0,h0⟩
  let f := fun k : ℤ => ((ψ.symm (k+b):H):ℤ)
  refine ⟨⟨f, ?_, ?_, ?_⟩⟩
  · simp [f,b]
  · intro i j hij; exact ψ.symm.strictMono (show i+b<j+b by omega)
  · ext z; constructor
    · rintro ⟨k,rfl⟩; exact (ψ.symm _).property
    · intro hz; refine ⟨(ψ ⟨z,hz⟩)-b,?_⟩; simp [f]

variable {H : Set ℤ} (V : Enumeration H)

lemma Enumeration.count_visit (k : ℤ) : count H (V.visit k) = k := by
  have himage (i j) : (Finset.Ico (V.visit i) (V.visit j)).filter (· ∈ H) = (Finset.Ico i j).image V.visit := by
    ext a; constructor
    · intro ha
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp ha
      have hr' : a ∈ Set.range V.visit := by rw [V.range_eq]; exact hr
      obtain ⟨t,rfl⟩ := hr'
      obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hm
      exact Finset.mem_image.mpr ⟨t,Finset.mem_Ico.mpr ⟨V.mono.le_iff_le.mp hl,V.mono.lt_iff_lt.mp hr⟩,rfl⟩
    · rintro ha
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha; obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨V.mono.monotone hl,V.mono hr⟩,V.range_eq.subset (Set.mem_range_self t)⟩
  have h₁ := himage 0 k; rw [V.first] at h₁
  have h₂ := himage k 0; rw [V.first] at h₂
  simp only [count, h₁,h₂,Finset.card_image_of_injective _ V.mono.injective,Int.card_Ico,sub_zero,zero_sub]
  omega

/-- Both one-sided unboundedness premises follow from positive bilateral rate:
    the signed integer count can't be bounded above or below. -/
theorem enum_of_positive {μ : ℝ} (hμ : 0 < μ) (h0 : 0 ∈ H)
    (hD : Sublinear (fun k => |(count H k:ℝ)-μ*k|)) : Nonempty (Enumeration H) := by
  have growing : ∀ b : ℝ, (∃ t : ℤ, b < (count H t:ℝ)) ∧ ∃ t : ℤ, (count H t:ℝ) < -b := by
    obtain ⟨B,hB⟩ := hD (μ/2) (by positivity)
    intro b
    obtain ⟨m,hm⟩ : ∃ m : ℕ, (2*(B+b))/μ < (m:ℝ) := exists_nat_gt _
    have hmul := (div_lt_iff₀ hμ).mp hm
    have hp := hB m; have hn := hB (-(m:ℤ)); push_cast at hp hn
    simp only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] at hp
    simp only [abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] at hn
    exact ⟨⟨m,by linarith [(abs_le.mp hp).1]⟩, ⟨-(m:ℤ),by linarith [(abs_le.mp hn).2]⟩⟩
  apply exists_enum h0
  · intro t; by_contra! h
    obtain ⟨k,hk⟩ := (growing (Finset.Icc 0 t).card).1
    have sub : (Finset.Ico 0 k).filter (· ∈ H) ⊆ Finset.Icc 0 t := by
      intro i hi; obtain ⟨hi,hhi⟩ := Finset.mem_filter.mp hi; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1,h _ hhi⟩
    have hc := Finset.card_le_card sub
    exact hk.not_ge (by exact_mod_cast (show count H k ≤ (Finset.Icc 0 t).card by unfold count; omega))
  · intro t; by_contra! h
    obtain ⟨k,hk⟩ := (growing (Finset.Icc t 0).card).2
    have sub : (Finset.Ico k 0).filter (· ∈ H) ⊆ Finset.Icc t 0 := by
      intro i hi; obtain ⟨hi,hhi⟩ := Finset.mem_filter.mp hi; exact Finset.mem_Icc.mpr ⟨h _ hhi,(Finset.mem_Ico.mp hi).2.le⟩
    have hc := Finset.card_le_card sub
    apply hk.not_ge; exact_mod_cast (show -((Finset.Icc t 0).card:ℤ) ≤ count H k by unfold count; omega)

/-- Sublinearity is stable under any clock change with a linear upper bound
    on clock magnitudes. -/
lemma Sublinear.comp_linear {f : ℤ → ℝ} (hf : Sublinear f) {v : ℤ → ℤ} {A C : ℝ}
    (hc : 0 < C) (hv : ∀ k : ℤ, |(v k:ℝ)| ≤ A+C*|(k:ℝ)|) : Sublinear (fun k => f (v k)) := by
  intro δ hδ
  obtain ⟨B,hB⟩ := hf (δ/C) (by positivity)
  refine ⟨B+δ/C*A,fun k => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hv k) (div_pos hδ hc).le
  have hid : δ/C * (A+C*|(k:ℝ)|) = δ/C*A+δ*|(k:ℝ)| := by field_simp
  rw [hid] at h; linarith [hB (v k)]

/-- Inverse-positive-density estimates in both clock directions. -/
lemma inverse_clock {μ : ℝ} (hμ : 0 < μ) (hD : Sublinear (fun k => |(count H k:ℝ)-μ*k|)) :
    (∃ A C : ℝ, 0 < C ∧ ∀ k : ℤ, |(V.visit k:ℝ)| ≤ A+C*|(k:ℝ)|) ∧
      Sublinear (fun k => |(V.visit k:ℝ)-(k:ℝ)/μ|) := by
  obtain ⟨B,hB⟩ := hD (μ/2) (by positivity)
  have hlin (k : ℤ) : |(V.visit k:ℝ)| ≤ 2*B/μ+(2/μ)*|(k:ℝ)| := by
    have h := hB (V.visit k); dsimp only at h; rw [V.count_visit] at h
    have htri := abs_sub_le (μ*(V.visit k:ℝ)) (k:ℝ) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_pos hμ,abs_sub_comm (μ * _)] at htri
    have hle : |(V.visit k:ℝ)| ≤ (2*B+2*|(k:ℝ)|)/μ := (le_div_iff₀ hμ).mpr (by nlinarith only [htri,h])
    convert hle using 1; ring
  have hC : 0 < 2/μ := by positivity
  refine ⟨⟨_,_,hC,hlin⟩,?_⟩
  have hcmp := hD.comp_linear hC hlin
  intro δ hδ
  obtain ⟨C,hv⟩ := hcmp (μ*δ) (by positivity)
  refine ⟨C/μ,fun k => ?_⟩
  have h := hv k; dsimp only at h; rw [V.count_visit] at h
  have hid : |(V.visit k:ℝ)-(k:ℝ)/μ| = |(k:ℝ)-μ*(V.visit k:ℝ)|/μ := by
    have alg : (V.visit k:ℝ)-(k:ℝ)/μ = -((k:ℝ)-μ*(V.visit k:ℝ))/μ := by field_simp; ring
    rw [alg, abs_div, abs_neg, abs_of_pos hμ]
  change |(V.visit k:ℝ)-(k:ℝ)/μ| ≤ _
  rw [hid,div_le_iff₀ hμ]
  refine h.trans_eq ?_; field_simp

/-- If the original row has displacement drift `w` and bilateral keep rate
    `μ>0`, the kept-node process has drift exactly `w/μ`. -/
theorem change_drift {μ : ℝ} (hμ : 0 < μ) (hD : Sublinear (fun k => |(count H k:ℝ)-μ*k|))
    (x : ℤ → ℂ) (p w : ℂ) (hx : Sublinear (fun k => ‖x k - (p+(k:ℂ)*w)‖)) :
    Sublinear (fun k => ‖x (V.visit k) - (p+(k:ℂ)*(w/(μ:ℂ)))‖) := by
  obtain ⟨⟨A,C,hC,hlin⟩,hinv⟩ := inverse_clock V hμ hD
  intro δ hδ
  obtain ⟨B,hB⟩ := (hx.comp_linear hC hlin) (δ/2) (by positivity)
  have hw : 0 < 2*(‖w‖+1) := by positivity
  obtain ⟨D,hE⟩ := hinv (δ/(2*(‖w‖+1))) (by positivity)
  refine ⟨B+D*‖w‖,fun k => ?_⟩
  have hid : p+(V.visit k:ℂ)*w-(p+(k:ℂ)*(w/(μ:ℂ))) = ((((V.visit k:ℝ)-(k:ℝ)/μ : ℝ):ℂ))*w := by
    push_cast; ring
  have hu := norm_add_le (x (V.visit k) - (p+(V.visit k:ℂ)*w)) (p+(V.visit k:ℂ)*w-(p+(k:ℂ)*(w/(μ:ℂ))))
  rw [sub_add_sub_cancel, hid,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hu
  have hv := mul_le_mul_of_nonneg_right (hE k) (norm_nonneg w)
  have hepsi : δ/(2*(‖w‖+1))*‖w‖ ≤ δ/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hw]; nlinarith
  have hb := mul_le_mul_of_nonneg_right hepsi (abs_nonneg (k:ℝ))
  nlinarith only [hB k,hu,hv,hb]

/-- The retained clock advances at least as far in original time. -/
lemma Enumeration.le_abs_visit (k : ℤ) : |(k:ℝ)| ≤ |(V.visit k:ℝ)| := by
  have upper (t : ℤ) : |count H t| ≤ |t| := by
    have h₁ := (Finset.Ico 0 t).card_filter_le (· ∈ H)
    have h₂ := (Finset.Ico t 0).card_filter_le (· ∈ H)
    simp only [Int.card_Ico,sub_zero,zero_sub] at h₁ h₂
    unfold count
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht,abs_le]; omega
    · rw [abs_of_nonpos (le_of_not_ge ht),abs_le]; omega
  have h := upper (V.visit k); rw [V.count_visit] at h; exact_mod_cast h

/-- Clock half-length `m`, including the root and both endpoints. -/
def box (m : ℕ) : Finset ℤ := Finset.Icc (-(m:ℤ)) (m:ℤ)

lemma mem_box {m : ℕ} {k : ℤ} : k ∈ box m ↔ |(k:ℝ)| ≤ m := by
  unfold box; rw [Finset.mem_Icc,abs_le]
  exact_mod_cast Iff.rfl

/-- A vanishing family of unary bad indicators in the original bilateral
    clock has vanishing normalized counts in the retained clock as well. -/
theorem change_leaf {μ : ℝ} (hμ : 0 < μ) (hD : Sublinear (fun k => |(count H k:ℝ)-μ*k|))
    (P : ℕ → ℤ → Prop)
    (hP : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ᶠ m : ℕ in atTop,
      (((box m).filter (P N)).card:ℝ) ≤ δ*m) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ᶠ m : ℕ in atTop,
      (((box m).filter (fun k => P N (V.visit k))).card:ℝ) ≤ δ*m := by
  obtain ⟨⟨A,C,hC,hlin⟩,_⟩ := inverse_clock V hμ hD
  let D := ⌈max A 0+C+1⌉₊
  have hD₁ : max A 0+C+1 ≤ (D:ℝ) := Nat.le_ceil _
  have hnonneg := le_max_right A (0:ℝ)
  have hDpos : (0:ℝ) < D := by linarith
  have hDnat : 1 ≤ D := (Nat.cast_pos.mp hDpos : 0 < D)
  intro δ hδ
  obtain ⟨N,hP'⟩ := hP (δ/D) (by positivity)
  obtain ⟨m₀,hm⟩ := hP'.exists_forall_of_atTop
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop m₀,eventually_ge_atTop 1] with m hm₀ hmpos
  have hcast : (1:ℝ) ≤ m := by exact_mod_cast hmpos
  have hbig := hm (D*m) (hm₀.trans (by simpa using Nat.mul_le_mul_right m hDnat))
  have hcmp : ((box m).filter (fun k => P N (V.visit k))).card ≤ ((box (D*m)).filter (P N)).card := by
    apply Finset.card_le_card_of_injOn V.visit _ V.mono.injective.injOn
    intro k hk; obtain ⟨hk,hkP⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_filter.mpr ⟨mem_box.mpr ?_,hkP⟩
    push_cast
    have hlow := mul_le_mul_of_nonneg_left (mem_box.mp hk) hC.le
    nlinarith only [hlin k,hlow,le_max_left A (0:ℝ),mul_le_mul_of_nonneg_right hD₁ (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left hcast hnonneg, hcast]
  push_cast at hbig
  refine (Nat.cast_le.mpr hcmp).trans (hbig.trans_eq ?_)
  field_simp

end
end Erdos101.ClockChange
