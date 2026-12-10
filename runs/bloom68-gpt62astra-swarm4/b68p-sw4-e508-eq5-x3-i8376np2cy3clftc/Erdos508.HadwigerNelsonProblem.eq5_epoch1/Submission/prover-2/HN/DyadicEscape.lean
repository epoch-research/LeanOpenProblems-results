import Mathlib

/-! A digit-free proof of the denominator-rate lemma. Here `UnitAddCircle` is ℝ/ℤ
with its quotient norm. No quantitative Weyl theorem is used. -/
namespace HNAudit
open Set Filter
open scoped Topology

private lemma shortestRep (b : UnitAddCircle) : ∃ a : ℝ, (a : UnitAddCircle) = b ∧ |a| = ‖b‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective b
  refine ⟨x-round x, ?_, UnitAddCircle.norm_eq.symm⟩
  rw [AddCircle.coe_sub]
  have h : ((↑(round x):ℝ) : UnitAddCircle)=0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨round x,by simp [zsmul_eq_mul]⟩
  rw [h,sub_zero]

/-- For any coherent dyadic sequence of phases, failure of a real lift forces the
scaled distance to the nearest integer to go to infinity at every level, not merely
along a selected subsequence. -/
theorem dyadic_escape (β : ℕ → UnitAddCircle) (coh : ∀ n, 2 • β (n+1) = β n)
    (noLift : ¬∃ c : ℝ, ∀ n : ℕ, (↑(c / 2^n) : UnitAddCircle) = β n) :
    Tendsto (fun n : ℕ => (2:ℝ)^n * ‖β n‖) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  by_contra! h
  obtain ⟨K,hK⟩ := h
  let C (n:ℕ) : Set ℝ := {c | ((c/2^n : ℝ) : UnitAddCircle)=β n}
  have hsub : ∀ n, C (n+1) ⊆ C n := by
    intro n c hc
    change (↑(c/2^n) : UnitAddCircle)=β n
    change (↑(c/2^(n+1)) : UnitAddCircle)=β (n+1) at hc
    rw [← coh n, ← hc, ← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul, Nat.cast_ofNat,pow_succ]; field_simp
  have hcl (n : ℕ) : IsClosed (C n) :=
    isClosed_eq ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.div_const _)) continuous_const
  let S := fun n => Icc (-K) K ∩ C n
  have hn (n : ℕ) : (S n).Nonempty := by
    obtain ⟨m,hm,hb⟩ := hK n
    obtain ⟨a,ha,hab⟩ := shortestRep (β m)
    refine ⟨2^m*a,?_, (antitone_nat_of_succ_le hsub hm) ?_⟩
    · apply abs_le.mp
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^m),hab]
      exact hb.le
    · change (↑(((2:ℝ)^m*a)/2^m) : UnitAddCircle) = β m
      simpa using ha
  have hcompact : IsCompact (S 0) := isCompact_Icc.inter_right (hcl 0)
  obtain ⟨c,hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n => inter_subset_inter_right _ (hsub n)) hn hcompact (fun n => isClosed_Icc.inter (hcl n))
  exact noLift ⟨c,fun n => (mem_iInter.mp hc n).2⟩

/-- On ANY additive character in characteristic zero the phase field used above really is coherent. -/
theorem character_dyadic_escape {K : Type*} [Field K] [CharZero K]
    (χ : K →+ UnitAddCircle) (b : K)
    (h : ¬∃ c : ℝ, ∀ n : ℕ, ((c / 2^n : ℝ) : UnitAddCircle)=χ (b/2^n)) :
    Tendsto (fun n : ℕ => (2:ℝ)^n * ‖χ (b/2^n)‖) atTop atTop := by
  apply dyadic_escape (fun n => χ (b/2^n)) _ h
  intro n
  rw [← map_nsmul]; congr 1
  rw [nsmul_eq_mul, Nat.cast_ofNat,pow_succ]; field_simp

/-- The good-real-lift locus is an actual additive subgroup, before conditioning on its law. -/
def dyadicLiftSubgroup {K : Type*} [Field K] (χ : K →+ UnitAddCircle) : AddSubgroup K where
  carrier := {b | ∃ c : ℝ, ∀ n : ℕ, ((c/2^n:ℝ) : UnitAddCircle)=χ (b/2^n)}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro b d ⟨c,hc⟩ ⟨e,he⟩
    exact ⟨c+e,fun n => by rw [add_div,add_div,map_add,AddCircle.coe_add,hc,he]⟩
  neg_mem' := by
    rintro b ⟨c,hc⟩
    exact ⟨-c,fun n => by rw [neg_div,neg_div,map_neg,AddCircle.coe_neg,hc]⟩

/-- This characterization makes the subgroup membership event measurable without
measurable selection of a real lift or a p-adic disintegration. -/
theorem mem_dyadicLiftSubgroup_iff {K : Type*} [Field K] [CharZero K]
    (χ : K →+ UnitAddCircle) (b : K) : b ∈ dyadicLiftSubgroup χ ↔
    ∃ B : ℕ, ∀ n : ℕ, (2:ℝ)^n * ‖χ (b/2^n)‖ ≤ B := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨B,hB⟩ := exists_nat_ge ‖c‖
    refine ⟨B,fun n => ?_⟩
    rw [←hc n]
    calc (2:ℝ)^n * ‖(↑(c/2^n) : UnitAddCircle)‖ ≤ 2^n * ‖c/2^n‖ :=
            mul_le_mul_of_nonneg_left QuotientAddGroup.norm_mk_le_norm (by positivity)
         _ = ‖c‖ := by simp [norm_div,norm_pow]; field_simp
         _ ≤ B := hB
  · rintro ⟨B,hB⟩
    by_contra h
    obtain ⟨n,hn⟩ := tendsto_atTop_atTop.mp (character_dyadic_escape χ b h) ((B:ℝ)+1)
    linarith [hn n le_rfl,hB n]

theorem measurableSet_mem_dyadicLiftSubgroup {K Ω : Type*} [Field K] [CharZero K] [MeasurableSpace Ω]
    (χ : Ω → K →+ UnitAddCircle) (hm : ∀ x, Measurable (fun w => χ w x)) (b:K) :
    MeasurableSet {w | b ∈ dyadicLiftSubgroup (χ w)} := by
  simp_rw [mem_dyadicLiftSubgroup_iff,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion (fun B => MeasurableSet.iInter (fun n =>
    measurableSet_le (measurable_const.mul (hm _).norm) measurable_const))

/-- In particular this is the denominator rate at grid length `2^m`, degree `d`,
and any fixed positive integer `q`: the integer multiple is *inside* the phase. -/
theorem dyadic_degree_rate {K : Type*} [Field K] [CharZero K] (χ : K →+ UnitAddCircle)
    (hzero : dyadicLiftSubgroup χ = ⊥) (b:K) (hb : b ≠ 0) (q d : ℕ) (hq : 0<q) (hd : 0<d) :
    Tendsto (fun m : ℕ => ((2:ℝ)^m)^d * ‖q • χ (b/((2:K)^m)^d)‖) atTop atTop := by
  have hn : ¬(q:K)*b∈dyadicLiftSubgroup χ := by
    rw [hzero,AddSubgroup.mem_bot]
    exact mul_ne_zero (by exact_mod_cast hq.ne') hb
  have hf := character_dyadic_escape χ ((q:K)*b) hn
  have hg : Tendsto (fun m : ℕ => m*d) atTop atTop := tendsto_atTop_atTop.mpr
    (fun M => ⟨M,fun n hn => hn.trans (Nat.le_mul_of_pos_right _ hd)⟩)
  simpa only [Function.comp_def,pow_mul,←map_nsmul,nsmul_eq_mul,mul_div_assoc] using hf.comp hg

private lemma chord_bound (b : UnitAddCircle) :
    4*‖b‖ ≤ ‖(AddCircle.toCircle b : ℂ) - 1‖ := by
  obtain ⟨a,ha,hn⟩ := shortestRep b
  have hhalf : |a| ≤ 1/2 := hn.trans_le (by simpa using AddCircle.norm_le_half_period 1 (x:=b) one_ne_zero)
  rw [←ha, AddCircle.toCircle_apply_mk,Circle.coe_exp,mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one,div_one, show 2*Real.pi*a/2=Real.pi*a by ring,
    Real.norm_eq_abs,abs_mul,abs_two,ha,←hn]
  have hs := Real.mul_abs_le_abs_sin (x:=Real.pi*a) (by rw [abs_mul,abs_of_pos Real.pi_pos]; nlinarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le])
  rw [abs_mul,abs_of_pos Real.pi_pos,←mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  linarith

/-- Vanishing of the actual normalized length-2^m linear exponential sum, including
arbitrarily slow escape of the rescaled denominator. -/
theorem dyadic_geometric_mean_zero (β : ℕ → UnitAddCircle)
    (he : Tendsto (fun m:ℕ => (2:ℝ)^m * ‖β m‖) atTop atTop) :
    Tendsto (fun m:ℕ => (∑ r ∈ Finset.range (2^m), (AddCircle.toCircle (β m):ℂ)^r) / (2:ℂ)^m)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (he.const_div_atTop 2)
  filter_upwards [tendsto_atTop.mp he 1] with m hm
  let z : ℂ := AddCircle.toCircle (β m)
  have hz : ‖z‖=1 := Circle.norm_coe _
  have hb : 0 < ‖β m‖ := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ)≤2^m) h]
  have hh : ‖β m‖ ≤ ‖z-1‖ := by linarith [chord_bound (β m)]
  have hz1 : z ≠ 1 := by intro e; simp [e] at hh; simp [hh] at hb
  change ‖(∑ r ∈ Finset.range (2^m), z^r) / (2:ℂ)^m‖ ≤ _
  rw [geom_sum_eq hz1,norm_div,norm_div,norm_pow,Complex.norm_ofNat]
  have hnum : ‖z^(2^m:ℕ)-1‖ ≤ 2 := by simpa [hz,one_add_one_eq_two] using norm_sub_le (z^(2^m:ℕ)) 1
  rw [div_div,div_le_div_iff₀ (by positivity [hb.trans_le hh]) (by positivity)]
  calc ‖z ^ 2 ^ m - 1‖ * (2 ^ m * ‖β m‖) ≤ 2 * (2 ^ m * ‖β m‖) := by gcongr
       _ ≤ 2*(‖z-1‖ * 2^m) := by rw [mul_comm ‖z-1‖]; gcongr

end HNAudit
