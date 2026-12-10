import Submission.E101.Model.NormalizeLine

/-! # Two fixed roles on positive root mass

Thin only for the finite calibration experiment. Its temporary drawing has
the same base law. An affine row with a nonzero entry has at most one zero. -/
namespace E101.Model.Normalize
open Process E101.Bundle Stationary MeasureTheory Finset Set Filter
open scoped Classical
noncomputable section

theorem three_nonzero {v f : Role → ℝ} (hv : Function.Injective v) {B A : ℝ}
    (aff : ∀ i, f i = B + A*v i) (nz : ∃ i, f i ≠ 0) : 3 ≤ (univ.filter fun i => f i ≠ 0).card := by
  have h : (univ.filter fun i => f i = 0).card ≤ 1 := by
    refine card_le_one_iff.mpr fun {i j} hi hj => ?_
    have ei := (mem_filter.mp hi).2; have ej := (mem_filter.mp hj).2
    by_contra ne
    have e : A*(v i-v j) = 0 := by linarith [aff i,aff j]
    have a := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (hv.ne ne))
    obtain ⟨k,hk⟩ := nz
    exact hk (by simpa [aff,a] using ei)
  have hh := card_filter_add_card_filter_not (s := (univ : Finset Role)) (fun i => f i = 0)
  change (univ.filter fun i => f i = 0).card + (univ.filter fun i => f i ≠ 0).card = 4 at hh
  omega

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ}
  {r : ℕ} {F : ProfileFrame Ω r} {c : Ω → Vec r}

/-- The drawing used for counting. Names need not have the same *first flag*
there as in the original drawing. `named` is about equality bits. -/
structure Bank (μ : Measure Ω) (gap : ℝ) (w : Ω → Flag → ℝ) where
  Y : Ω → Code
  drawing : IsDrawing μ gap Y
  i : Role
  j : Role
  ne : i ≠ j
  M : ℕ
  pos : 0 < M
  rows : ∀ᵐ z ∂μ, ∀ p, (Y z).live p = true → w z (p,i) ≠ 0 ∧ |w z (p,j)/w z (p,i)| ∈ Icc (1/(M:ℝ)) M
  named : ∀ᵐ z ∂μ, ∀ i j, (Y z).same i j = true → w z i = w z j

variable [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

theorem exists_bank (D : IsDrawing μ gap X) (hg : 0 < gap) (phys : F.Physical μ X) (hc : Measurable c)
    (nz : ∀ᵐ z ∂μ, c z ≠ 0) (inj : ∀ᵐ z ∂μ, Function.Injective (F.synth z)) (L : LineScale μ F c) :
    Nonempty (Bank μ gap (reading F c)) := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  let w := reading F c
  let E (p : Cell) (i j : Role) (M : ℕ) := {z | (X z).live p = true ∧ w z (p,i) ≠ 0 ∧
    |w z (p,j)/w z (p,i)| ∈ Icc (1/(M:ℝ)) M}
  have mw (i : Flag) : Measurable fun z => w z i := measurable_slot hc F _
  have mE p i j M : MeasurableSet (E p i j M) :=
    (measurableSet_eq_fun ((Code.continuous_live p).measurable.comp D.measurable) measurable_const).inter
      ((measurableSet_eq_fun (mw _) measurable_const).compl.inter (measurableSet_Icc.preimage ((mw _).div (mw _)).abs))
  have sl := L.slopes D phys hc
  have move : ∀ᵐ z ∂μ, ∀ g p i j M, g +ᵥ z ∈ E p i j M ↔ z ∈ E (g+p) i j M := by
    filter_upwards [ae_all_iff.mpr D.equivariant,L.read_shift sl] with z hx hs g p i j M
    have h k : w z (g+p,k) = L.mult g z * w (g +ᵥ z) (p,k) := (hs g (p,k)).symm
    simp only [E,mem_ofPred_eq,hx,Code.shift_live,h,mul_div_mul_left _ _ (L.nz g z),ne_eq,mul_eq_zero,L.nz g z,false_or]
  have someRow : ∀ᵐ z ∂μ, ∃ p i j M, i ≠ j ∧ 0 < M ∧ z ∈ E p i j M := by
    filter_upwards [D.valid,phys.compatible,phys.padded,sl,inj,nz] with z v ha hp hs hi hz
    have hn : F.synth z (c z) ≠ 0 := fun e => hz (hi (e.trans (map_zero (F.synth z)).symm))
    obtain ⟨⟨⟨p,k⟩,d⟩,hd⟩ := Function.ne_iff.mp hn
    have hl : (X z).live p = true := Bool.eq_true_of_not_eq_false fun e => hd (hp _ _ e d)
    have hk : w z (p,k) ≠ 0 := by fin_cases d <;> first | exact hd | exact (hd (hs _)).elim
    obtain ⟨B,A,aff⟩ := ha (c z) p hl
    have aff' (k : Role) : w z (p,k) = B + A*(X z).vel (p,k) := by simpa only [hs,mul_zero,add_zero] using aff k
    have card := three_nonzero (v := fun i => (X z).vel (p,i)) (fun i j e => v.role_of_vel_eq hg hl hl e) aff' ⟨k,hk⟩
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) card)
    have h₁ := (mem_filter.mp hi).2; have h₂ := (mem_filter.mp hj).2
    let t := |w z (p,j)/w z (p,i)|
    have ht : 0 < t := abs_pos.mpr (div_ne_zero h₂ h₁)
    obtain ⟨M,hM⟩ := exists_nat_gt (max (1/t) t)
    have mpos := ht.trans ((le_max_right ..).trans_lt hM)
    have hm : 0 < M := by exact_mod_cast mpos
    refine ⟨p,i,j,M,ne,hm,hl,h₁,(div_le_iff₀ mpos).mpr ?_,((le_max_right ..).trans_lt hM).le⟩
    linarith [(div_lt_iff₀ ht).mp ((le_max_left ..).trans_lt hM)]
  obtain ⟨i,j,M,ne,hm,mass⟩ : ∃ i j M, i ≠ j ∧ 0 < M ∧ μ (E 0 i j M) ≠ 0 := by
    by_contra! no
    have null (p : Cell) (i j : Role) (M : ℕ) : ∀ᵐ z ∂μ, i ≠ j → 0 < M → z ∉ E p i j M := by
      by_cases ok : i ≠ j ∧ 0 < M
      · have h := (measurePreserving_vadd p μ).quasiMeasurePreserving.ae
            (measure_eq_zero_iff_ae_notMem.mp (no i j M ok.1 ok.2))
        filter_upwards [h,move] with z hz he _ _
        exact fun e => hz ((he p 0 i j M).mpr (by simpa only [add_zero] using e))
      · exact .of_forall fun _ h₁ h₂ => (ok ⟨h₁,h₂⟩).elim
    obtain ⟨z,⟨p,i,j,M,ne,hM,he⟩,h⟩ := (someRow.and (ae_all_iff.mpr fun p => ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun j => ae_all_iff.mpr (null p i j))).exists
    exact h p i j M ne hM he
  let b (z : Ω) (p : Cell) : Bool := decide (z ∈ E p i j M)
  have mb : Measurable b := measurable_pi_lambda _ fun p => Measurable.ite (mE p i j M) measurable_const measurable_const
  have be (g : Cell) : ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z) := move.mono fun z he => funext fun p => by
    simp only [b,Keep.shift_apply,he]
  have score : (fun z => Keep.score (b z)) = (E 0 i j M).indicator (fun _ => (1:ℝ)) := by
    funext z; by_cases e : z ∈ E 0 i j M <;> simp [Keep.score,b,e]
  have active : 0 < ∫ z, Keep.score (b z) ∂μ := by
    rw [score,integral_indicator (mE ..),setIntegral_const,smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos mass (measure_ne_top μ _)
  refine ⟨⟨_,D.mask mb be (.of_forall fun z p h => (of_decide_eq_true h : z ∈ E p i j M).1) active,
    i,j,ne,M,hm,.of_forall fun z p h => (of_decide_eq_true (Code.mask_live_iff.mp h).1 : z ∈ E p i j M).2,?_⟩⟩
  filter_upwards [phys.named] with z hn a d e
  exact hn (c z) a d (Bool.and_eq_true_iff.mp e).2 0

end
end E101.Model.Normalize
