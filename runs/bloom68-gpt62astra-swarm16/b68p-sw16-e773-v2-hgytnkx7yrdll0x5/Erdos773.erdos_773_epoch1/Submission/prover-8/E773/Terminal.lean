import Submission.E773.Base

/-! # Terminal reduction for Erdős 773

This file proves a conditional implication, NOT the required analytic lower bound. On any
cofinal family of cutoffs, a positive chart result for all near-full indicators contradicts
the assertion in the problem. We select *actual* maximizers from `Finset.maxSidonSubsetCard`
and include both signs, exactly as required for the signed four-form chart.
-/
noncomputable section
namespace E773.Terminal
open Finset Filter

/-- The exact proposition in the problem, without importing its declaration. -/
abbrev Target : Prop := ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (N : ℝ) ^ (1 - ε) ≤ ((image (fun n : ℕ => n ^ 2) (Icc 1 N)).maxSidonSubsetCard : ℝ)

abbrev squares (N : ℕ) := (Icc 1 N).image fun n : ℕ => n^2

/-- A maximizing set of *roots* exists also at height zero. -/
theorem exists_root_max (N : ℕ) : ∃ R : Finset ℕ, R ⊆ Icc 1 N ∧
    IsSidon ((R.image fun n => n^2 : Finset ℕ) : Set ℕ) ∧ R.card = (squares N).maxSidonSubsetCard := by
  classical
  let S := squares N
  let C : Finset (Finset ℕ) := S.powerset.filter (fun D : Finset ℕ => IsSidon (D : Set ℕ))
  have hempty : IsSidon ((∅ : Finset ℕ) : Set ℕ) := by simp [IsSidon]
  have hC : C.Nonempty := ⟨∅, mem_filter.mpr ⟨by simp, hempty⟩⟩
  obtain ⟨D,hD,heq⟩ := Finset.exists_mem_eq_sup C hC Finset.card
  obtain ⟨hsub,hsid⟩ := mem_filter.mp hD
  have hsub' : D ⊆ S := mem_powerset.mp hsub
  let R := (Icc 1 N).filter fun n : ℕ => n^2 ∈ D
  have him : (R.image fun n => n^2) = D := by
    ext n; constructor
    · intro hn; obtain ⟨x,hx,rfl⟩ := mem_image.mp hn; exact (mem_filter.mp hx).2
    · intro hn; obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub' hn)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hn⟩,rfl⟩
  refine ⟨R,filter_subset _ _,him ▸ hsid,?_⟩
  change R.card = C.sup Finset.card
  rw [heq, ← him, Finset.card_image_of_injective _ (Nat.pow_left_injective (by decide : 2 ≠ 0))]

/-- The extremizing positive roots for the signed chart. -/
def optRoot (Y : ℕ) : Finset ℕ := (exists_root_max (rootN Y)).choose

theorem optRoot_sub (Y : ℕ) : optRoot Y ⊆ Icc 1 (rootN Y) := (exists_root_max (rootN Y)).choose_spec.1

theorem optRoot_sidon (Y : ℕ) : IsSidon (((optRoot Y).image fun n => n^2 : Finset ℕ) : Set ℕ) :=
  (exists_root_max (rootN Y)).choose_spec.2.1

theorem optRoot_card (Y : ℕ) : (optRoot Y).card = (squares (rootN Y)).maxSidonSubsetCard :=
  (exists_root_max (rootN Y)).choose_spec.2.2

def signed (R : Finset ℕ) : Finset ℤ := (R.image (fun n : ℕ => (n : ℤ))) ∪ (R.image fun n : ℕ => -(n : ℤ))

@[simp] theorem mem_signed {R : Finset ℕ} {z : ℤ} : z ∈ signed R ↔ z.natAbs ∈ R := by
  constructor
  · intro h; rcases mem_union.mp h with h|h <;> obtain ⟨n,hn,rfl⟩ := mem_image.mp h <;> simpa using hn
  · intro h; cases z with
    | ofNat n => exact mem_union.mpr (Or.inl (mem_image.mpr ⟨n,h,rfl⟩))
    | negSucc n => exact mem_union.mpr (Or.inr (mem_image.mpr ⟨n+1,h,rfl⟩))

theorem signed_card {R : Finset ℕ} (h : 0 ∉ R) : (signed R).card = 2*R.card := by
  unfold signed
  have hd : Disjoint (R.image fun n : ℕ => (n:ℤ)) (R.image fun n : ℕ => -(n:ℤ)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'; obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨m,hm,he⟩ := mem_image.mp hz'; have : n=0 := by omega
    exact h (this ▸ hn)
  have hf : Function.Injective (fun n : ℕ => -(n:ℤ)) := (neg_injective.comp (Nat.cast_injective (R:=ℤ)))
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_image_of_injective _ hf]
  omega

theorem signed_subset {R : Finset ℕ} {Y : ℕ} (h : R ⊆ Icc 1 (rootN Y)) : signed R ⊆ rootBox Y := by
  intro z hz; have hc := mem_Icc.mp (h (mem_signed.mp hz)); simp only [rootBox,intBox,mem_erase,mem_Icc]; omega

/-- ± indicator, zero off the finite set. -/
def indicator (R : Finset ℕ) : Wave := fun z => if z ∈ signed R then 1 else 0

abbrev optWave (Y : ℕ) : Wave := indicator (optRoot Y)

theorem indicator_supported {R : Finset ℕ} {Y : ℕ} (h : R ⊆ Icc 1 (rootN Y)) : Supported Y (indicator R) :=
  fun _z hz => if_neg fun hh => hz (signed_subset h hh)

theorem indicator_unit (R : Finset ℕ) : UnitBound (indicator R) := by
  intro z; unfold indicator; split <;> simp

theorem indicator_real (R : Finset ℕ) (z : ℤ) : ((indicator R z).im = 0) ∧
    0 ≤ (indicator R z).re ∧ (indicator R z).re ≤ 1 := by
  unfold indicator; split <;> simp

theorem indicator_mean {R : Finset ℕ} {Y : ℕ} (h : R ⊆ Icc 1 (rootN Y)) :
    mean Y (indicator R) = ((2*(R.card : ℝ) / (rootN Y : ℝ) : ℝ) : ℂ) := by
  have hh := signed_subset h
  have hf : (rootBox Y).filter (fun z => z ∈ signed R) = signed R := by
    ext x; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨hh hx,hx⟩⟩
  have h0 : 0 ∉ R := fun hz => by have hc := mem_Icc.mp (h hz); omega
  unfold mean indicator
  rw [Finset.sum_boole,hf,signed_card h0]; push_cast; rfl

theorem indicator_mass {R : Finset ℕ} {Y : ℕ} (h : R ⊆ Icc 1 (rootN Y)) :
    massSq Y (indicator R) = 2*(R.card : ℝ) / (rootN Y : ℝ) := by
  have hpoint (z : ℤ) : ‖indicator R z‖^2 = if z ∈ signed R then (1 : ℝ) else 0 := by
    unfold indicator; split <;> simp
  have hh := signed_subset h
  have hf : (rootBox Y).filter (fun z => z ∈ signed R) = signed R := by
    ext x; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨hh hx,hx⟩⟩
  have h0 : 0 ∉ R := fun hz => by have hc := mem_Icc.mp (h hz); omega
  unfold massSq; simp_rw [hpoint]; rw [Finset.sum_boole,hf,signed_card h0]; push_cast; rfl

theorem indicator_star_zero {R : Finset ℕ} (h : IsSidon ((R.image fun n => n^2 : Finset ℕ) : Set ℕ))
    (a b c d : ℤ) (he : a^2+d^2=b^2+c^2) :
    starTerm a b c d (indicator R) (indicator R) (indicator R) (indicator R) = 0 := by
  classical
  unfold starTerm
  split
  · rename_i hc
    by_cases ha : a ∈ signed R <;> by_cases hb : b ∈ signed R <;>
      by_cases hh : c ∈ signed R <;> by_cases hd : d ∈ signed R <;>
      simp only [indicator,ha,hb,hh,hd,if_false,if_true,mul_zero,mul_one]
    exfalso
    have hs {x : ℤ} (hx : x ∈ signed R) : x.natAbs ^ 2 ∈ R.image (fun n => n^2) :=
      mem_image_of_mem _ (mem_signed.mp hx)
    have hc' : (a.natAbs)^2+d.natAbs^2=b.natAbs^2+c.natAbs^2 := by
      exact_mod_cast (show (a.natAbs:ℤ)^2+(d.natAbs:ℤ)^2=(b.natAbs:ℤ)^2+(c.natAbs:ℤ)^2 by
        simpa only [Int.natAbs_pow_two] using he)
    obtain ⟨_,_,_,_,hab,hac,_⟩ := hc
    rcases h _ (hs ha) _ (hs hb) _ (hs hd) _ (hs hh) hc' with h|h
    · exact hab (Nat.pow_left_injective (by decide : 2 ≠ 0) h.1)
    · exact hac (Nat.pow_left_injective (by decide : 2 ≠ 0) h.1)
  · rfl

theorem indicator_trade_zero {R : Finset ℕ} (h : IsSidon ((R.image fun n => n^2 : Finset ℕ) : Set ℕ)) (Y : ℕ) :
    tradeForm Y (indicator R) (indicator R) (indicator R) (indicator R) = 0 := by
  simp [tradeForm,axis,fun m n x y => indicator_star_zero h _ _ _ _ (norm_id m n x y)]

theorem optWave_trade_zero (Y : ℕ) : tradeForm Y (optWave Y) (optWave Y) (optWave Y) (optWave Y) = 0 :=
  indicator_trade_zero (optRoot_sidon Y) Y

theorem optWave_mean (Y : ℕ) : (mean Y (optWave Y)).re =
    2*((squares (rootN Y)).maxSidonSubsetCard:ℝ)/(rootN Y:ℝ) := by
  rw [indicator_mean (optRoot_sub Y), Complex.ofReal_re, optRoot_card]

theorem optWave_supported (Y : ℕ) : Supported Y (optWave Y) := indicator_supported (optRoot_sub Y)

theorem optWave_unit (Y : ℕ) : UnitBound (optWave Y) := indicator_unit _

theorem optWave_real (Y : ℕ) (z : ℤ) : (optWave Y z).im = 0 ∧
    0 ≤ (optWave Y z).re ∧ (optWave Y z).re ≤ 1 := indicator_real _ _

theorem optWave_even (Y : ℕ) (z : ℤ) : optWave Y (-z) = optWave Y z := by simp [optWave,indicator]

theorem optWave_mass (Y : ℕ) : massSq Y (optWave Y) = (mean Y (optWave Y)).re := by
  rw [indicator_mass (optRoot_sub Y),optWave_mean,optRoot_card]

theorem optWave_mass_le (Y : ℕ) : massSq Y (optWave Y) ≤ 2 := by
  rw [indicator_mass (optRoot_sub Y)]
  have hc : (optRoot Y).card ≤ rootN Y := by simpa [Nat.card_Icc] using card_le_card (optRoot_sub Y)
  by_cases h : rootN Y = 0
  · simp [h]
  · have hp : 0 < (rootN Y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num))

theorem rootN_tendsto : Tendsto rootN atTop atTop := by
  refine tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun y h => h.trans ?_
  exact Nat.le_pow (by decide : 0<100)

/-- Near-full normalized mean in Y units, on ALL sufficiently large Y for each fixed exponent. -/
theorem optWave_nearfull (h : Target) (e : ℝ) (he : 0<e) :
    ∀ᶠ Y : ℕ in atTop, (Y:ℝ)^(-e) ≤ (mean Y (optWave Y)).re := by
  have hev := rootN_tendsto.eventually (h (e/100) (by positivity))
  filter_upwards [eventually_ge_atTop (1:ℕ),hev] with Y hY hcard
  have hY0 : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hN : (0:ℝ)<rootN Y := by unfold rootN; positivity
  change (rootN Y:ℝ)^(1-e/100) ≤ ((squares (rootN Y)).maxSidonSubsetCard:ℝ) at hcard
  rw [optWave_mean, le_div_iff₀ hN]
  have hy : (Y:ℝ)^(-e) = (rootN Y:ℝ)^(-e/100) := by
    simp only [rootN,Nat.cast_pow]; rw [← Real.rpow_natCast (Y:ℝ) 100,← Real.rpow_mul hY0.le]; congr 1; ring
  rw [hy, ← Real.rpow_add_one hN.ne', show -e / 100 + 1 = 1 - e / 100 by ring]
  exact hcard.trans (by linarith [Nat.cast_nonneg ((squares (rootN Y)).maxSidonSubsetCard) (α := ℝ)])

/-- End-use at any cofinal family of analytic heights (even a sparse subsequence).
Only a *single* nonzero clean weighted count is needed under the near-full premises. -/
theorem not_target_of_chart {ι : Type*} {l : Filter ι} {Y : ι → ℕ} (hY : Tendsto Y l atTop)
    (hchart : ∀ f : ι → Wave, (∀ i, Supported (Y i) (f i)) → (∀ i, UnitBound (f i)) →
      (∀ i z, ((f i z).im = 0 ∧ 0 ≤ (f i z).re ∧ (f i z).re ≤ 1)) →
      (∀ e : ℝ, 0<e → ∀ᶠ i in l, (Y i:ℝ)^(-e) ≤ (mean (Y i) (f i)).re) →
      ∃ i, tradeForm (Y i) (f i) (f i) (f i) (f i) ≠ 0) : ¬ Target := by
  intro h
  obtain ⟨i,hi⟩ := hchart (fun i => optWave (Y i)) (fun i => indicator_supported (optRoot_sub _))
    (fun i => indicator_unit _) (fun i z => indicator_real _ _) (fun e he => hY.eventually (optWave_nearfull h e he))
  exact hi (optWave_trade_zero _)

/-- A density threshold (or power saving) only on cofinally many heights suffices. -/
theorem not_target_of_threshold {ι : Type*} {l : Filter ι} [l.NeBot] {Y : ι → ℕ}
    (hY : Tendsto Y l atTop) {e : ℝ} (he : 0 < e)
    (hforce : ∀ᶠ i in l, (Y i : ℝ)^(-e) ≤ (mean (Y i) (optWave (Y i))).re →
      tradeForm (Y i) (optWave (Y i)) (optWave (Y i)) (optWave (Y i)) (optWave (Y i)) ≠ 0) :
    ¬ Target := by
  intro h
  obtain ⟨i,hf,hi⟩ := (hforce.and (hY.eventually (optWave_nearfull h e he))).exists
  exact hf hi (optWave_trade_zero (Y i))

/-- Direct scalar specialization of the claimed analytic quartic lower bound. The estimate
is an explicit hypothesis and this theorem has no dependency on its still separate proof. -/
theorem not_target_of_quartic {ι : Type*} {l : Filter ι} [l.NeBot] {Y : ι → ℕ}
    (hY : Tendsto Y l atTop) {c C ν : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hlower : ∀ᶠ i in l, c*((mean (Y i) (optWave (Y i))).re)^4 - C*(Y i:ℝ)^(-ν) ≤
      (tradeForm (Y i) (optWave (Y i)) (optWave (Y i)) (optWave (Y i)) (optWave (Y i))).re) : ¬ Target := by
  apply not_target_of_threshold hY (show 0 < ν / 8 by positivity)
  have ht := ((tendsto_rpow_atTop (show 0 < ν / 2 by positivity)).comp
    (tendsto_natCast_atTop_atTop.comp hY)).eventually_gt_atTop (C/c)
  filter_upwards [hY.eventually (eventually_ge_atTop (1:ℕ)),ht,hlower] with i hi hv hl hden hz
  have hp : 0 < (Y i : ℝ) := by exact_mod_cast (show 0<Y i by omega)
  change C/c < (Y i:ℝ)^(ν/2) at hv
  rw [hz,Complex.zero_re] at hl
  have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hden 4
  have heq : ((Y i:ℝ)^(-(ν/8)))^4 = (Y i:ℝ)^(-ν/2) := by
    rw [← Real.rpow_mul_natCast hp.le]; congr 1; push_cast; ring
  rw [heq] at h4
  have hpow : (Y i:ℝ)^(-ν/2) = (Y i:ℝ)^(ν/2) * (Y i:ℝ)^(-ν) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  rw [hpow] at h4
  have hmain := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hv) (Real.rpow_pos_of_pos hp (-ν))
  nlinarith [mul_le_mul_of_nonneg_left h4 hc.le]

end E773.Terminal
#print axioms E773.Terminal.exists_root_max
#print axioms E773.Terminal.optWave_trade_zero
#print axioms E773.Terminal.indicator_mass
#print axioms E773.Terminal.optWave_nearfull
#print axioms E773.Terminal.not_target_of_chart

#print axioms E773.Terminal.not_target_of_quartic
