import Submission.Radial.Basic

/-!
# An invariant extension of interval length

Work on the space of all functions bounded in absolute value by an integrable function.
Declare a function positive for the extension problem if some nonempty finite sum of its
translates dominates an integrable minorant of nonnegative integral. Such sums commute, so
two witnesses can be composed to certify positivity of a sum. The M. Riesz extension theorem
then extends the integral to a linear functional positive on this cone.

For a translation difference, summing along an arithmetic progression leaves just two
endpoints. The integral cost of bounding those endpoints is independent of the size of the
progression; hence the extension must vanish on translation differences.
-/

namespace Erdos508.Radial

open MeasureTheory Set

noncomputable section

private abbrev RF := ℝ → ℝ

private def tr (a : ℝ) : RF →ₗ[ℝ] RF where
  toFun f x := f (x + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A nonempty finite sum of translations. Composition permits taking common further sums. -/
private inductive Batch where
  | shift (z : ℝ)
  | plus (a b : Batch)
  | comp (a b : Batch)

private def Batch.op : Batch → RF →ₗ[ℝ] RF
  | .shift z => tr z
  | .plus a b => a.op + b.op
  | .comp a b => a.op.comp b.op

private def Batch.weight : Batch → ℝ
  | .shift _ => 1
  | .plus a b => a.weight + b.weight
  | .comp a b => a.weight * b.weight

private theorem Batch.weight_pos (a : Batch) : 0 < a.weight := by
  induction a with
  | shift => exact zero_lt_one
  | plus a b ha hb => exact add_pos ha hb
  | comp a b ha hb => exact mul_pos ha hb

private theorem Batch.mono (a : Batch) : Monotone a.op := by
  induction a with
  | shift z => exact fun _ _ h x => h (x + z)
  | plus a b ha hb => exact fun _ _ h => add_le_add (ha h) (hb h)
  | comp a b ha hb => exact ha.comp hb

private theorem Batch.comm_shift (a : Batch) (z : ℝ) (f : RF) :
    a.op (tr z f) = tr z (a.op f) := by
  induction a generalizing f with
  | shift y =>
    funext x
    change f (x + y + z) = f (x + z + y)
    rw [add_right_comm]
  | plus a b ha hb =>
    change a.op (tr z f) + b.op (tr z f) = tr z (a.op f + b.op f)
    rw [ha, hb, map_add]
  | comp a b ha hb =>
    change a.op (b.op (tr z f)) = tr z (a.op (b.op f))
    rw [hb, ha]

private theorem Batch.comm (a b : Batch) (f : RF) : a.op (b.op f) = b.op (a.op f) := by
  induction b generalizing f with
  | shift z => exact a.comm_shift z f
  | plus b c hb hc =>
    change a.op (b.op f + c.op f) = b.op (a.op f) + c.op (a.op f)
    rw [map_add, hb, hc]
  | comp b c hb hc =>
    change a.op (b.op (c.op f)) = b.op (c.op (a.op f))
    rw [hb, hc]

private theorem Batch.integrates (a : Batch) {f : RF} (hf : Integrable f) :
    Integrable (a.op f) ∧ (∫ x, a.op f x) = a.weight * ∫ x, f x := by
  induction a generalizing f with
  | shift z =>
    refine ⟨hf.comp_add_right z, ?_⟩
    change (∫ x, f (x + z)) = 1 * ∫ x, f x
    rw [one_mul, integral_add_right_eq_self]
  | plus a b ha hb =>
    obtain ⟨hia, hea⟩ := ha hf
    obtain ⟨hib, heb⟩ := hb hf
    refine ⟨hia.add hib, ?_⟩
    change (∫ x, a.op f x + b.op f x) = (a.weight + b.weight) * _
    rw [integral_add hia hib, hea, heb, add_mul]
  | comp a b ha hb =>
    obtain ⟨hib, heb⟩ := hb hf
    obtain ⟨hi, he⟩ := ha hib
    refine ⟨hi, ?_⟩
    change (∫ x, a.op (b.op f) x) = (a.weight * b.weight) * _
    rw [he, heb, mul_assoc]

/-- Sum the translates by `0, z, ..., n z`. -/
private def block (z : ℝ) : ℕ → Batch
  | 0 => .shift 0
  | n + 1 => .plus (block z n) (.shift ((n + 1 : ℝ) * z))

private theorem block_weight (z : ℝ) (n : ℕ) : (block z n).weight = (n : ℝ) + 1 := by
  induction n with
  | zero => simp [block, Batch.weight]
  | succ n ih => simp [block, Batch.weight, ih]

private theorem block_sub (z : ℝ) (n : ℕ) (f : RF) (x : ℝ) :
    (block z n).op (tr z f - f) x = f (x + ((n : ℝ) + 1) * z) - f x := by
  induction n with
  | zero => simp [block, Batch.op, tr]
  | succ n ih =>
    change (block z n).op (tr z f - f) x +
      (f (x + (n + 1 : ℝ) * z + z) - f (x + (n + 1 : ℝ) * z)) = _
    rw [ih]
    push_cast
    rw [show x + ((n : ℝ) + 1 + 1) * z = x + (n + 1 : ℝ) * z + z by ring]
    abel

/-- No measurability is required, only a pointwise integrable majorant of the absolute value. -/
private def dom : Submodule ℝ RF where
  carrier := {f | ∃ h : RF, Integrable h ∧ ∀ x, |f x| ≤ h x}
  zero_mem' := ⟨0, integrable_zero _ _ _, by simp⟩
  add_mem' := by
    rintro f g ⟨h, hh, hle⟩ ⟨k, hk, kle⟩
    exact ⟨h + k, hh.add hk, fun x => (abs_add_le _ _).trans (add_le_add (hle x) (kle x))⟩
  smul_mem' := by
    rintro c f ⟨h, hh, hle⟩
    refine ⟨|c| • h, hh.smul _, fun x => ?_⟩
    change |c * f x| ≤ |c| * h x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hle x) (abs_nonneg c)

private theorem mem_dom_of_integrable {f : RF} (hf : Integrable f) : f ∈ dom :=
  ⟨_, hf.abs, fun _ => le_rfl⟩

private theorem mem_dom_of_test {f : RF} (hf : Test f) : f ∈ dom := by
  obtain ⟨⟨C, hC⟩, L, hL⟩ := hf
  refine ⟨(Icc (-L) L).indicator (fun _ => C),
    IntegrableOn.integrable_indicator (integrableOn_const isCompact_Icc.measure_ne_top)
      measurableSet_Icc, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-L) L
  · simpa only [indicator_of_mem hx, Real.norm_eq_abs] using hC x
  · rw [indicator_of_notMem hx, hL x (not_le.mp (mt abs_le.mp hx)).le]
    simp

private def translate (z : ℝ) (f : dom) : dom :=
  ⟨tr z f.1, by
    obtain ⟨h, hi, hle⟩ := f.2
    exact ⟨tr z h, hi.comp_add_right z, fun x => hle (x + z)⟩⟩

private def integDomain : Submodule ℝ dom where
  carrier := {f | Integrable (f : RF) volume}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun hf hg => Integrable.add hf hg
  smul_mem' := fun c _ hf => Integrable.smul c hf

private def integ : dom →ₗ.[ℝ] ℝ where
  domain := integDomain
  toFun :=
    { toFun := fun f => ∫ x, (f.1 : RF) x
      map_add' := fun f g => integral_add f.2 g.2
      map_smul' := fun c f => integral_smul c (f.1 : RF) }

/-- Positivity after summing translates: an integrable minorant with nonnegative integral
suffices. Commutation of the sums is what makes this condition closed under addition. -/
private def posCone : PointedCone ℝ dom where
  carrier := {f | ∃ (a : Batch) (h : RF), Integrable h ∧ 0 ≤ (∫ x, h x) ∧ h ≤ a.op (f : RF)}
  zero_mem' := ⟨.shift 0, 0, integrable_zero _ _ _, by simp, le_rfl⟩
  add_mem' := by
    rintro f g ⟨a, h, hi, hp, hle⟩ ⟨b, k, ki, kp, kle⟩
    obtain ⟨hbi, hbe⟩ := b.integrates hi
    obtain ⟨kai, kae⟩ := a.integrates ki
    refine ⟨.comp b a, b.op h + a.op k, hbi.add kai, ?_, ?_⟩
    · change 0 ≤ ∫ x, b.op h x + a.op k x
      rw [integral_add hbi kai, hbe, kae]
      exact add_nonneg (mul_nonneg b.weight_pos.le hp) (mul_nonneg a.weight_pos.le kp)
    · change b.op h + a.op k ≤ b.op (a.op ((f : RF) + (g : RF)))
      rw [map_add, map_add, b.comm a (g : RF)]
      exact add_le_add (b.mono hle) (a.mono kle)
  smul_mem' := by
    rintro ⟨c, hc⟩ f ⟨a, h, hi, hp, hle⟩
    refine ⟨a, c • h, hi.smul _, ?_, ?_⟩
    · change 0 ≤ ∫ x, c • h x
      rw [integral_smul, smul_eq_mul]
      exact mul_nonneg hc hp
    · change c • h ≤ a.op (c • (f : RF))
      rw [map_smul]
      exact fun x => mul_le_mul_of_nonneg_left (hle x) hc

private theorem cone_of_nonneg (f : dom) (hf : 0 ≤ (f : RF)) : f ∈ posCone := by
  refine ⟨.shift 0, 0, integrable_zero _ _ _, by simp, fun x => ?_⟩
  change 0 ≤ (f : RF) (x + 0)
  exact hf (x + 0)

private theorem exists_extension :
    ∃ G : dom →ₗ[ℝ] ℝ, (∀ (f : dom), Integrable (f : RF) → G f = ∫ x, (f : RF) x) ∧
      ∀ f ∈ posCone, 0 ≤ G f := by
  obtain ⟨G, hG, hpos⟩ := riesz_extension posCone integ (by
    rintro f ⟨a, h, hi, hp, hle⟩
    have hf : Integrable (f.1 : RF) := f.2
    obtain ⟨hai, hae⟩ := a.integrates hf
    have h0 := hp.trans (integral_mono hi hai hle)
    rw [hae] at h0
    exact nonneg_of_mul_nonneg_right h0 a.weight_pos) (by
    intro f
    obtain ⟨h, hi, hle⟩ := f.2
    refine ⟨⟨⟨h, mem_dom_of_integrable hi⟩, hi⟩, cone_of_nonneg _ (fun x => ?_)⟩
    change 0 ≤ h x + (f : RF) x
    linarith [(abs_le.mp (hle x)).1])
  exact ⟨G, fun f hf => hG ⟨f, hf⟩, hpos⟩

/-- A lower bound for a sum of translates gives a lower bound for the extension,
with the weight of the sum as factor. -/
private theorem extension_bound (G : dom →ₗ[ℝ] ℝ)
    (hG : ∀ (f : dom), Integrable (f : RF) → G f = ∫ x, (f : RF) x)
    (hp : ∀ f ∈ posCone, 0 ≤ G f) (f : dom) (a : Batch) {h : RF}
    (hi : Integrable h) (hle : h ≤ a.op (f : RF)) : (∫ x, h x) ≤ a.weight * G f := by
  let H : dom := ⟨h, mem_dom_of_integrable hi⟩
  obtain ⟨hai, hae⟩ := a.integrates hi
  have hcone : a.weight • f - H ∈ posCone := by
    refine ⟨a, a.weight • h - a.op h, (hi.smul _).sub hai, ?_, ?_⟩
    · change 0 ≤ ∫ x, (a.weight • h) x - a.op h x
      rw [integral_sub (hi.smul a.weight) hai]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hae, sub_self, le_refl]
    · change a.weight • h - a.op h ≤ a.op (a.weight • (f : RF) - h)
      rw [map_sub, map_smul]
      exact sub_le_sub_right (fun x => mul_le_mul_of_nonneg_left (hle x) a.weight_pos.le) _
  have h0 := hp _ hcone
  rw [map_sub, map_smul, smul_eq_mul, hG H hi, sub_nonneg] at h0
  exact h0

/-- In a block of length `n+1` the sum of a translation difference telescopes to two
endpoints. Their integrable majorants have integral independent of `n`. -/
private theorem extension_le_shift (G : dom →ₗ[ℝ] ℝ)
    (hG : ∀ (f : dom), Integrable (f : RF) → G f = ∫ x, (f : RF) x)
    (hp : ∀ f ∈ posCone, 0 ≤ G f) (z : ℝ) (f : dom) : G f ≤ G (translate z f) := by
  obtain ⟨h, hi, habs⟩ := f.2
  by_contra! hlt
  let d := G f - G (translate z f)
  have hd : 0 < d := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * ∫ x, h x) / d)
  have hlt' := (div_lt_iff₀ hd).mp hn
  let t := ((n : ℝ) + 1) * z
  have hmin : -(tr t h + h) ≤ (block z n).op ((translate z f - f : dom) : RF) := by
    intro x
    change -(h (x + t) + h x) ≤ (block z n).op (tr z (f : RF) - f) x
    rw [block_sub]
    change -(h (x + t) + h x) ≤ (f : RF) (x + t) - (f : RF) x
    linarith only [(abs_le.mp (habs (x + t))).1, (abs_le.mp (habs x)).2]
  have hti : Integrable (tr t h) := hi.comp_add_right t
  have he := extension_bound G hG hp (translate z f - f) (block z n) (hti.add hi).neg hmin
  change (∫ x, -((tr t h + h) x)) ≤ _ at he
  rw [integral_neg, integral_add' hti hi, block_weight, map_sub] at he
  have ht : (∫ x, tr t h x) = ∫ x, h x := integral_add_right_eq_self h t
  rw [ht] at he
  change 2 * (∫ x, h x) < (n : ℝ) * (G f - G (translate z f)) at hlt'
  linarith only [he, hlt', hlt]

private theorem extension_shift (G : dom →ₗ[ℝ] ℝ)
    (hG : ∀ (f : dom), Integrable (f : RF) → G f = ∫ x, (f : RF) x)
    (hp : ∀ f ∈ posCone, 0 ≤ G f) (z : ℝ) (f : dom) : G (translate z f) = G f := by
  apply le_antisymm _ (extension_le_shift G hG hp z f)
  have he : translate (-z) (translate z f) = f := by
    apply Subtype.ext
    funext x
    change (f : RF) (x + -z + z) = (f : RF) x
    rw [neg_add_cancel_right]
  simpa only [he] using extension_le_shift G hG hp (-z) (translate z f)

private def massOf (G : dom →ₗ[ℝ] ℝ) (f : RF) : ℝ := by
  classical
  exact if hf : f ∈ dom then G ⟨f, hf⟩ else 0

private theorem massOf_eq (G : dom →ₗ[ℝ] ℝ) {f : RF} (hf : f ∈ dom) :
    massOf G f = G ⟨f, hf⟩ := dif_pos hf

/-- There is a positive translation-invariant extension of length to all the scalar tests. -/
theorem length_nonempty : Nonempty Length := by
  obtain ⟨G, hG, hp⟩ := exists_extension
  refine ⟨{ mass := massOf G, mass_add := ?_, mass_mul := ?_, mass_mono := ?_,
            mass_shift := ?_, mass_interval := ?_ }⟩
  · intro f g hf hg
    have h₁ := mem_dom_of_test hf
    have h₂ := mem_dom_of_test hg
    change massOf G (f + g) = _
    rw [massOf_eq G (dom.add_mem h₁ h₂), massOf_eq G h₁, massOf_eq G h₂]
    exact G.map_add ⟨f, h₁⟩ ⟨g, h₂⟩
  · intro c f hf
    have h₁ := mem_dom_of_test hf
    change massOf G (c • f) = _
    rw [massOf_eq G (dom.smul_mem c h₁), massOf_eq G h₁]
    exact G.map_smul c ⟨f, h₁⟩
  · intro f g hf hg hle
    have h₁ := mem_dom_of_test hf
    have h₂ := mem_dom_of_test hg
    rw [massOf_eq G h₁, massOf_eq G h₂]
    have h0 := hp _ (cone_of_nonneg (⟨g, h₂⟩ - ⟨f, h₁⟩) (fun x => sub_nonneg.mpr (hle x)))
    simpa only [map_sub, sub_nonneg] using h0
  · intro z f hf
    let F : dom := ⟨f, mem_dom_of_test hf⟩
    change massOf G (translate z F).1 = massOf G F.1
    rw [massOf_eq G (translate z F).2, massOf_eq G F.2]
    exact extension_shift G hG hp z F
  · intro a b
    classical
    have he : cut a b (fun _ => (1 : ℝ)) = (Ico a b).indicator 1 := by
      funext x
      simp only [cut, indicator_apply, mem_Ico, Pi.one_apply]
    rw [he]
    have hi : Integrable ((Ico a b).indicator (1 : RF)) :=
      IntegrableOn.integrable_indicator (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico
    rw [massOf_eq G (mem_dom_of_integrable hi), hG _ hi]
    exact (integral_indicator_one measurableSet_Ico).trans Real.volume_real_Ico

end

end Erdos508.Radial
