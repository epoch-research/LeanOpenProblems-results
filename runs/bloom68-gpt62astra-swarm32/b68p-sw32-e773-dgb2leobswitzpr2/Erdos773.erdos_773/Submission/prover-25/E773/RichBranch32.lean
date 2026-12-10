import Mathlib

/-! # Asymmetric pruning and counting synchronized branches of a three-slot array

First discard a small entry in either of the first two slots by weighted
Hölder `(4,4,2)`. Once both of those entries are large, their two periods
bound the number of joint branches, so a small entry in the third slot costs
only its threshold times the count. In particular no fourth moment (or sup
bound on the underlying physical sequence) is used for the third slot.
-/

namespace E773.Rich32

noncomputable section
open Finset
open scoped BigOperators Classical
variable {α β ι : Type*}

/-- Weighted `(4,4,2)` without roots or normalizations. -/
theorem sum442 (S : Finset α) (w a b c : α → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * (a i * b i * c i))^4 ≤
      (∑ i ∈ S, w i * a i^4) * (∑ i ∈ S, w i * b i^4) * (∑ i ∈ S, w i * c i^2)^2 := by
  have h₁ : (∑ i ∈ S, w i * (a i*b i*c i))^2 ≤
      (∑ i ∈ S, w i*(a i*b i)^2) * ∑ i ∈ S, w i*c i^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul S
    · intro i hi; exact mul_nonneg (hw i hi) (sq_nonneg _)
    · intro i hi; exact mul_nonneg (hw i hi) (sq_nonneg _)
    · intro i hi; exact le_of_eq (by ring)
  have h₂ : (∑ i ∈ S, w i * (a i*b i)^2)^2 ≤
      (∑ i ∈ S, w i*a i^4) * ∑ i ∈ S, w i*b i^4 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul S
    · intro i hi; exact mul_nonneg (hw i hi) (by positivity)
    · intro i hi; exact mul_nonneg (hw i hi) (by positivity)
    · intro i hi; exact le_of_eq (by ring)
  calc
    _ = ((∑ i ∈ S, w i * (a i*b i*c i))^2)^2 := by ring
    _ ≤ ((∑ i ∈ S, w i*(a i*b i)^2) * ∑ i ∈ S, w i*c i^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

/-- `w` weights only the row; `I r` (e.g. the base frequency index) is counted. -/
def mass (R : Finset α) (w : α → ℝ) (I : α → Finset β) (F : α → β → ℝ) : ℝ :=
  ∑ r ∈ R, w r * ∑ b ∈ I r, F r b

theorem mass_mono {R : Finset α} {w : α → ℝ} {I : α → Finset β} {J : α → Finset ι}
    {F : α → β → ℝ} {G : α → ι → ℝ} (hw : ∀ r ∈ R, 0 ≤ w r)
    (hh : ∀ r ∈ R, (∑ b ∈ I r, F r b) ≤ ∑ j ∈ J r, G r j) :
    mass R w I F ≤ mass R w J G :=
  sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hh r hr) (hw r hr)

theorem mass_nonneg {R : Finset α} {w : α → ℝ} {I : α → Finset β} {F : α → β → ℝ}
    (hw : ∀ r ∈ R, 0 ≤ w r) (hF : ∀ r ∈ R, ∀ b ∈ I r, 0 ≤ F r b) : 0 ≤ mass R w I F :=
  sum_nonneg fun r hr => mul_nonneg (hw r hr) (sum_nonneg (hF r hr))

theorem mass442 (R : Finset α) (w : α → ℝ) (I : α → Finset β)
    (a b c : α → β → ℝ) (hw : ∀ r ∈ R, 0 ≤ w r) :
    (mass R w I fun r j => a r j * b r j * c r j)^4 ≤
      (mass R w I fun r j => a r j^4) * (mass R w I fun r j => b r j^4) *
        (mass R w I fun r j => c r j^2)^2 := by
  have h := sum442 (R.sigma I) (fun z => w z.1) (fun z => a z.1 z.2) (fun z => b z.1 z.2)
    (fun z => c z.1 z.2) (fun z hz => hw _ (mem_sigma.mp hz).1)
  simpa only [mass, Finset.mul_sum, sum_sigma] using h

/-- If the product of the three moment bounds is at most `E^4`, the error costs at most `E`.
    One can place the low truncation in *either* fourth-moment slot. -/
theorem mass442_le {R : Finset α} {w : α → ℝ} {I : α → Finset β}
    {a b c : α → β → ℝ} {A B C E : ℝ} (hw : ∀ r ∈ R, 0 ≤ w r) (hE : 0 ≤ E)
    (hA : (mass R w I fun r j => a r j^4) ≤ A)
    (hB : (mass R w I fun r j => b r j^4) ≤ B)
    (hC : (mass R w I fun r j => c r j^2) ≤ C) (hsize : A*B*C^2 ≤ E^4) :
    (mass R w I fun r j => a r j * b r j * c r j) ≤ E := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) hE
  refine (mass442 R w I a b c hw).trans <| le_trans ?_ hsize
  have ha₀ : 0 ≤ mass R w I fun r j => a r j^4 := mass_nonneg hw (by intros; positivity)
  have hb₀ : 0 ≤ mass R w I fun r j => b r j^4 := mass_nonneg hw (by intros; positivity)
  have hc₀ : 0 ≤ mass R w I fun r j => c r j^2 := mass_nonneg hw (by intros; positivity)
  exact mul_le_mul (mul_le_mul hA hB hb₀ (ha₀.trans hA)) (pow_le_pow_left₀ hc₀ hC 2)
    (sq_nonneg _) (mul_nonneg (ha₀.trans hA) (hb₀.trans hB))

/-- Upper bound on a full fourth moment from a per-row sum-of-squares cap. -/
theorem fourthMass_le_sq {R : Finset α} {w : α → ℝ} {I : α → Finset β}
    {u : α → β → ℝ} {B : ℝ} (hw : ∀ r ∈ R, 0 ≤ w r)
    (hbound : ∀ r ∈ R, (∑ j ∈ I r, u r j ^ 2) ≤ B) :
    (mass R w I fun r j => u r j^4) ≤ (∑ r ∈ R, w r) * B^2 := by
  rw [sum_mul]
  apply sum_le_sum
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (hw r hr)
  calc
    (∑ j ∈ I r, u r j^4) ≤ ∑ j ∈ I r, (u r j^2) * B := by
      apply sum_le_sum
      intro j hj
      have hcap : u r j^2 ≤ B := (single_le_sum (fun j _ => sq_nonneg <| u r j) hj).trans (hbound r hr)
      exact le_trans (le_of_eq (show u r j^4 = u r j^2*u r j^2 by ring))
        (mul_le_mul_of_nonneg_left hcap (sq_nonneg _))
    _ ≤ B*B := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hbound r hr)
        ((sum_nonneg fun j _ => sq_nonneg (u r j)).trans (hbound r hr))
    _ = B^2 := by ring


/-- Branches which are large in the two bounded channels. -/
def firstTwo (L : Finset β) (f g : β → ℝ) (τ : ℝ) : Finset β :=
  L.filter fun j => τ ≤ f j ∧ τ ≤ g j

/-- Genuine simultaneous hit in all three channels with just one branch index. -/
def isRich (L : Finset β) (f g h : β → ℝ) (τ ζ : ℝ) : Prop :=
  ∃ j ∈ L, τ ≤ f j ∧ τ ≤ g j ∧ ζ ≤ h j

/-- `low L f λ` is the part for which the bounded channel `f` is small. -/
def low (L : Finset β) (f : β → ℝ) (τ : ℝ) : Finset β := L.filter fun j => f j < τ

theorem row_prune {L : Finset β} {f g h : β → ℝ} {τ ζ M : ℝ}
    (hζ : 0 ≤ ζ) (hf : ∀ j ∈ L, f j ∈ Set.Icc 0 1)
    (hg : ∀ j ∈ L, g j ∈ Set.Icc 0 1) (hh : ∀ j ∈ L, h j ∈ Set.Icc 0 1)
    (hcap : ((firstTwo L f g τ).card : ℝ) ≤ M) :
    (∑ j ∈ L, f j * g j * h j) ≤ (∑ j ∈ low L f τ, f j * g j * h j) +
      (∑ j ∈ low L g τ, f j * g j * h j) +
        M * (ζ + if isRich L f g h τ ζ then 1 else 0) := by
  let P := isRich L f g h τ ζ
  let v : β → ℝ := fun j => f j*g j*h j
  have hpoint (j) (hj : j ∈ L) : v j ≤ (if f j < τ then v j else 0) +
       (if g j < τ then v j else 0) +
       (if τ ≤ f j ∧ τ ≤ g j then (ζ + if P then 1 else 0) else 0) := by
    have hfg₀ := mul_nonneg (hf j hj).1 (hg j hj).1
    have hfg : f j * g j ≤ 1 := by
      simpa using mul_le_mul (hf j hj).2 (hg j hj).2 (hg j hj).1 zero_le_one
    have hv := mul_nonneg hfg₀ (hh j hj).1
    by_cases h₁ : f j < τ
    · by_cases h₂ : g j < τ <;> simp [h₁, h₂, not_le_of_gt h₁, v, hv]
    by_cases h₂ : g j < τ
    · simp [h₁, h₂, not_le_of_gt h₂]
    simp only [h₁, h₂, not_lt.mp h₁, not_lt.mp h₂, and_self, if_true, if_false, add_zero, zero_add]
    by_cases hp : P
    · simpa [hp] using (mul_le_of_le_one_left (hh j hj).1 hfg).trans
        ((hh j hj).2.trans <| le_add_of_nonneg_left hζ)
    · have hl : h j < ζ := lt_of_not_ge fun he => hp ⟨j,hj,not_lt.mp h₁,not_lt.mp h₂,he⟩
      simpa [hp] using (mul_le_of_le_one_left (hh j hj).1 hfg).trans hl.le
  have hs := sum_le_sum hpoint
  let x : ℝ := ζ + if P then 1 else 0
  have hx : 0 ≤ x := add_nonneg hζ (by split <;> norm_num)
  calc
    _ ≤ (∑ j ∈ low L f τ, v j) + (∑ j ∈ low L g τ, v j) + ∑ _j ∈ firstTwo L f g τ, x := by
      simp only [sum_add_distrib] at hs
      simp only [low, firstTwo, sum_filter]
      exact hs
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcap hx)

/-- Count rows on which at least one **single** branch survives all three thresholds. -/
def goodRows (R : Finset α) (L : α → Finset β) (f g h : α → β → ℝ) (τ ζ : ℝ) : Finset α :=
  R.filter fun r => isRich (L r) (f r) (g r) (h r) τ ζ

/-- Quantitative accounting, stated additively to avoid a positivity or nonzero-row requirement.
    `cap` is the joint cardinal bound from two heavy residues; the cost of the third small
    channel is `cap * ζ * totalWeight`, rather than a third fourth-moment term. -/
theorem mass_prune {R : Finset α} {L : α → Finset β} {w : α → ℝ}
    {f g h : α → β → ℝ} {τ ζ cap W : ℝ}
    (hζ : 0 ≤ ζ) (hw : ∀ r ∈ R, 0 ≤ w r) (hW : ∀ r ∈ R, w r ≤ W) (hc : 0 ≤ cap)
    (hf : ∀ r ∈ R, ∀ j ∈ L r, f r j ∈ Set.Icc 0 1)
    (hg : ∀ r ∈ R, ∀ j ∈ L r, g r j ∈ Set.Icc 0 1)
    (hh : ∀ r ∈ R, ∀ j ∈ L r, h r j ∈ Set.Icc 0 1)
    (hcap : ∀ r ∈ R, ((firstTwo (L r) (f r) (g r) τ).card : ℝ) ≤ cap) :
    let v := fun r j => f r j*g r j*h r j
    mass R w L v ≤ (mass R w (fun r => low (L r) (f r) τ) v) +
      (mass R w (fun r => low (L r) (g r) τ) v) + cap*ζ*(∑ r ∈ R, w r) +
        (W*cap)*((goodRows R L f g h τ ζ).card : ℝ) := by
  dsimp only
  let T := goodRows R L f g h τ ζ
  have hr := sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left
    (row_prune hζ (hf r hr) (hg r hr) (hh r hr) (hcap r hr)) (hw r hr))
  have hwT : (∑ r ∈ T, w r) ≤ T.card * W := by
    simpa using sum_le_card_nsmul T w W fun r hr => hW r (mem_filter.mp hr).1
  have hcond : (∑ r ∈ R, w r * (cap * (if isRich (L r) (f r) (g r) (h r) τ ζ then 1 else 0))) =
        cap * ∑ r ∈ T, w r := by
    rw [mul_sum]
    dsimp [T, goodRows]
    rw [sum_filter]
    apply sum_congr rfl
    intro r _
    split <;> simp_all [mul_comm]
  have hh' : (∑ r ∈ R, w r*(cap*ζ)) = cap*ζ * ∑ r ∈ R, w r := by
    rw [← sum_mul, mul_comm]
  simp only [mul_add, sum_add_distrib] at hr
  rw [hcond, hh'] at hr
  calc
    _ ≤ _ := hr
    _ ≤ _ := by dsimp [mass]; linarith only [mul_le_mul_of_nonneg_left hwT hc]


/-- One common polynomial budget for the whole pruning step. The cap `cap` may be
    arbitrarily large, but is paid only *after* both fourth-moment truncations.
    `sa` and `sb` are the L² packet norms of the respective small alias entries.
    The two row inequalities are instances of the CRT triangle, with that entry masked.
    No fourth or pointwise bound on `c` (the third *packet norm*) occurs here. -/
theorem count_of_moments {R : Finset α} {L : α → Finset β} {I : α → Finset ι} {w : α → ℝ}
    {f g h : α → β → ℝ} {a b c sa sb : α → ι → ℝ} {N K τ ζ cap : ℝ}
    (hN : 0 < N) (hK : 4 ≤ K) (hζ : 0 ≤ ζ) (hc : 0 ≤ cap)
    (hw : ∀ r ∈ R, 0 ≤ w r) (hW : ∀ r ∈ R, w r ≤ K/N) (hT : (∑ r ∈ R, w r) ≤ K)
    (hf : ∀ r ∈ R, ∀ j ∈ L r, f r j ∈ Set.Icc 0 1)
    (hg : ∀ r ∈ R, ∀ j ∈ L r, g r j ∈ Set.Icc 0 1)
    (hh : ∀ r ∈ R, ∀ j ∈ L r, h r j ∈ Set.Icc 0 1)
    (hcap : ∀ r ∈ R, ((firstTwo (L r) (f r) (g r) τ).card : ℝ) ≤ cap)
    (hlo : K⁻¹ ≤ mass R w L (fun r j => f r j * g r j * h r j))
    (hs₁ : ∀ r ∈ R, (∑ j ∈ low (L r) (f r) τ, f r j*g r j*h r j) ≤
      ∑ t ∈ I r, sa r t*b r t*c r t)
    (hs₂ : ∀ r ∈ R, (∑ j ∈ low (L r) (g r) τ, f r j*g r j*h r j) ≤
      ∑ t ∈ I r, a r t*sb r t*c r t)
    (hsa : (mass R w I fun r t => sa r t^4) ≤ (K^20)⁻¹)
    (hsb : (mass R w I fun r t => sb r t^4) ≤ (K^20)⁻¹)
    (ha : ∀ r ∈ R, (∑ t ∈ I r, a r t^2) ≤ K)
    (hb : ∀ r ∈ R, (∑ t ∈ I r, b r t^2) ≤ K)
    (hc₂ : (mass R w I fun r t => c r t^2) ≤ K) (hζcap : cap * ζ ≤ (K^4)⁻¹) :
    N ≤ (2*K^2*cap) * ((goodRows R L f g h τ ζ).card : ℝ) := by
  have hK₀ : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hBound (u : α → ι → ℝ) (hu : ∀ r ∈ R, (∑ t ∈ I r, u r t^2) ≤ K) :
      (mass R w I fun r t => u r t^4) ≤ K^3 := by
    calc
      _ ≤ _ := fourthMass_le_sq hw hu
      _ ≤ K*K^2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
      _ = _ := by ring
  have hSize : (K^20)⁻¹ * K^3 * K^2 ≤ ((K^3)⁻¹)^4 := by
    field_simp
    exact one_le_pow₀ (by linarith : 1 ≤ K)
  have hE : 0 ≤ (K^3)⁻¹ := by positivity
  have hs₁' := (mass_mono hw hs₁).trans (mass442_le hw hE hsa (hBound b hb) hc₂ hSize)
  have hs₂' := (mass_mono hw hs₂).trans (mass442_le hw hE (hBound a ha) hsb hc₂
    (by simpa only [mul_comm (K^3) (K^20)⁻¹] using hSize))
  have hThird : cap*ζ*(∑ r ∈ R, w r) ≤ (K^3)⁻¹ := by
    calc
      _ ≤ (K^4)⁻¹*K := mul_le_mul hζcap hT (sum_nonneg hw) (by positivity)
      _ = _ := by field_simp
  have hSmall : 3 * (K^3)⁻¹ ≤ K⁻¹/2 := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ K-4 by linarith) hK₀.le]
  have htot := hlo.trans (mass_prune hζ hw hW hc hf hg hh hcap)
  let C : ℝ := (goodRows R L f g h τ ζ).card
  have hgood : K⁻¹/2 ≤ (K/N*cap)*C := by
    change K⁻¹/2 ≤ (K/N*cap)*((goodRows R L f g h τ ζ).card : ℝ)
    linarith only [htot, hThird, hSmall, hs₁', hs₂']
  field_simp at hgood
  change N ≤ 2*K^2*cap*C
  linarith only [hgood]

end
end E773.Rich32
