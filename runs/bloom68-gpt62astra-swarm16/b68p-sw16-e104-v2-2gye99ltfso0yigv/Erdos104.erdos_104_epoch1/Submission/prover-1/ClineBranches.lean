import Submission.ClineJet
import Submission.ClineOffset
set_option autoImplicit false
namespace Erdos104.ClineFold
noncomputable section
open scoped ComplexConjugate PowerSeries
variable {K : Type*} [Field K] [Algebra ℂ K]
local notation "ι" => algebraMap ℂ K
local notation "cst" => (PowerSeries.C : K →+* K⟦X⟧)
local notation "eps" => (PowerSeries.X : K⟦X⟧)
local notation "ct" => (PowerSeries.constantCoeff : K⟦X⟧ →+* K)
local notation "fstJ" => (PowerSeries.coeff (R := K) 1)
def vertical (D : Cline) (q r : K) : K⟦X⟧ × K⟦X⟧ × K⟦X⟧ :=
  coeff D (cst q) (cst r + eps^2)
private def vA (D : Cline) : K := match D with
  | .line _ _ => 0
  | .circle _ _ => 1
private def vB (D : Cline) (q : K) : K := match D with
  | .line _ _ => -1
  | .circle o _ => q - ι o
private lemma vertical_eq (D : Cline) (q r : K) :
    let b := coeff D q r
    vertical D q r = (cst b.1 + cst (vA D) * eps^2,
      cst b.2.1 + cst (vB D q) * eps^2, cst b.2.2) := by
  cases D <;> simp only [vertical, coeff, vA, vB, PowerSeries.algebraMap_apply,
    map_neg, map_one, map_zero, map_add, map_sub, map_mul, map_pow] <;>
    congr 1 <;> (first | rfl | congr 1; ring)
private lemma vertical_ct (D : Cline) (q r : K) :
    (ct (vertical D q r).1, ct (vertical D q r).2.1, ct (vertical D q r).2.2) = coeff D q r := by
  rw [vertical_eq]; simp
private lemma vertical_first (D : Cline) (q r : K) :
    fstJ (vertical D q r).1 = 0 ∧ fstJ (vertical D q r).2.1 = 0 ∧ fstJ (vertical D q r).2.2 = 0 := by
  rw [vertical_eq]; simp [PowerSeries.coeff_X_pow]
private def slope (D : Cline) (q r : K) : K :=
  let u := coeff D q r
  2*u.2.1*vB D q - 4*vA D*u.2.2
private lemma d_vertical (D : Cline) (q r : K) :
    let u := vertical D q r
    discrim u.1 u.2.1 u.2.2 = cst (disc D q r) + eps^2 * (cst (slope D q r) + eps^2*cst ((vB D q)^2)) := by
  rw [vertical_eq]; simp only [discrim, disc, slope, map_pow, map_mul, map_sub, map_ofNat]; ring
private def foldAt (C : Cline) (sg : ℝ) (t : K) : K := match C with
  | .line n _ => -(ι (sg : ℂ)*ι n)
  | .circle _ _ => -t
private lemma center_fold [CharZero K] {C : Cline} (hc : Good C) {sg : ℝ} (hsg : sg=1 ∨ sg= -1) {t : K}
    (ht : Transcendental ℂ t) :
    let q := offZ C t; let r := offW C sg t; let u := coeff C q r
    disc C q r = 0 ∧ slope C q r ≠ 0 ∧ -(u.2.1/(2*u.1)) = foldAt C sg t := by
  have htn : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  cases C with
  | line n d =>
    have hn : n ≠ 0 := by intro he; have := hc.1; simp [he] at this
    have hn' : ι n ≠ 0 := (map_ne_zero ι).mpr hn
    rcases hsg with rfl | rfl <;>
      simp only [coeff, disc, slope, foldAt, offZ, offW, vA, vB, lineM, lineB,
        Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one, map_add,
        map_one, map_neg, map_ofNat, map_div₀, map_mul, map_inv₀, map_pow] <;>
      (refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hn']; ring_nf); simp [hn'])
  | circle o R =>
    have hr : 0 < R := hc
    have hr0 : ι (R : ℂ) ≠ 0 := (map_ne_zero ι).mpr (Complex.ofReal_ne_zero.mpr hr.ne')
    have hr' : ι (R : ℂ) + 1 ≠ 0 := by
      rw [← map_one ι, ← map_add]; apply (map_ne_zero ι).mpr; exact_mod_cast (show R+1 ≠ 0 by linarith)
    simp only [offZ, offW, coeff, disc, slope, vA, vB, foldAt, add_sub_cancel_left, map_one, map_add]
    constructor
    · field_simp; ring
    constructor
    · field_simp
      intro h
      apply mul_ne_zero (mul_ne_zero hr0 hr') htn
      linear_combination h / 4
    · field_simp; ring
private lemma scalar_factor {C : Cline} {sg : ℝ} (hsg : sg=1 ∨ sg= -1) {t : K}
    (ht : Transcendental ℂ t) {α β : ℂ} (hs : ScalarGood α β C) :
    ι α - ι β / (foldAt C sg t)^2 ≠ 0 := by
  cases C with
  | line n d =>
    change α+β*lineM n ≠ 0 at hs
    have hmap := (map_ne_zero ι).mpr hs
    rcases hsg with rfl | rfl <;>
      simpa [foldAt, lineM, div_eq_mul_inv, sub_eq_add_neg, mul_neg] using hmap
  | circle o R =>
    have ha : α ≠ 0 := hs.1
    have ht' := ht.pow (show 0 < 2 by decide)
    have hn : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
    change ι α - ι β / (-t)^2 ≠ 0
    rw [neg_sq]
    intro hz
    have he : t^2 = ι (β / α) := by
      rw [map_div₀, eq_div_iff ((map_ne_zero ι).mpr ha)]
      field_simp at hz; linear_combination hz
    exact ht' (he ▸ isAlgebraic_algebraMap _)
def readSeries (q r : K) (α β : ℂ) (h : K⟦X⟧) : K⟦X⟧ :=
  cst (ι α) * (cst q+h) + cst (ι β) * (cst r + eps^2+h⁻¹)
private lemma read_zero (q r : K) (α β : ℂ) (h : K⟦X⟧) :
    ct (readSeries q r α β h) = ι α*(q+ct h)+ι β*(r+1/ct h) := by simp [readSeries, one_div]
private lemma read_one (q r : K) (α β : ℂ) (h : K⟦X⟧) (h0 : ct h ≠ 0) :
    fstJ (readSeries q r α β h) = (ι α-ι β / (ct h)^2) * fstJ h := by
  have hi : fstJ h * (ct h)⁻¹ + fstJ h⁻¹ * ct h = 0 := by
    simpa [PowerSeries.coeff_one_mul] using congrArg fstJ (PowerSeries.mul_inv_cancel h h0)
  simp [readSeries, PowerSeries.coeff_X_pow]
  field_simp at hi ⊢
  linear_combination (ι β) * hi
theorem vertical_branches [CharZero K] [IsAlgClosed K] {C D : Cline} (hC : Good C) (hD : Good D) {sg : ℝ}
    (hsg : sg=1 ∨ sg= -1) (hd : D=C ∨ Separate C sg D) {t : K} (ht : Transcendental ℂ t)
    {α β : ℂ} (hs : ScalarGood α β D) :
    let q := offZ C t; let r := offW C sg t; let u := vertical D q r
    ∃ p m : K⟦X⟧, ClineJet.SplitPair u.1 u.2.1 u.2.2 p m ∧ ∀ h, h=p ∨ h=m →
      ct h ≠ 0 ∧ Transcendental ℂ (ct (readSeries q r α β h)) ∧
      (fstJ (readSeries q r α β h) ≠ 0 ↔ D=C) := by
  classical
  let q := offZ C t
  let r := offW C sg t
  let u := vertical D q r
  change ∃ p m : K⟦X⟧, ClineJet.SplitPair u.1 u.2.1 u.2.2 p m ∧ _
  have hct := vertical_ct D q r
  have hA : ct u.1 = (coeff D q r).1 := congrArg Prod.fst hct
  have hB : ct u.2.1 = (coeff D q r).2.1 := congrArg (·.2.1) hct
  have hC₀ : ct u.2.2 = (coeff D q r).2.2 := congrArg (·.2.2) hct
  have hzero := offset_coeff_ne_zero hC hD sg ht
  have ha : ct u.1 ≠ 0 := hA ▸ hzero.1
  have hc : ct u.2.2 ≠ 0 := hC₀ ▸ hzero.2
  have h1 := vertical_first D q r
  have hcommon (h : K⟦X⟧) (hh : u.1*h^2+u.2.1*h+u.2.2=0) :
      ct h ≠ 0 ∧ Transcendental ℂ (ct (readSeries q r α β h)) := by
    have h0 := congrArg ct hh
    simp only [map_add, map_mul, map_pow, map_zero] at h0
    have hn : ct h ≠ 0 := fun hh0 ↦ hc (by simpa [hh0] using h0)
    refine ⟨hn, ?_⟩
    rw [read_zero]
    exact offset_scalar_transcendental hC ht hn (by rw [hA,hB,hC₀] at h0; exact h0) hs
  by_cases hDC : D=C
  · subst D
    obtain ⟨hfold, hsl, hh0⟩ := center_fold hC hsg ht
    let T := cst (slope C q r) + eps^2*cst (vB C q^2)
    have hdv : discrim u.1 u.2.1 u.2.2 = eps^2*T := by
      change discrim (vertical C q r).1 _ _ = _; rw [d_vertical, show disc C q r=0 from hfold, map_zero, zero_add]
    have hzT : ct T ≠ 0 := by simpa [T] using hsl
    obtain ⟨p,m,H,hp,hm,hp0,hm0⟩ := ClineJet.fold ha h1.1 h1.2.1 hdv hzT
    refine ⟨p,m,H,fun h he ↦ ?_⟩
    have hc' := hcommon h (he.elim (fun e ↦ e ▸ H.root_plus) (fun e ↦ e ▸ H.root_minus))
    refine ⟨hc'.1,hc'.2,⟨fun _ ↦ rfl, fun _ ↦ ?_⟩⟩
    rw [read_one _ _ _ _ _ hc'.1]
    have hs0 : ct h = foldAt C sg t := (he.elim (fun e ↦ e ▸ hp0) (fun e ↦ e ▸ hm0)).trans
      (by rw [hA, hB]; exact hh0)
    rw [hs0]; exact mul_ne_zero (scalar_factor hsg ht hs) (he.elim (fun e ↦ e ▸ hp) (fun e ↦ e ▸ hm))
  · have hsep := hd.resolve_left hDC
    have hd₀ : ct (discrim u.1 u.2.1 u.2.2) ≠ 0 := by
      rw [discrim, map_sub, map_pow, map_mul, map_mul, map_ofNat, hA, hB, hC₀]
      exact offset_disc_ne_zero hC hD hsep ht
    have hd₁ : fstJ (discrim u.1 u.2.1 u.2.2) = 0 := by
      rw [show discrim u.1 u.2.1 u.2.2 = _ from d_vertical D q r];
      simp [PowerSeries.coeff_one_mul, PowerSeries.coeff_X_pow]
    obtain ⟨p,m,H,hp,hm⟩ := ClineJet.simple ha h1.1 h1.2.1 hd₀ hd₁
    refine ⟨p,m,H,fun h he ↦ ?_⟩
    have hc' := hcommon h (he.elim (fun e ↦ e ▸ H.root_plus) (fun e ↦ e ▸ H.root_minus))
    refine ⟨hc'.1,hc'.2, ?_⟩
    have hh : fstJ h = 0 := he.elim (fun e ↦ e ▸ hp) (fun e ↦ e ▸ hm)
    rw [read_one _ _ _ _ _ hc'.1, hh, mul_zero]
    simp [hDC]
end
end Erdos104.ClineFold
