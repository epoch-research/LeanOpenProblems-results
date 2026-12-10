import Submission.E773.TailSectors

/-! # Scattering for labelled canonical residue tables
The sparse active set is selected *after* the offsets, signs and periods are given.
We transfer its possibly very nonuniform tail energies via a maximizing genuine
label per physical gap and the absolute chart rarity budget.
-/
noncomputable section
namespace E773.TailLabels
open Finset TailSectors
variable {Λ : Type*}

/-- Pick a maximizing representative at each *used* gap. Outside the image any
fallback label works; no injectivity on unused gaps is claimed or required. -/
theorem max_reps (S : Finset Λ) (hne:S.Nonempty) (g : Λ→ℤ) (w : Λ→ℝ) (hw : ∀ l∈S, 0≤w l) {M:ℕ}
    (hf : ∀ h∈S.image g, (S.filter (fun l => g l=h)).card ≤ M) :
    ∃ pick : ℤ→Λ, (∀h∈S.image g, pick h∈S ∧ g (pick h)=h) ∧
      (∑ l∈S, w l) ≤ (M:ℝ)*∑ h∈S.image g, w (pick h) := by
  classical
  have ex h : ∃ l∈S, h∈S.image g → g l=h ∧ ∀ k∈S, g k=h → w k≤w l := by
    by_cases hm : h∈S.image g
    · have hF : (S.filter (fun k=>g k=h)).Nonempty := by
        obtain ⟨k,hk,hh⟩ := mem_image.mp hm; exact ⟨k,mem_filter.mpr ⟨hk,hh⟩⟩
      obtain ⟨l,hl,hmax⟩ := exists_max_image _ w hF
      exact ⟨l,(mem_filter.mp hl).1, fun _ => ⟨(mem_filter.mp hl).2, fun k hk hh => hmax k (mem_filter.mpr ⟨hk,hh⟩)⟩⟩
    · obtain ⟨l,hl⟩ := hne; exact ⟨l,hl,fun h => (hm h).elim⟩
  choose pick hS hmax using ex
  refine ⟨pick,fun h hh => ⟨hS _,(hmax h hh).1⟩,?_⟩
  calc _ = ∑ h∈S.image g, ∑ l∈S.filter (fun k=>g k=h), w l := by
          rw [sum_fiberwise_of_maps_to fun _ hl => mem_image_of_mem g hl]
       _ ≤ ∑ h∈S.image g, (M:ℝ)*w (pick h) := by
         apply sum_le_sum; intro h hh
         calc _ ≤ (S.filter (fun k=>g k=h)).card • w (pick h) := sum_le_card_nsmul _ _ _ <| by
                intro l hl; exact (hmax h hh).2 l (mem_filter.mp hl).1 (mem_filter.mp hl).2
              _ ≤ _ := by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf _ hh)) (hw _ (hS _))
       _ = _ := (mul_sum ..).symm

/-- Energy of exactly one canonical tail table, exposed in nondependent scalar form. -/
def B (Y : ℕ) (s : ℝ) (u v : Wave) (h : ℤ) (q : ℕ) [NeZero q] (flip:Bool) (θ:ℝ) : ℝ :=
  CombLift.meanSq (CombLift.tailTable s (CombLift.offsetTable q flip (rootN Y) (rootBox Y)
    (TailPairing.increment u v h) θ))

lemma B_nonneg (Y : ℕ) (s : ℝ) (u v : Wave) (h : ℤ) (q : ℕ) [NeZero q] (flip:Bool) (θ:ℝ) :
    0≤B Y s u v h q flip θ := by unfold B CombLift.meanSq; positivity

/-- Actual full label sum, including a sparse-set choice of arbitrarily unrelated
Fourier offsets and period signs. The input fibre cost only multiplies the end sum. -/
theorem scatter {Y J D G M : ℕ} (S : Finset Λ) (g : Λ→ℤ) (q : Λ→ℕ) [∀ l, NeZero (q l)]
    {C s : ℝ} (hr : TailPrice.RareOn S q C J Y) (hC : 1≤C) (hI : (S.image g).card≤J)
    (hf : ∀ h∈S.image g, (S.filter (fun l => g l=h)).card ≤ M)
    (hq : ∀l∈S, q l≤Y^4) (hD : 0<D) (hDG : D≤G) (hGY : G^2≤Y) (hs : 0<s)
    (u v : Wave) (flip : Λ→Bool) (θ : Λ→ℝ)
    (hsu : Supported Y u) (hsv : Supported Y v) (hu : UnitBound u) (hv : UnitBound v) :
    ∃ A:ℝ, 0≤A ∧ (∑ l∈S, B Y s u v (g l) (q l) (flip l) (θ l)) ≤ M*A ∧
      A^4 ≤ TailSectors.raw (rootN Y) Y J D G C s := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0,by simp,by simp,?_⟩
    have hCr := (zero_le_one.trans hC)
    have hl : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast (by nlinarith only [hD,hDG,hGY]:1≤Y))
    simp only [zero_pow (by decide:4≠0),TailSectors.raw]; positivity
  let w l := B Y s u v (g l) (q l) (flip l) (θ l)
  obtain ⟨p,hp,hw⟩ := max_reps S hne g w (fun _ _ => B_nonneg ..) hf
  refine ⟨∑ h∈S.image g,w (p h),sum_nonneg (fun _ _ => B_nonneg ..),hw,?_⟩
  let q' := fun h => q (p h)
  have inst : ∀ h, NeZero (q' h) := fun h => (inferInstance : NeZero (q (p h)))
  have hb := TailSectors.scatter (S.image g) q' (TailPrice.rareOn_of_pick hr g p hp) hC hI
    (fun h hh => hq _ (hp h hh).1) hD hDG hGY hs u v (fun h => flip (p h)) (fun h => θ (p h)) hsu hsv hu hv
  have he : (∑ h∈S.image g, w (p h)) = ∑ h∈S.image g, B Y s u v h (q (p h)) (flip (p h)) (θ (p h)) := by
    apply sum_congr rfl; intro h hh
    dsimp only [w]; rw [(hp h hh).2]
  rw [he]
  exact hb

end E773.TailLabels
#print axioms E773.TailLabels.scatter
