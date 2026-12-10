import Submission.Proof.Graft23
import Submission.Proof.LinkF20
import Submission.Proof.ArmSupport23

/-! Realization of the true high/high signed cross in the host receipt by the
baseline and tagged frozen shells on the actual prime banks. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Graft23
open Finset Real Masked23 HostFreeze29 ArmSupport23
open scoped Classical
noncomputable section

def jlen (X R : ℕ) := R/(X+1)

def shellCross (C : Palette) (B X R K U : ℕ) (F : ℕ → ℝ) : ℝ :=
  2*frozen C (A1 X R B U) (A0 X R B) R K (jlen X R) (jlen X R) F +
    frozen C (A1 X R B U) (A1 X R B U) R K (jlen X R) (jlen X R) F

/-- The original f297/f341 cross at any common CRT lift differs from the concrete
pair of frozen blocks by at most the indicated elementary truncation price.
Includes clipping: this is the *signed* mixed square, not a mass model. -/
theorem abs_cross : ∃ c > (0:ℝ), ∀ {B X R K U : ℕ} (C : Palette),
    0<X → X≤R → B≤R → 0<K → (∀p∈C.T, max (jlen X R) K < p) →
    ∀ (a : ℤ) (H : ℕ) (drop b : ℤ),
    |Host20.cross a H drop b (extra C B R U) B X R - shellCross C B X R K U (fun q ↦ clippedErr a H drop q b)| ≤ 3*fee X R K c := by
  obtain ⟨c,hc,h⟩ := abs_raw_kept
  refine ⟨c,hc,fun {B X R K U} C hX hXR hBR hK ht a H drop b ↦ ?_⟩
  let S := extra C B R U
  let T := Icc 1 B
  let F : ℕ → ℝ := fun q ↦ clippedErr a H drop q b
  have hS : S⊆Icc 1 R := by
    intro m hm
    obtain ⟨hB,hR⟩ := mem_Ioc.1 (mem_filter.1 hm).1
    exact mem_Icc.2 ⟨by omega,hR⟩
  have hT : T⊆Icc 1 R := Icc_subset_Icc_right hBR
  have h1 := h hS hT hX hXR hK a H drop b
  have h2 := h hS hS hX hXR hK a H drop b
  have C1 (g : ℕ) (hg : g∈Icc 1 K) (r : ℕ) (hr : r∈Icc 1 K) :
      ∀j∈Icc 1 (jlen X R), Clean C (A1 X R B U) (j*(g*r)) :=
    clean_extra_Icc C X R B U _ (mem_Icc.1 hg).1 (mem_Icc.1 hr).1 (fun p hp ↦
      (max_le_max_left _ (max_le (mem_Icc.1 hg).2 (mem_Icc.1 hr).2)).trans_lt (ht p hp))
  have C0 (g : ℕ) (_ : g∈Icc 1 K) (r : ℕ) (_ : r∈Icc 1 K) (j : ℕ) (_ : j∈Icc 1 (jlen X R)) :=
    clean_base C X R B (j*(g*r))
  have hx := mem_extra_iff C X R B U
  have hb := mem_base_iff C X R B
  have hA (A : Arm) (D : Finset ℕ) (hD : ∀ d, Squarefree d → (d∈D ↔ Orth C A d))
      (he : A.mLo=X ∧ A.mHi=R) (hJ : A.dHi/(A.mLo+1) ≤ jlen X R)
      (ha : ∀g∈Icc 1 K,∀r∈Icc 1 K,∀j∈Icc 1 (jlen X R), Clean C A (j*(g*r))) :=
    kept_eq_frozen C (A1 X R B U) A S D X R K (jlen X R) (jlen X R) hx hD ⟨rfl,rfl⟩ he
      (extra_J X R B U) hJ C1 ha F
  change |raw a H drop b S T (largePairs X R) - kept R K (high S X R) (high T X R) F| ≤ _ at h1
  change |raw a H drop b S S (largePairs X R) - kept R K (high S X R) (high S X R) F| ≤ _ at h2
  rw [hA _ T hb ⟨rfl,rfl⟩ (base_J X R B hBR) C0] at h1
  rw [hA _ S hx ⟨rfl,rfl⟩ (extra_J X R B U) C1] at h2
  change |2 * raw a H drop b S T (largePairs X R) + raw a H drop b S S (largePairs X R) -
    (2*frozen C _ _ _ _ _ _ F + frozen C _ _ _ _ _ _ F)| ≤ _
  obtain ⟨hl1,hu1⟩ := abs_le.1 h1
  obtain ⟨hl2,hu2⟩ := abs_le.1 h2
  rw [abs_le]; constructor <;> linarith only [hl1,hu1,hl2,hu2]

#print axioms abs_cross
end
end Erdos970.Graft23
