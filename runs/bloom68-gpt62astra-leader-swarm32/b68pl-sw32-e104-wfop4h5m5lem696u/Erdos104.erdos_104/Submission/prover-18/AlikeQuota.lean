import Submission.AlikeCommon
import Submission.AlikeLevels
import Submission.AlikeAffine
import Submission.AlikeDiffuse

/-! # Complete finite alternative for coincident fixed-radius score profiles

All numerical constants are independent of the field and value group. The
constant in the common-position alternative is also independent of the
requested cutoff `h` on its size. No injection of off-mask labels, disjointness
between roles, or nonvanishing condition on a score tested off a mark is used.
-/

namespace Erdos104.AlikeQuota

open Finset FixedSpokes PolarScores
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Density loss prior to the hereditary cut. -/
def preCost (j d : ℕ) : ℕ := 2 * commonCost j d

/-- Denominator in the allowance for each residual control level. -/
def levelDen (j d : ℕ) : ℕ := SiteChordPeak.dilution (preCost j d) d

/-- Density loss on the particular crossing cut. -/
def cutCost (j d : ℕ) : ℕ := 8 * preCost j d * (levelDen j d)^2

/-- Cost of the common-position alternative; independent of `h`. -/
def highCost (j d : ℕ) : ℕ := max (levelCost (commonCost j d) (levelDen j d)) (affineCost (cutCost j d) d)

def lowCost (j d : ℕ) : ℕ := 8 * cutCost j d

def scalarCap (j d h : ℕ) : ℕ := testBound (cutCost j d) d h

def nextSize (j d h : ℕ) : ℕ := max (h+1) (levelDen j d)

variable {F Γ E A B C : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- The original two majority sites in each mark have identical residual
records; they need not start with a record common to all the marks. Produce a
large balanced common-position subfamily, or a dense bounded-fiber scalar
roster on the actual heterogeneous site and mark labels. -/
theorem extract (v : Valuation F Γ) (S : Finset E) (a : E → A) (b : E → B) (c : E → C)
    (x : A → F × F) (y : B → F × F) (z : C → F × F) (q : E → F × F)
    {n j d : ℕ} (h : ℕ) (size : nextSize j d h ≤ n) (wn : width S b c a ≤ n) (rich : n^2 ≤ j*S.card)
    (bc : Cap S b c d) (ca : Cap S c a d) (ba : Cap S b a d)
    (iy : Set.InjOn y (S.image b)) (iz : Set.InjOn z (S.image c))
    (norm : ∀ e ∈ S, Normalized v (x (a e)) (y (b e)) (z (c e)) (q e))
    (alike : ∀ e ∈ S, FixedScores.Alike v (y (b e)) (z (c e))) :
    ∃ N ⊆ S, (h^2 < highCost j d * N.card ∧ (width N b c a)^2 ≤ highCost j d * N.card ∧
      CommonPosition v N b c y z q) ∨
      (n^2 ≤ lowCost j d * N.card ∧ ∃ t : A → Residue v, Nonempty (ScalarRoster N b c a t (scalarCap j d h))) := by
  classical
  have hh : h<n := (le_max_left ..).trans size
  have big : levelDen j d ≤ n := (le_max_right ..).trans size
  have den : 0<levelDen j d := SiteChordPeak.dilution_pos ..
  have hn : 0<n := den.trans_le big
  let α (i : A) := red v (x i).1
  obtain ⟨T,hTS,χ,mT,sites⟩ := common S a b c (point v ∘ y) (point v ∘ z) hn wn rich bc
    (fun e he ↦ (alike e he).2)
  have wT := (width_mono hTS b c a).trans wn
  have nA := (max_le_iff.mp (max_le_iff.mp wT).2).2
  obtain ⟨M,hMT,heavy | light⟩ := levels T a α hn nA mT (levelDen j d) den
  · obtain ⟨mM,α₀,hlev⟩ := heavy
    have hMS := hMT.trans hTS
    have upper : n^2 ≤ highCost j d * M.card := mM.trans (Nat.mul_le_mul_right _ (le_max_left ..))
    exact ⟨M,hMS,Or.inl ⟨(Nat.pow_lt_pow_left hh (by decide : 2≠0)).trans_le upper,
      (Nat.pow_le_pow_left ((width_mono hMS b c a).trans wn) 2).trans upper,
      common_position_of_level v M a b c x y z q (fun e he ↦ norm e (hMS he))
        (fun e he ↦ sites e (hMT he)) hlev⟩⟩
  · obtain ⟨mM,thin⟩ := light
    have hMS := hMT.trans hTS
    obtain ⟨K,hKM,mK,u,w,hit⟩ := separated_cut v M a b c x y z q χ ((width_mono hMS b c a).trans wn) mM
      (FixedScores.cap_restrict bc hMS) (FixedScores.cap_restrict ca hMS) (FixedScores.cap_restrict ba hMS)
      (iy.mono (by exact image_subset_image hMS)) (iz.mono (by exact image_subset_image hMS))
      (fun e he ↦ norm e (hMS he)) (fun e he ↦ (alike e (hMS he)).1) (fun e he ↦ sites e (hMT he)) big thin
    have hKS := hKM.trans hMS
    obtain ⟨N,hNK,high | low⟩ := post_cut_affine v K a b c x y z q χ u w h ((width_mono hKS b c a).trans wn) mK
      (FixedScores.cap_restrict bc hKS) (FixedScores.cap_restrict ca hKS) (FixedScores.cap_restrict ba hKS)
      (fun e he ↦ norm e (hKS he)) (fun e he ↦ sites e (hMT (hKM he))) hit
    · obtain ⟨hm,hw,pos⟩ := high
      have inc : affineCost (cutCost j d) d * N.card ≤ highCost j d * N.card := Nat.mul_le_mul_right _ (le_max_right ..)
      exact ⟨N,hNK.trans hKS,Or.inl ⟨hm.trans_le inc,hw.trans inc,pos⟩⟩
    · exact ⟨N,hNK.trans hKS,Or.inr ⟨low.1,_,low.2⟩⟩

/-- Changing the normalized coordinates by a nonsingular fixed-spoke chart
preserves any participating-roster injectivity hypothesis for `extract`. -/
theorem frame_injective {s u w : F} (hs : s≠0) : Function.Injective (FixedSpokes.frame s u w) := by
  intro p q eq
  have hx : (p.1-u)/s=(q.1-u)/s := congrArg Prod.fst eq
  have hy : (p.2-w)*s=(q.2-w)*s := congrArg Prod.snd eq
  exact Prod.ext (sub_left_inj.mp ((div_left_inj' hs).mp hx)) (sub_left_inj.mp (mul_right_cancel₀ hs hy))

end Erdos104.AlikeQuota
