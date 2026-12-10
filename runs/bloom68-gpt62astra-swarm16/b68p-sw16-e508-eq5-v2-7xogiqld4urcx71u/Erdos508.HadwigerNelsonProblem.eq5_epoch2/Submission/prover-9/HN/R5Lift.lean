import Submission.HN.R5Core
import Submission.HN.R5Angles
import Submission.HN.R5Match

/-! # No all-double measurable rim for a physical five-coloring

Displace all body vertices by the **same** small complex number, then rotate the
whole configuration. Every body/body edge is preserved exactly. At a transverse
rim/body incidence, use a local section of the two-unit sum map through the given
rim point. The area exclusion works at every section simultaneously for a generic
displacement and almost every rotation. As the displacement tends to zero, Haar
translation continuity makes all the section palettes agree with the desired rim
palettes on a positive measure of rotations. This realizes independent finite
lists, contradicting the certified 66-point obstruction. -/

noncomputable section
open Set Filter MeasureTheory ComplexConjugate
open scoped Real Topology
namespace R5Lift

open R5Scratch

/-- Properness in the ordinary (not almost-everywhere) unit-distance graph. -/
def Proper5 (c : ℂ → Fin 5) : Prop := ∀ a b, ‖a - b‖ = 1 → c a ≠ c b

/-- The measurable angular and two-sum constraints cannot hold for a common
all-double palette at a fixed physical root. No regularity assumption on the
actual coloring is required once the product-a.e. exclusion is given. -/
theorem no_all_double [MeasurableSpace Circle] [BorelSpace Circle]
    (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (x : ℂ) (c : ℂ → Fin 5) (hc : Proper5 c) (P : Circle → Set (Fin 5))
    (hf : R5Angles.CircleFacts μ x c P) : False := by
  classical
  let v (a : RimIncidence) := rimPoint a.1.1 a.2.1
  have hs (a : RimIncidence) : Tendsto (edgeLift a) (𝓝 0) (𝓝 (v a)) := by
    simpa only [(edgeLift_spec a).1, v] using (edgeLift_spec a).2.1.tendsto
  have hmatch := R5Match.eventually_exists_agreement_of_ae μ P hf.fibers v edgeLift hs
  obtain ⟨e, he, hphysical⟩ := HNSumNull.exists_translate_ae_rotate_sections
    μ (fun a : RimIncidence ↦ W a.1.2) edgeLift
    (eventually_all_edgeLifts.mono fun _ h a ↦ (h a).1)
    (P := fun _ z u ↦ c (x + z) ∉ P u) (fun _ ↦ hf.sumMap) hmatch
  let R := R5Angles.R
  have hpos : ∀ᵐ t ∂μ, ∀ i (hi : i.val < 18),
      (∃ a ∈ P (t * rimPoint i hi), ∃ b ∈ P (t * rimPoint i hi), a ≠ b) ∧
      Disjoint (P (t * rimPoint i hi)) (P (R * (t * rimPoint i hi))) := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i.val < 18
    · filter_upwards [(measurePreserving_mul_right μ (rimPoint i hi)).quasiMeasurePreserving.ae
        (hf.double.and hf.step)] with t ht _
      exact ht
    · exact ae_of_all μ (fun _ hi' ↦ False.elim (hi hi'))
  obtain ⟨t, ht, hinc, hrim⟩ := he _ (hphysical.and hpos)
  let z (i : Fin 66) := x + (t : ℂ) * (W i + e)
  let A (i : Fin 66) : Set (Fin 5) := if hi : i.val < 18 then P (t * rimPoint i hi) else {c (z i)}
  have rimA (i : Fin 66) (hi : i.val < 18) : A i = P (t * rimPoint i hi) := dif_pos hi
  have bodyA (i : Fin 66) (hi : 18 ≤ i.val) : A i = {c (z i)} := dif_neg (not_lt.mpr hi)
  have twoA (i : Fin 66) (hi : i.val < 18) : ∃ a ∈ A i, ∃ b ∈ A i, a ≠ b := by
    rw [rimA i hi]; exact (hrim i hi).1
  apply no_r5_complex_lists_of_cases A _ twoA
  · intro i j _ hi hj hd
    rw [bodyA i hi, bodyA j hj, Set.disjoint_singleton_left, Set.mem_singleton_iff]
    apply hc
    calc
      ‖z i - z j‖ = ‖(t:ℂ) * (W i - W j)‖ := by congr 1; dsimp [z]; ring
      _ = ‖W j - W i‖ := by rw [norm_mul, Circle.norm_coe, one_mul, norm_sub_rev]
      _ = 1 := hd
  · intro i j hi hj hd hn
    rw [rimA i hi, bodyA j hj, Set.disjoint_singleton_right]
    have hij : i < j := (show i.val < j.val from lt_of_lt_of_le hi hj)
    let a : RimIncidence := ⟨(i,j),hi,Or.inl ((mem_complexEdges_iff i j).mpr ⟨hij,hd,hn⟩)⟩
    have ha := hinc a
    rw [ht a] at ha
    exact ha
  · intro i j _ hi hj hjr
    rw [rimA i hi, rimA j hj]
    rcases hjr with h|h
    · convert (hrim i hi).2 using 1; rw [h]; dsimp [R,R5Angles.R]; ac_rfl
    · have hh : rimPoint i hi = R * rimPoint j hj := by
        rw [h, Circle.exp_neg]; dsimp [R,R5Angles.R]; simp
      convert (hrim j hj).2.symm using 1; rw [hh]; ac_rfl
  · intro i
    by_cases hi : i.val < 18
    · obtain ⟨a,ha,_⟩ := twoA i hi; exact ⟨a,ha⟩
    · rw [bodyA i (le_of_not_gt hi)]; exact Set.singleton_nonempty _

open scoped HNSumNull in
/-- A version in real-angle coordinates on the conventional turn `(-π,π]`. -/
theorem no_all_double_angles (x : ℂ) (c : ℂ → Fin 5) (hc : Proper5 c)
    (P : ℝ → Finset (Fin 5)) (hP : AEMeasurable P R5Angles.m)
    (h2 : ∀ᵐ t ∂ R5Angles.m, 2 ≤ (P t).card)
    (hsum : ∀ᵐ p ∂ R5Angles.m.prod R5Angles.m,
      c (x + (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) ∉ P p.1)
    (hstep : ∀ᵐ t ∂ R5Angles.m,
      Disjoint (P t) (P (R5Angles.argCircle (Circle.exp (t + π / 3))))) : False := by
  exact no_all_double HNSumNull.circleHaar x c hc _
    (R5Angles.circlePalette_finset_spec HNSumNull.circleHaar x c P hP h2 hsum hstep)

#print axioms no_all_double
#print axioms no_all_double_angles
end R5Lift
