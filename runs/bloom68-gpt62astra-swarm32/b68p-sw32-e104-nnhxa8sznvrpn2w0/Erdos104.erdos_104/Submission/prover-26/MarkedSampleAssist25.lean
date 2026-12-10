import Submission.PairCapsAssist25
import Submission.MarkedSampler104
import Submission.CleanTwin104

/-! # Genuine three-role co-dense sampler for retained paired circle marks

The conditional complexities in the coordinate dictionaries never enter the count. The three
finite labels are the actual physical A, B, C. The joint field for C is produced by the
stage dictionary on C (so it can remember C and its mate with any desired ordering of axes).
The only separation used *here* is the properness at each retained site. No finite-cap inputs
and no injectivity of the twin or the opposite-center map are requested of the caller.
-/

namespace Erdos104.PairCapsAssist25
open MarkedSampler DenseSampling Filter

open scoped Classical in
/-- Use the original circles and three original image budgets. The masks need be subsets and
the marks proper only eventually. Their density is against `n²`, not the observed product. -/
theorem sampleMarks {I K J₁ J₂ J₃ : Type*} [Field K] [Finite J₁] [Finite J₂] [Finite J₃]
    {U : Ultrafilter I} (m : I → CleanTwin.Marks) (w : I → Finset P) (n : I → ℕ)
    (hn : ∀ᶠ i in U, 0 < n i) (hd : ∃ d : ℕ, ∀ᶠ i in U, n i ^ 2 ≤ d * (w i).card)
    (hw : ∀ᶠ i in U, w i ⊆ (m i).sites)
    (hb : ∀ᶠ i in U, ((m i).sites.image (m i).a).card ≤ n i ∧
      ((m i).sites.image (m i).b).card ≤ n i ∧ ((m i).sites.image (m i).c).card ≤ n i)
    (hp : ∀ᶠ i in U, ∀ q ∈ w i, (m i).a q ≠ (m i).c q ∧ (m i).b q ≠ (m i).c q)
    (x : I → P → J₁ → K) (y : I → P → J₂ → K) (z : I → P → J₃ → K) :
    ∃ T : SquareSample U n w hn, (∀ᶠ j : I × P in T.val, j.2 ∈ w j.1) ∧
      DisjointRoles T (features (fun i => (m i).a) x) (features (fun i => (m i).b) y) ∧
      DisjointRoles T (features (fun i => (m i).a) x) (features (fun i => (m i).c) z) ∧
      DisjointRoles T (features (fun i => (m i).b) y) (features (fun i => (m i).c) z) := by
  classical
  let a := fun i => (m i).a
  let b := fun i => (m i).b
  let c := fun i => (m i).c
  have h : ∀ᶠ i in U, Caps (w i) (n i) (a i) (b i) (c i) := by
    filter_upwards [hw,hb,hp] with i hW hB hP
    apply caps (w i) (m i).sites hW id (m i).a (m i).b (m i).c (n i)
      (Set.injOn_id _) hB _ _ id id id Function.injective_id Function.injective_id Function.injective_id
    · exact fun q hq => ⟨(m i).ab_ne q (hW hq),hP q hq⟩
    · exact fun q hq => ⟨(m i).unit_a q (hW hq), (dist_comm _ _).trans ((m i).unit_b q (hW hq)),
        (m i).unit_c q (hW hq)⟩
  let _ : DecidableEq P := fun _ _ => Classical.propDecidable _
  obtain ⟨d,hden⟩ := hd
  apply three_labels (K₁ := 2) (K₂ := 2) (K₃ := 2) a b c x y z
    ⟨d,by simpa [fiber] using hden⟩
  · exact h.mono fun i hi => by simpa only [roleRange_eq_image, pow_two] using Nat.mul_le_mul hi.width_a hi.width_b
  · exact h.mono fun i hi => by simpa only [roleRange_eq_image, pow_two] using Nat.mul_le_mul hi.width_a hi.width_h
  · exact h.mono fun i hi => by simpa only [roleRange_eq_image, pow_two] using Nat.mul_le_mul hi.width_b hi.width_h
  · exact (fiberBound_pair_iff a b 2).mpr (h.mono fun _ hi => hi.pair_ab)
  · exact (fiberBound_pair_iff a c 2).mpr (h.mono fun _ hi => hi.pair_ah)
  · exact (fiberBound_pair_iff b c 2).mpr (h.mono fun _ hi => hi.pair_bh)

end Erdos104.PairCapsAssist25
