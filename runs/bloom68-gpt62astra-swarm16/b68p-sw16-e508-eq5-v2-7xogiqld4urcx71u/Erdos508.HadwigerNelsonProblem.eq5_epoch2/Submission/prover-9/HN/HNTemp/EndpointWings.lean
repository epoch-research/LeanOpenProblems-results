import Submission.HN.HNTemp.RibbonTuning
import Submission.HN.HNTemp.RibbonDomain
import Submission.HN.HNTemp.GapAlternatives

/-! # Common two-sided ribbon sequence at every endpoint -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace HNRibbon

theorem ArcsNear.restrict {B : Set ℂ} {a b c d : ℝ} {f : ℝ → ℂ}
    (H : ArcsNear B a b f) (hl : a ≤ c) (hr : d ≤ b) : ArcsNear B c d f :=
  fun u v hu huv hv ε hε => H u v (hl.trans_lt hu) huv (hv.trans_le hr) ε hε

/-- Either sort of angular contact (isolated step or perfect/accumulating) yields
ONE shrinking sequence of widths and both long connected monochromatizable wings.
Its quadratic cutoff is uniform in the sequence and works in both orientations. -/
theorem exists_framed_wings {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (hK : (U ∪ V)ᶜ ⊆ closure U ∩ closure V) (hswap : Swaps rot60 U V)
    (b : Circle) (hb : b ∉ U ∪ V) (wide : ∃ w > (0:ℝ), ∀ t ∈ Ioo (-w) 0, b*Circle.exp t ∈ U) :
    ∃ L > (0:ℝ), ∃ K ≥ (0:ℝ), ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝[>] 0) ∧
      ∀ n β, sixty β → ArcsNear (TriLocus (inFrame b (oppositeSums U V)))
        (-L) (-(K*(s n)^2)) (arc β (s n)) := by
  classical
  obtain ⟨η,hη,hadm⟩ := exists_admits_rawAngles hswap b
  obtain ⟨w,hw,hleft⟩ := wide
  let P := rawAngles b U η
  let M := rawAngles b V η
  have hr : 0 < min w η := lt_min hw hη
  have hR : Ioo (-(min w η)) 0 ⊆ P := wide_rawAngles η hleft
  have hzero : (0:ℝ) ∈ closure M := (mem_closure_rawAngles (by simpa using hη : |(0:ℝ)| < η)).2 (by simpa using (hK hb).2)
  obtain ⟨a,ha,hMm⟩ | hgap := gap_alternatives (isOpen_rawAngles b hU η) (isOpen_rawAngles b hV η)
    (disjoint_rawAngles b hd η) hr hR hzero (fun x hx => boundary_rawAngles b hK
      (by rw [abs_of_pos hx.1]; exact hx.2.trans_le (min_le_right ..)))
  · let W := min a (min w η)
    have hW : 0 < W := lt_min ha hr
    have hP : Ioo (-W) 0 ⊆ P := Ioo_subset_Ioo_left (neg_le_neg (min_le_right ..)) |>.trans hR
    have hM : Ioo 0 W ⊆ M := Ioo_subset_Ioo_right (min_le_left ..) |>.trans hMm
    obtain ⟨K₁,k₁,L₁,l₁,H₁⟩ := isolated_wings (Or.inl rfl) (hadm (π/3) (Or.inl rfl)) hW hP hM
    obtain ⟨K₂,k₂,L₂,l₂,H₂⟩ := isolated_wings (Or.inr rfl) (hadm (-(π/3)) (Or.inr rfl)) hW hP hM
    let L := min L₁ L₂
    let K := max K₁ K₂
    have hL : 0 < L := lt_min l₁ l₂
    obtain ⟨s,_,hs,hs₀⟩ := exists_seq_strictAnti_tendsto' hL
    refine ⟨L,hL,K,k₁.le.trans (le_max_left ..),s,tendsto_nhdsWithin_iff.mpr
      ⟨hs₀,Eventually.of_forall (fun n => (hs n).1)⟩,?_⟩
    intro n β hβ
    rcases hβ with rfl|rfl
    · exact (H₁ _ ⟨(hs n).1,(hs n).2.trans_le (min_le_left ..)⟩).restrict
        (neg_le_neg (min_le_left ..)) (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)))
    · exact (H₂ _ ⟨(hs n).1,(hs n).2.trans_le (min_le_right ..)⟩).restrict
        (neg_le_neg (min_le_right ..)) (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
  · obtain ⟨L₁,l₁,H₁⟩ := nonisolated_wings (Or.inl rfl) (hadm (π/3) (Or.inl rfl)) hr hR
    obtain ⟨L₂,l₂,H₂⟩ := nonisolated_wings (Or.inr rfl) (hadm (-(π/3)) (Or.inr rfl)) hr hR
    let L := min L₁ L₂
    have hL : 0 < L := lt_min l₁ l₂
    obtain ⟨δ,_,hδ,hδ₀⟩ := exists_seq_strictAnti_tendsto' hL
    choose s hs e he hM hc using fun n => hgap (δ n) (hδ n).1
    have hsδ n : s n < δ n := (hs n).2.trans_le (min_le_left ..)
    have hsL n : s n < L := (hsδ n).trans (hδ n).2
    have hs₀ := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ₀
      (fun n => (hs n).1.le) (fun n => (hsδ n).le)
    refine ⟨L,hL,0,le_rfl,s,tendsto_nhdsWithin_iff.mpr
      ⟨hs₀,Eventually.of_forall (fun n => (hs n).1)⟩,?_⟩
    intro n β hβ
    simp only [zero_mul,neg_zero]
    rcases hβ with rfl|rfl
    · exact (H₁ _ ⟨(hs n).1, (hsL n).trans_le (min_le_left ..)⟩ (hc n) ⟨e n,he n,hM n⟩).restrict
        (neg_le_neg (min_le_left ..)) le_rfl
    · exact (H₂ _ ⟨(hs n).1, (hsL n).trans_le (min_le_right ..)⟩ (hc n) ⟨e n,he n,hM n⟩).restrict
        (neg_le_neg (min_le_right ..)) le_rfl

end HNRibbon
