import Submission.D.Locate
import Submission.D.Mosaic
import Submission.D.Linear
import Submission.D.Secant

/-! A local finite correspondence cannot support a dense family of the selected
unit triples, even with repeated labels if the equal-label subsystems split. -/
namespace Erdos104.D

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem no_patch {S : Set (Triple V)} (h : Patch S) : ¬ hasMany (InPatch S) := by
  rintro ⟨δ, hd, many⟩
  obtain ⟨D,hD,cover⟩ := make_mosaic h
  obtain ⟨η,he,find⟩ := locate hd hD
  apply no_hereditary
  refine ⟨η, he, fun n => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt ((n:ℝ)/η)
  have m : 0 < M := by exact_mod_cast lt_of_le_of_lt (show (0:ℝ) ≤ n/η by positivity) hM
  obtain ⟨R,hR⟩ := exists_nat_gt ((M:ℝ)/η)
  obtain ⟨ε,hε,tiny⟩ := tiny_split h R
  obtain ⟨t,mesh⟩ := cover ε hε
  obtain ⟨L,win⟩ := find M t m
  obtain ⟨E,sl,re,⟨a,b,c,mem,hs⟩,big,le⟩ := many L
  obtain ⟨mos,fine,sep⟩ := mesh a b c mem
  obtain ⟨F,hF,hl,hN,hf⟩ := win sl le big mos
  refine ⟨F,sl.sub hF,re.sub hF,?_,?_,hl⟩
  · rcases hf with ⟨hB,k,hk,hc⟩|hall
    · intro G hG h
      have hNG : N G ≤ N F := by
        unfold N
        gcongr <;> exact Finset.card_le_card (Finset.image_subset_image hG)
      by_cases hsame : ∀ e ∈ G, ∀ f ∈ G, paint a b c e = paint a b c f
      · exact hs G (hG.trans hF) hsame G (Finset.Subset.refl _) h
      apply tiny a b c (E := G) (hNG.trans (by exact_mod_cast hB.trans hR.le))
        (fun e he => mem e (hF (hG he))) _ hsame
      exact fun e he f hf => fine F hF k hk hc e (hG he) f (hG hf)
    · exact hs F hF (sep F hF hall)
  · rw [div_lt_iff₀ he, mul_comm] at hM
    exact_mod_cast hM.le.trans hN

end Erdos104.D
