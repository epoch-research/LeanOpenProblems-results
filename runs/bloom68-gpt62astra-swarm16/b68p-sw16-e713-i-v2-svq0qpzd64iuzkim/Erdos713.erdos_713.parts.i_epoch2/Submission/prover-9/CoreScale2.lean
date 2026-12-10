import Submission.RichBip

/-! # Pass from a rich-spine graph to its support-regular bipartite core -/

namespace E713.RichBip
open Finset SimpleGraph
open scoped Classical

/-- The packed branch yields this core even if the host has many isolates. Palette
assignments restrict along `J ≤ J₀`, while the ambient marked graph stays unchanged. -/
theorem exists_sqrt_core {n : ℕ} {J₀ G : SimpleGraph (Fin n)} (h0 : J₀ ≤ G)
    (he : 8*(n:ℝ)*Real.sqrt n ≤ #J₀.edgeFinset) :
    ∃ J : SimpleGraph (Fin n), J ≤ J₀ ∧ J.IsBipartite ∧ J.maxDegree ≤ G.maxDegree ∧
      2*(n:ℝ)*Real.sqrt n ≤ #J.edgeFinset ∧ 4*(n:ℝ)*Real.sqrt n ≤ Fintype.card J.Dart ∧
      ∀ a ∈ J.support, 2*Real.sqrt n ≤ J.degree a := by
  obtain ⟨B,J,h⟩ := exists_rich_pair J₀
  have hq : (#J₀.edgeFinset:ℝ) ≤ 4*#J.edgeFinset := by exact_mod_cast h.quarter
  have hde : 2*(n:ℝ)*Real.sqrt n ≤ #J.edgeFinset := by linarith only [hq,he]
  refine ⟨J,h.le,h.bipartite,h.maxDegree_le.trans ?_,hde,?_,?_⟩
  · exact J₀.maxDegree_le_of_forall_degree_le _ fun a => (J₀.degree_le_of_le (v:=a) h0).trans (G.degree_le_maxDegree a)
  · rw [J.dart_card_eq_twice_card_edges]
    push_cast
    linarith only [hde]
  · intro a ha
    have hd : 8*Real.sqrt n*Fintype.card (Fin n) ≤ #J₀.edgeFinset := by
      simp only [Fintype.card_fin]
      convert he using 1; ring
    linarith only [h.degree_lower_of_density hd ha]

end E713.RichBip
