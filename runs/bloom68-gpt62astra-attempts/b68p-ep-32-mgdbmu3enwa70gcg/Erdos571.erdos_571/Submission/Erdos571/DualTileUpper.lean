import Submission.Erdos571.DualTileFrame
import Submission.Erdos571.DualLiftCount

/-! Forgetting marks: slot the vertices of an arbitrary host into two parts,
retaining at least a quarter of its edges, and use the empty lists. A
constant-factor cut suffices; there is no almost-regularity assumption here. -/
namespace E571Work.Dual
open SimpleGraph Finset
noncomputable section
open scoped Classical
variable {V : Type} (G : SimpleGraph V)

private def cutHost (side : V → Bool) : Host V Unit where
  G := { Adj := fun x y ↦ G.Adj x y ∧ side x ≠ side y
         symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
         loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  side := side
  proper := fun h ↦ h.2
  marks _ _ := ∅
  symm _ _ := rfl

private lemma cut_exists [Fintype V] [DecidableRel G.Adj] : ∃ side : V → Bool,
    G.edgeFinset.card ≤ 4 * Nat.card (cutHost G side).G.edgeSet := by
  let ok (e : Sym2 V) (g : V → Bool) := e ∈ (cutHost G g).G.edgeSet
  obtain ⟨g,Y,_,hc,hY⟩ := Lift.exists_slots G.edgeFinset 2 ok (by
    intro e; induction e using Sym2.inductionOn with | _ x y =>
      intro he; have h : G.Adj x y := G.mem_edgeFinset.mp he
      refine ⟨{x,y},fun v ↦ decide (v=y),card_le_two,?_⟩
      intro g hg; refine ⟨h,?_⟩
      simp [hg x (by simp),hg y (by simp),h.ne])
  have hsub : Y ⊆ (cutHost G g).G.edgeFinset := fun e he ↦ (cutHost G g).G.mem_edgeFinset.mpr (hY e he)
  refine ⟨g,?_⟩; rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet]
  exact (by simpa using hc : G.edgeFinset.card ≤ 4*Y.card).trans (Nat.mul_le_mul_left _ (card_le_card hsub))

end
end E571Work.Dual

namespace E571Work.Tile
open E571Work.Dual SimpleGraph Filter Asymptotics
noncomputable section
open scoped Classical

/-- The ordinary, unmarked extremal bound for precisely the graph whose
frame was forced (all finite simple graphs, not just bipartite hosts). -/
theorem upper_of_robust {a c r t : ℕ} (P : Tile a c r) {δ : ℝ} (hr : Robust (P.powerFrame t) δ) :
    IsBigO atTop (fun n : ℕ ↦ (extremalNumber n (P.power t) : ℝ)) (fun n : ℕ ↦ (n:ℝ)^(1+δ)) := by
  obtain ⟨C,hC,force⟩ := hr 0 0
  apply IsBigO.of_bound (4*C) <| .of_forall fun n ↦ ?_
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))).mpr
  intro G _ hf; by_contra! he
  obtain ⟨g,hg⟩ := cut_exists G
  let H := cutHost G g
  have h₁ : (G.edgeFinset.card:ℝ) ≤ 4 * (Nat.card H.G.edgeSet : ℝ) := by exact_mod_cast hg
  have hb : Bounded H 0 0 := by simp [H,cutHost,Bounded]
  obtain ⟨f,hi,_,ha,_⟩ := force H hb (by rw [Fintype.card_fin]; linarith)
  apply hf
  refine ⟨⟨⟨f,?_⟩,hi⟩⟩
  intro x y h
  rcases h.2 with ⟨i,e,rfl,rfl⟩|⟨i,e,rfl,rfl⟩
  · exact (ha (i,e)).1
  · exact (ha (i,e)).1.symm

end
end E571Work.Tile
