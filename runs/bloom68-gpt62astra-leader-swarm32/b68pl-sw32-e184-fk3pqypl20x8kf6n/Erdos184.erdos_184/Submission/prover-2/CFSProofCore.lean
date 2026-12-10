import Submission.CFSData
import Submission.CFSLayers
import Submission.CFSRoute

/-! # A strong expander has a small and robust reservoir -/

open SimpleGraph
namespace Erdos184.CFSPrep
open CFSNum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem of_cut {s A : ℕ} (h : Setup (Fintype.card V) A s)
    (hcut : ∀ S : Finset V, s * min S.card (Finset.univ\S).card ≤
      (G.interedges S (Finset.univ\S)).card) : Nonempty (SampledLevels G A) := by
  have nlarge : 1 < Fintype.card V := by
    have hp := cap h (d:=1) (by decide)
    rw [pow_one] at hp
    have := h.largeA
    omega
  apply prepare_levels G h hcut
  exact CFS.exists_levels G _ _ (candidate_pos h) nlarge (candidate_gap h) hcut

theorem one_query {s A : ℕ} (h : Setup (Fintype.card V) A s) (S : SampledLevels G A)
    (y x : V) (hy : y ∉ S.U) (hx : x ∉ S.U) (ne : y ≠ x)
    (Z : Finset V) (F : Finset (Sym2 V)) (hz : Z.card ≤ forbCap (Fintype.card V) A)
    (hf : ∀ v : V, (F.filter (fun e => v ∈ e)).card ≤ 2*(loadCap (Fintype.card V) A + 6)) :
    ∃p : G.Walk y x, p.IsPath ∧ 2 ≤ p.length ∧ p.length < routeLimit A ∧
      (∀v ∈ p.support, v ≠ y → v ≠ x → v ∈ S.U ∧ v ∉ Z) ∧ ∀e∈p.edges, e∉F := by
  have hr := (clipped_oracle_bounds h).2
  have hl := level_limit h
  obtain ⟨p,hp,lp1,lp2,hs,he⟩ := CFS.route_of_hits G (S.lev x)
    (S.maxLevel x) (S.onlyRoot x) (S.one x) S.U Z hy hx ne (S.many x) F hf
    ((Nat.add_le_add_right hz _).trans_lt hr)
  exact ⟨p,hp,lp1,by omega,hs,he⟩

end Erdos184.CFSPrep
