import Submission.Proof.Work.NegRootExit13
import Submission.Proof.Work.NegMixedRoot13
import Submission.Proof.Work3.FoldedForest

/-! # The negative root cuts as a folded-forest capture

One common schedule controls *only* the mixed strict leaves; red walls and nonpositive
witness scenes have unrestricted finite same-scale fanout. All limits, including the
blue product-wall degree, are fixed before the good parent is given. -/

noncomputable section
namespace Erdos1083.NegForest13
open NegRootExit13 NegMixedRoot13 NegConeRows13 NegRoute13 NegConeFirst13
open PolarClaims5 FoldedForest Finset MixedSchedule
open scoped Classical
set_option maxHeartbeats 1800000
variable {A B : ℕ}


theorem captures (hA : 2 ≤ A) (hAB : A ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Captures (Family A B) ε (full (Family A B)) (Exit hA hAB) := by
  intro _ τ hτ
  obtain ⟨C₁,C₂,d,S₀,t,s,run⟩ := capture A B hA hAB ε (τ/2) hε (by positivity)
  let q : PolarForest32.Limits := {
    M := s.M, strictMax := (C₁+1)*(2*C₂)*s.T^s.H
    wallMax := t + (fanout A t) + 1, nextFmt := (C₁+1)*s.U^s.H*d*s.V
    Rmin := s.Rmin, frac := 1/2, frac_pos := by norm_num, A := S₀, A_nonneg := Nat.cast_nonneg _ }
  refine ⟨q,fun i hi E he _ ↦ ?_⟩
  obtain ⟨G,x,y,grade,c,j,hj,applyCut⟩ := run i hi
  obtain ⟨o⟩ := applyCut E he
  let Z := passData grade c
  let J := (↑o.first.T ⊕ ↑o.first.R.keys) ⊕ Unit
  let red (z : o.first.T) := onRows E (o.first.P.rows (.wall z))
  let scene (k : ↑o.first.R.keys) := o.first.R.piece k.val
  let blue := o.second.wallEdges
  let lower : J → Finset (Pair i) := Sum.elim (Sum.elim red scene) fun _ ↦ blue
  let num := (Fintype.equivFin J).symm
  have hsub : negMask o.first.P ⊆ (Family A B).flags i := fun _ hz ↦ he ((mem_negMask _).mp hz).1
  have el (k : J) : lower k ⊆ (Family A B).flags i := by
    rcases k with (z | k) | k
    · exact fun _ hz ↦ he (mem_onRows.mp hz).1
    · exact fun _ hz ↦ hsub (o.first.R.mem_piece.mp hz).choose
    · exact fun _ hz ↦ he ((o.second.mem_wallEdges _).mp hz).1
  have route (k : J) : Exit hA hAB q.nextFmt i (lower k) := by
    rcases k with (z | k) | k
    · apply Exit.red Z z.val
      intro w hw
      have hz := o.first.P.wall_hit (mem_onRows.mp hw).2
      simpa [vertex, Z, passData] using hz
    · exact Exit.scene Z _ hsub o.first.R k.val
    · exact Exit.blue Z _ o.second.nonzero o.second.degree_le (fun w hw ↦ ((o.second.mem_wallEdges _).mp hw).2)
  refine ⟨{ ns := o.second.ns, strict := o.second.leaves, ns_le := o.second.ns_le,
            nw := Fintype.card J, lower := lower ∘ num, nw_le := ?_, eligible := fun k ↦ el _, routed := fun k ↦ route _,
            cover := ?_, packing := ?_ }⟩
  · change Fintype.card ((↑o.first.T ⊕ ↑o.first.R.keys) ⊕ Unit) ≤ t + fanout A t + 1
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_unit]
    exact Nat.add_le_add_right (Nat.add_le_add o.first.tests o.first.count) _
  · have sumSc : (∑ k : o.first.R.keys, (scene k).card) = ∑ k ∈ o.first.R.keys, (o.first.R.piece k).card :=
      (sum_subtype o.first.R.keys (fun _ ↦ Iff.rfl) (fun k ↦ (o.first.R.piece k).card)).symm
    have hs : (∑ k, ((lower ∘ num) k).card) =
        (∑ z : o.first.T, (red z).card) + (∑ k ∈ o.first.R.keys, (o.first.R.piece k).card) + blue.card := by
      calc (∑ k, ((lower ∘ num) k).card) = ∑ k : J, (lower k).card := num.sum_comp (fun k ↦ (lower k).card)
        _ = _ := by
          unfold J lower
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sumSc]
          simp
    have count : E.card ≤ S₀ + 2*((∑ k, ((lower ∘ num) k).card) + ∑ l, (o.second.leaves l).E.card) := by
      rw [hs]; exact o.retained
    have hr : (E.card : ℝ) ≤ S₀ + 2*((∑ k, (((lower ∘ num) k).card : ℝ)) + ∑ l, ((o.second.leaves l).E.card : ℝ)) := by
      exact_mod_cast count
    have parent : 1 ≤ price A B i.R ε := Real.one_le_rpow (by exact_mod_cast i.R_one) (by positivity)
    have direct : (S₀ : ℝ) ≤ S₀ * price A B i.R ε := le_mul_of_one_le_right (Nat.cast_nonneg _) parent
    change (1/2 : ℝ) * E.card ≤ (S₀ : ℝ)*price A B i.R ε + _ + _
    linarith only [hr,direct,Nat.cast_nonneg (α:=ℝ) S₀]
  · change _ ≤ (1/2 : ℝ)*τ*price A B i.R ε
    rw [one_div_mul_eq_div]; exact o.second.packing



theorem change_exits (hA : 2 ≤ A) (hAB : A ≤ B) {ε : ℝ} (hε : 0 < ε) {L : Mask (Family A B)}
    (receipt : ∀ d, ∃ D, ∀ i E, E ⊆ (Family A B).flags i → Exit hA hAB d i E → L D i E) :
    Captures (Family A B) ε (full (Family A B)) L := by
  intro d τ hτ
  obtain ⟨q,go⟩ := captures hA hAB hε d τ hτ
  obtain ⟨D,tag⟩ := receipt q.nextFmt
  refine ⟨{q with nextFmt := D},fun i hi E he hh ↦ ?_⟩
  obtain ⟨s⟩ := go i hi E he hh
  exact ⟨{s with routed := fun k ↦ tag _ _ (s.eligible k) (s.routed k)}⟩

end Erdos1083.NegForest13
