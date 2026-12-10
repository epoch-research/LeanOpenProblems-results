import Submission.Proof.ComponentExcess
import Submission.Proof.InactiveGreedy

/-!
# Exact physical-square bridge

The context light count is identified with the once-counted `SquareKey` count
in `InactiveGreedy`, by counting its actual eight orientation fibers. Both
opposite pairs are outside B. No induced-square or four-set convention is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext Balance713
open scoped BigOperators Classical
namespace ActualLedger
noncomputable section
variable {V : Type*} [Fintype V]

lemma allowed_squareKey (B : SimpleGraph V) (u v a b : V) :
    InactiveGrid.Allowed B (squareKey (u,a) (b,v)) ↔
      ¬ B.Adj u v ∧ ¬ B.Adj a b := by
  simp [InactiveGrid.Allowed, squareKey, Sym2.mem_iff]

lemma ordered_square_iff (G B : SimpleGraph V) (u v a b : V) :
    (u ≠ v ∧ a ≠ b ∧ CrossLight G B u v a b) ↔
      IsSquare G (u,a) (b,v) ∧ InactiveGrid.Allowed B (squareKey (u,a) (b,v)) := by
  rw [allowed_squareKey]
  constructor
  · rintro ⟨huv,hab,hua,hub,hva,hvb,hBuv,hBab⟩
    exact ⟨⟨hua.ne,hub.ne,huv,hab,hva.ne.symm,hvb.ne.symm,
      hua,hvb.symm,hub,hva.symm⟩,hBuv,hBab⟩
  · rintro ⟨⟨_,_,huv,hab,_,_,hua,hbv,hub,hav⟩,hBuv,hBab⟩
    exact ⟨huv,hab,hua,hub,hav.symm,hbv.symm,hBuv,hBab⟩

lemma orderedLight_eq_orientation_sum (G B : SimpleGraph V) :
    orderedLight G B = ∑ p ∈ orientations G,
      if InactiveGrid.Allowed B (squareKey p.1 p.2) then 1 else 0 := by
  unfold orderedLight
  have he (u v a b : V) :
      (if u ≠ v ∧ a ≠ b ∧ CrossLight G B u v a b then (1:ℕ) else 0) =
      (if IsSquare G (u,a) (b,v) then
        if InactiveGrid.Allowed B (squareKey (u,a) (b,v)) then 1 else 0 else 0) := by
    simp only [ordered_square_iff,ite_and]
  simp_rw [he]
  simp only [orientations, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_comm

/-- Actual eight-to-one fiber count over the allowed physical square keys. -/
theorem orderedLight_eq_eight_L (G B : SimpleGraph V) :
    orderedLight G B = 8 * InactiveGrid.L G B := by
  rw [orderedLight_eq_orientation_sum]
  have hf (q : SquareKey V) (hq : q ∈ squares G) :
      ((orientations G).filter (fun p => squareKey p.1 p.2 = q)).card = 8 := by
    obtain ⟨⟨r,s⟩,hp,rfl⟩ := mem_image.mp hq
    have hs : IsSquare G r s := by simpa only [orientations,mem_filter,mem_univ,true_and] using hp
    rw [fiber_eq_orbit hs,orbit_card hs]
  have hsum := sum_fiberwise_of_maps_to'
    (s := orientations G) (t := squares G) (g := fun p => squareKey p.1 p.2)
    (fun p hp => mem_image_of_mem _ hp)
    (fun q => if InactiveGrid.Allowed B q then (1:ℕ) else 0)
  rw [← hsum]
  calc
    _ = ∑ q ∈ squares G, 8 * (if InactiveGrid.Allowed B q then (1:ℕ) else 0) := by
      apply sum_congr rfl
      intro q hq
      simp only [sum_const,smul_eq_mul,hf q hq]
    _ = 8 * InactiveGrid.L G B := by
      simp only [InactiveGrid.L,InactiveGrid.allowedSquares,card_eq_sum_ones,sum_filter,mul_sum]


/-- Equality of the exact two existing counts, not a normalization convention. -/
theorem lightCount_eq_L [DecidableEq V] (G B : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel B.Adj] :
    ActualContext.lightCount G B = InactiveGrid.L G B := by
  have he : orderedLight G B = 8 * InactiveGrid.L G B := by
    convert orderedLight_eq_eight_L G B using 1
    congr 1
  rw [ActualContext.lightCount,he]
  omega

/-- Ordered proper off-B outer pairs, unordered off-B root diagonal: exactly
four charges per physical square. All physical common roots are present. -/
theorem ordered_inactive_Fubini [DecidableEq V] [LinearOrder V] (I B : SimpleGraph V)
    [DecidableRel I.Adj] [DecidableRel B.Adj] :
    (∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ B.Adj u v then ActualContext.m I B u v else 0) =
      4 * InactiveGrid.L I B := by
  rw [ActualContext.ordered_light_charge,lightCount_eq_L]

end
end ActualLedger
