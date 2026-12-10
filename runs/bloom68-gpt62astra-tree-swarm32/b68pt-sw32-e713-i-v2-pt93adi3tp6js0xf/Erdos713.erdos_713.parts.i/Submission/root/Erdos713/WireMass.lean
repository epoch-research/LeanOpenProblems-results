import Submission.Erdos713.WireException
import Submission.Erdos713.WalkTuples
import Submission.Erdos713.WalkRepeat
/-! # Total unsafe endpoint mass in a bounded degree graph -/
open SimpleGraph Finset
namespace Erdos713.BoolNet
open scoped Classical
open Lac713.WalkTuples
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type*} [Fintype V]

theorem wireEnds_walks (G : SimpleGraph V) (k : ℕ) (x y : V) :
    (wireWalks G k).filter (fun p => wireEnds k p=(x,y)) = walks G (2*k+1) x y := by
  classical
  ext p
  rw [mem_walks]
  simp [wireWalks,wireEnds,wireIsWalk,IsWalk]

theorem wirePins (G : SimpleGraph V) (k D : ℕ) (hD : ∀ x, G.degree x ≤ D)
    (x y z : V) (i : Fin (2*k)) : ((wireWalks G k).filter
      (fun p => wireEnds k p = (x,y) ∧ wireAt k p i = z)).card ≤ D^(2*k-1) := by
  classical
  rw [← filter_filter,wireEnds_walks]
  have h := card_walks_pinInterior_le' G (2*k+1) (i.val+1) (by omega) (by have := i.isLt; omega) D hD x z y
  convert! h using 2

private lemma wireRep (G : SimpleGraph V) (k D : ℕ) (hD : ∀ x, G.degree x ≤ D) :
    ((wireWalks G k).filter (fun p => ¬Function.Injective p)).card ≤
      (2*k+2)^2 * Fintype.card V * D^(2*k) := by
  classical
  convert! tWalk_noninj_card_le G hD (2*k+1) using 2
  ext w; simp [wireWalks,tWalk,wireIsWalk]

theorem wireTurnHits (G : SimpleGraph V) (k T D : ℕ) (hD : ∀ x, G.degree x ≤ D) (j : Fin k) :
    ((wireWalks G k).filter (fun p => ¬wireIsTurn G k T p j)).card ≤
      (T+T^2)*(Fintype.card V)^2*D^(2*k-1) := by
  classical
  let C (a b : V) := (turnCN G a b).filter fun u => ¬goodTurn G T a u b
  have hi : 2*j.val+2 ≤ 2*k+1 := by have := j.isLt; omega
  refine le_trans (card_turnFamily_le G (2*k+1) (2*j.val) hi D hD C _ ?_) ?_
  · intro w hw
    obtain ⟨hp,hb⟩ := mem_filter.mp hw
    have ha := (mem_filter.mp hp).2
    have h₁ := ha (⟨2*j.val,by have := j.isLt; omega⟩ : Fin (2*k+1))
    have h₂ := ha (⟨2*j.val+1,by have := j.isLt; omega⟩ : Fin (2*k+1))
    exact ⟨ha,mem_filter.mpr ⟨turnCN_mem.mpr ⟨h₁,h₂.symm⟩,hb⟩⟩
  · change badTurnCount G T * D^(2*k+1-2) ≤ _
    rw [show 2*k+1-2=2*k-1 by omega]
    exact Nat.mul_le_mul_right _ (badTurnCount_le G T)

/-- Almost all walks have routable endpoints at density above the `sqrt n` scale.
The two terms count contributions from bad turns/prescribed internal vertices and
from repeated vertices respectively. -/
theorem wireMass (G : SimpleGraph V) (k T D : ℕ) (hD : ∀ x, G.degree x ≤ D) :
    (∑ x, ∑ y, (if ¬wireSafe G k T x y then 1 else 0) * (G.adjMatrix ℕ ^ (2*k+1)) x y) ≤
      ((2*k+2)^2 + k*(T+T^2) + (2*k)*T) *
        ((Fintype.card V)^2 * D^(2*k-1) + Fintype.card V * D^(2*k)) :=
  wireException G k T D (fun x y => (congrArg Finset.card (wireEnds_walks G k x y)).trans
    (card_walks_eq G (2*k+1) x y)) (wireRep G k D hD) (wireTurnHits G k T D hD) (wirePins G k D hD)
end Erdos713.BoolNet
