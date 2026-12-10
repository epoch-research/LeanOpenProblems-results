import Submission.Proof.Gibbs713
import Submission.Proof.BalanceEntry
import Submission.Proof.SectorPayment
import Submission.Proof.WeakSampling

/-! Definitional identifications of the independently rebuilt actual-square APIs.
No surrogate square set, root reservoir, or physical edge is introduced. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def toGibbs {G : SimpleGraph V} (w : Balance713.SquareWeight G) : Gibbs713.SquareWeight G :=
  ⟨w.weight,w.nonneg⟩
def toBalance {G : SimpleGraph V} (w : Gibbs713.SquareWeight G) : Balance713.SquareWeight G :=
  ⟨w.weight,w.nonneg⟩
def toSector {G : SimpleGraph V} (w : Balance713.SquareWeight G) : Sector713.SquareWeight G :=
  ⟨w.weight,w.nonneg⟩

@[simp] theorem toGibbs_mass {G : SimpleGraph V} (w : Balance713.SquareWeight G) :
    (toGibbs w).mass = w.mass := rfl
@[simp] theorem toGibbs_load {G : SimpleGraph V} (w : Balance713.SquareWeight G) (r : V × V) :
    (toGibbs w).load r = w.load r := rfl
@[simp] theorem toGibbs_edgeLoad {G : SimpleGraph V} (w : Balance713.SquareWeight G) (e : Sym2 V) :
    (toGibbs w).edgeLoad e = w.edgeLoad e := rfl
@[simp] theorem toBalance_mass {G : SimpleGraph V} (w : Gibbs713.SquareWeight G) :
    (toBalance w).mass = w.mass := rfl
@[simp] theorem toBalance_load {G : SimpleGraph V} (w : Gibbs713.SquareWeight G) (r : V × V) :
    (toBalance w).load r = w.load r := rfl
@[simp] theorem toBalance_edgeLoad {G : SimpleGraph V} (w : Gibbs713.SquareWeight G) (e : Sym2 V) :
    (toBalance w).edgeLoad e = w.edgeLoad e := rfl
@[simp] theorem toBalance_beta {G : SimpleGraph V} (w : Gibbs713.SquareWeight G) :
    (toBalance w).beta = w.beta := rfl
@[simp] theorem toSector_mass {G : SimpleGraph V} (w : Balance713.SquareWeight G) :
    (toSector w).mass = w.mass := rfl
@[simp] theorem toSector_edgeLoad {G : SimpleGraph V} (w : Balance713.SquareWeight G) (e : Sym2 V) :
    (toSector w).edgeLoad e = w.edgeLoad e := rfl
@[simp] theorem toSector_q {G : SimpleGraph V} (w : Balance713.SquareWeight G) (p : Sym2 V) (v : V) :
    (toSector w).q p v = w.q p v := rfl
@[simp] theorem toSector_demand {G : SimpleGraph V} (w : Balance713.SquareWeight G) (p : Sym2 V) :
    (toSector w).demand p = w.demand p := rfl

theorem q_le_beta_load {G : SimpleGraph V} (w : Balance713.SquareWeight G) (x z v : V) :
    w.q s(x,z) v ≤ w.beta * w.edgeLoad s(x,v) := by
  have h := w.stepPin_le_beta (x,v) 1 z
  rw [w.stepPin_eq_rootMass_div,w.rootMass_last_q] at h
  rw [← w.edgeLoad_mk (x,v)] at h
  by_cases he : w.edgeLoad s(x,v) = 0
  · rw [he,mul_zero]
    exact (w.q_le_edgeLoad x z v).trans_eq he
  · have hp := lt_of_le_of_ne (w.edgeLoad_nonneg s(x,v)) (Ne.symm he)
    exact (div_le_iff₀ hp).mp h

theorem squares_weak (G : SimpleGraph V) : Gibbs713.squares G = WeakSector.squares G := rfl

theorem edges_weak {G : SimpleGraph V} {q : Gibbs713.SquareKey V}
    (hq : q ∈ Gibbs713.squares G) : Gibbs713.squareEdges G q = WeakSector.squareEdges q := by
  obtain ⟨r,s,hs,rfl⟩ := Gibbs713.mem_squares_iff.mp hq
  rw [Gibbs713.squareEdges_key hs]
  exact (WeakSector.squareEdges_key r s).symm

theorem avoids_weak (B : Finset (Sym2 V)) (q : Gibbs713.SquareKey V) :
    Gibbs713.Avoids B q ↔ WeakSector.allowedKey (B : Set (Sym2 V)) q := by
  induction q using Sym2.inductionOn with
  | _ p r => simp [Gibbs713.Avoids,WeakSector.allowedKey]

theorem pairCodeg_eq (G : SimpleGraph V) (x z : V) :
    Gibbs713.codegree G x z = WeakSector.codeg G x z := by
  unfold Gibbs713.codegree Gibbs713.commonRoots WeakSector.codeg
  congr 1
  ext v
  simp

theorem product_weak {G : SimpleGraph V} {B : Finset (Sym2 V)} {b a c : ℝ}
    {w0 : Gibbs713.SquareWeight G} (R : Gibbs713.NormalizedResidual G B b w0 a c)
    {q : Gibbs713.SquareKey V} (hq : q ∈ Gibbs713.allowedSquares R.host B) :
    R.pack.weight q = b * WeakSector.squareProduct R.factor q := by
  rw [R.product q hq,edges_weak (Gibbs713.allowedSquares_subset _ _ hq)]
  rfl

end
end Retune713
