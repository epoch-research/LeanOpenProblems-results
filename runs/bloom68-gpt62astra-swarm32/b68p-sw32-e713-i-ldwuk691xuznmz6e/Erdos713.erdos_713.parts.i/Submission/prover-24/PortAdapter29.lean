import Submission.PortGraph29
import Submission.ReservoirLift
/-! # Exchanging sum-indexed and inductive compiler labels -/

open SimpleGraph
open scoped SimpleGraph
namespace Erdos713.PortGraph
open ClanLift (pt an ln mk)
variable {P L V : Type*} {m : ℕ}

/-- Equates the four-ctor reservoir type to the canonical sum-of-roles type. -/
def reservoirVerts : Vert P L m ≃ ReservoirLift.Label P L m where
  toFun
    | .inl (p,b,i) => .port p b i
    | .inr (.inl l) => .line l
    | .inr (.inr (.inl p)) => .anchor p
    | .inr (.inr (.inr (p,i,j,k))) => .mark p i j k
  invFun
    | .port p b i => pt p (b,i)
    | .line l => ln l
    | .anchor p => an p
    | .mark p i j k => mk p (i,j,k)
  left_inv := by rintro (⟨p,b,i⟩|l|p|⟨p,i,j,k⟩) <;> rfl
  right_inv := by rintro (⟨p,b,i⟩|p|l|⟨p,i,j,k⟩) <;> rfl

theorem graph_in_reservoir (Inc : P → L → Prop) (slot : P → L → Fin m) :
    graph Inc slot ⊑ ReservoirLift.graph Inc slot :=
  contained Inc slot _ reservoirVerts.toEmbedding
    (fun p b i => Or.inr (.port_anchor p b i))
    (fun p l h => Or.inr (.port_line p l h))
    (fun p i j k => Or.inl (.mark_active p i j k))
    (fun p i j k => Or.inl (.mark_dummy p i j k))

/-- Transfer reservoir freeness, the direction needed by the residual pool theorem. -/
theorem free_reservoir {Inc : P → L → Prop} {slot : P → L → Fin m} {G : SimpleGraph V}
    (h : (graph Inc slot).Free G) : (ReservoirLift.graph Inc slot).Free G :=
  fun hc => h ((graph_in_reservoir Inc slot).trans hc)

end Erdos713.PortGraph
#print axioms Erdos713.PortGraph.free_reservoir
