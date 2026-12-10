import Submission.VW.Field
import Submission.VW.PolyPrice
import Submission.VW.Costs

/-! Guard cells and the field payload of a site. -/
namespace VW
noncomputable def cellKey (m p L k : ℕ) (B : Finset ℝ) : ℕ → Key (m^2) :=
  key (m^2) p L (k^3) (L*(k^3)) B
noncomputable def payload (m p L k : ℕ) [Fact p.Prime] (n : ℕ) : ZMod p × ZMod p :=
  (Field.readout p m (digit (m^2) p L n),
    Field.tag p (k^3) (chart (m^2) p L (k^3) n) (digit (m^2) p L n))
noncomputable def addr (m p L k : ℕ) [Fact p.Prime] (B : Finset ℝ) (n : ℕ) :=
  (cellKey m p L k B n, payload m p L k n)

def Balanced {α : Type*} {k : ℕ} (β : α → Bool) (w : Fin k → α) : Prop :=
  ∀ z : Bool, k ≤ 3*(Finset.univ.filter (fun t ↦ β (w t) = z)).card

def HardSupport {m k p L : ℕ} [Fact p.Prime] (B : Finset ℝ) (β : Key (m^2) → Bool) (a d : ℕ) : Prop := by
  classical exact ∀ z : Bool, k/8 ≤ ((Finset.univ.filter (fun t : Fin k ↦
    β (packet (cellKey m p L k B) k a d t) ≠ z)).image (packet (addr m p L k B) k a d)).card

end VW
