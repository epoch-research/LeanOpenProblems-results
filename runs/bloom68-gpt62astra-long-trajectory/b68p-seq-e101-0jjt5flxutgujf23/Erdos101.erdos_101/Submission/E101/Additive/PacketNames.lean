import Submission.E101.Additive.PacketCircuit
import Submission.E101.Additive.PacketSlots
import Submission.E101.Additive.SamplerNames

/-! # Return from sampled cells to the original names

Calibrated homogeneous vector equalities are used **only at the physical
point** to identify the witnesses. The data carried to a redraw are a
slot-to-name map and incidence in the original assigned relation.
-/
noncomputable section
namespace E101.Terminal.Packet
open Pivot Pivot.Role Sampler
variable {N : Role → Type*} [∀ r, Fintype (N r)] {z : ℝ} {k n : ℕ}
abbrev Named (N : Role → Type*) [∀ r, Fintype (N r)] (z : ℝ) (k n : ℕ) := Names (N A) (N B) (N C) (N D) z k n

def source (T : Named N z k n) : Drawing N
  | A => T.a | B => T.b | C => T.c | D => T.d

def rowName (T : Named N z k n) (w : N A × N B) : (r : Role) → N r
  | A => w.1 | B => w.2 | C => T.sumKey w | D => T.mixKey w

/-- The only equations required of the lift: both marked triples use the
actual witness names on the same assigned pair. -/
def Realizes (T : Named N z k n) (Y : Drawing N) : Prop := ∀ w ∈ T.pairs, ∀ b,
  OnLine (Y A w.1) (Y B w.2) (Y (out b) (rowName T w (out b)))

variable {I : Type*} {p : I → Point ℝ} {L : Vec ≃ₗ[ℝ] Vec}

/-- The address part of the handoff; independent of approximate lifts. -/
structure Placement (T : Named N z k n) (p : I → Point ℝ) (L : Vec ≃ₗ[ℝ] Vec) where
  name : I → (r : Role) → Slot r → N r
  base : ∀ i r j, source T r (name i r j) = L (physical (p i) r j)
  assigned : ∀ i c, ∃ w ∈ T.pairs, ∀ r, name i r (slot r c) = rowName T w r

/-- Every occupied slot has a (trimmed) row. No lookup using a lift's
physical coordinates and no off-domain output key is used. -/
theorem placement {T : Named N z k n} (unique : ∀ r, Function.Injective (source T r))
    {s u g : Col} (F : Frame s u g) {B₀ : Finset ℝ} (ratio : ∀ i, (p i).z=z)
    (passed : ∀ i c, ((p i).eval (x c),(p i).eval (y c)) ∈ patch T.table B₀ s u g) :
    Nonempty (Placement T p F.toPhysical) := by
  have rows (i c) : ∃ w ∈ T.pairs, ∀ r, source T r (rowName T w r) = F.toPhysical (physical (p i) r (slot r c)) := by
    obtain ⟨w,hw,ha,hb,hc,hd⟩ := T.named_cell F (passed i c)
    refine ⟨w,hw,?_⟩; intro r
    have lc : (p i).eval (level C (slot C c)) = (p i).eval (x c)+(p i).eval (y c) := by
      simpa [out,rho] using level_law (p i) false c
    have ld : (p i).eval (level D (slot D c)) = (p i).eval (x c)+z*(p i).eval (y c) := by
      simpa [out,rho,Point.eval,ratio] using level_law (p i) true c
    cases r with
    | A => simpa +decide [source,rowName,physical,wire_origin,pWire,qWire,x] using ha
    | B => simpa +decide [source,rowName,physical,wire_origin,pWire,qWire,y] using hb
    | C => simpa +decide [source,rowName,physical,wire_origin,pWire,qWire,lc] using hc
    | D => simpa +decide [source,rowName,physical,wire_origin,pWire,qWire,ld,Point.eval,ratio] using hd
  choose w hw eqn using rows
  have sites (r) (j : Slot r) : ∃ c, slot r c=j := by obtain ⟨i,_,_,e,_⟩ := core_stable r j; exact ⟨i,e⟩
  choose c site using sites
  let name (i : I) (r : Role) (j : Slot r) := rowName T (w i (c r j)) r
  have base (i r j) : source T r (name i r j) = F.toPhysical (physical (p i) r j) := by
    dsimp only [name]; rw [eqn,site]
  refine ⟨⟨name,base,fun i u => ⟨_,hw i u,fun r => unique r ((base ..).trans (eqn i u r).symm)⟩⟩⟩

namespace Placement
variable {T : Named N z k n} (P : Placement T p L)

theorem shared (unique : ∀ r, Function.Injective (source T r)) {i i' r} (h : Shared (p i) (p i') r) :
    P.name i r = P.name i' r := by
  funext j; apply unique r; rw [P.base,P.base]; apply congrArg L
  cases r <;> simp +decide [physical,wire_origin,pWire,qWire,h.level,h.1,Point.eval]

theorem level_eq {i i' r} {j j' : Slot r} (h : P.name i r j = P.name i' r j') :
    (p i).eval (level r j) = (p i').eval (level r j') := by
  have e := congrArg (source T r) h; rw [P.base,P.base] at e
  simpa [physical,wire_origin] using congrFun (L.injective e) 2

theorem injective {i} (reg : Regular (p i)) (r) : Function.Injective (P.name i r) :=
  fun _ _ h => reg.levels r (P.level_eq h)

theorem marked_names {Y} (realized : Realizes T Y) (i b c) :
    OnLine (Y A (P.name i A (slot A c))) (Y B (P.name i B (slot B c)))
      (Y (out b) (P.name i (out b) (slot (out b) c))) := by
  obtain ⟨w,hw,eqn⟩ := P.assigned i c
  rw [eqn,eqn,eqn]; exact realized w hw b

end Placement
end E101.Terminal.Packet
