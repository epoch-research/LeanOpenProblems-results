import Submission.PortalData
import Submission.PortalRings

/-! # Unique link incidences at a compressed portal -/

namespace Erdos184.Portal
open SimpleGraph

variable {V R I : Type*} {G : SimpleGraph V} {H : SimpleGraph R}

namespace Packet

def n : Packet H → ℕ | .single _ => 0 | .loop r => r.n
def pt : (p : Packet H) → Fin (n p) → R | .single _, j => j.elim0 | .loop r, j => r.pt j
def left : (p : Packet H) → Fin (n p) → H.Dart | .single _, j => j.elim0 | .loop r, j => r.left j
def right : (p : Packet H) → Fin (n p) → H.Dart | .single _, j => j.elim0 | .loop r, j => r.right j

lemma inj_pt (p : Packet H) : Function.Injective p.pt := by
  cases p with | single d => intro i; exact i.elim0 | loop r => exact r.inj

@[simp] lemma left_fst (p : Packet H) (j : Fin p.n) : (p.left j).fst = p.pt j := by
  cases p with | single d => exact j.elim0 | loop r => exact r.left_fst j
@[simp] lemma right_fst (p : Packet H) (j : Fin p.n) : (p.right j).fst = p.pt j := by
  cases p with | single d => exact j.elim0 | loop r => rfl
lemma left_ne_right (p : Packet H) (j : Fin p.n) : p.left j ≠ p.right j := by
  cases p with | single d => exact j.elim0 | loop r => exact r.left_ne_right j
lemma left_mem (p : Packet H) (j : Fin p.n) : (p.left j).edge ∈ p.edgeSet := by
  cases p with | single d => exact j.elim0 | loop r => exact r.left_mem j
lemma right_mem (p : Packet H) (j : Fin p.n) : (p.right j).edge ∈ p.edgeSet := by
  cases p with | single d => exact j.elim0 | loop r => exact r.right_mem j

def pick (p : Packet H) (j : Fin p.n) : Bool → H.Dart | false => p.left j | true => p.right j
@[simp] lemma pick_fst (p : Packet H) (j : Fin p.n) (b : Bool) : (p.pick j b).fst = p.pt j := by
  cases b <;> simp [pick]
lemma pick_injective (p : Packet H) (j : Fin p.n) : Function.Injective (p.pick j) := by
  intro b b' h
  cases b <;> cases b' <;> (first | rfl | exact (p.left_ne_right j h).elim | exact (p.left_ne_right j h.symm).elim)
lemma pick_mem (p : Packet H) (j : Fin p.n) (b : Bool) : (p.pick j b).edge ∈ p.edgeSet := by
  cases b with | false => exact p.left_mem j | true => exact p.right_mem j

/-- Exactly one demand for each cycle visiting the hub. -/
abbrev Demand (P : I → Packet H) (hub : R) := {s : Σ i, Fin (P i).n // (P s.1).pt s.2 = hub}

/-- Both demanded incidences embed into the star of the hub, even before regarding the
star itself as a set of edges. Thus counts and incidence loads are inherited. -/
def demandEnds (P : I → Packet H) (hub : R) (dis : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) :
    Demand P hub × Bool ↪ {d : H.Dart // d.fst = hub} where
  toFun z := ⟨(P z.1.val.1).pick z.1.val.2 z.2, (pick_fst _ _ _).trans z.1.property⟩
  inj' := by
    rintro ⟨⟨⟨i,j⟩,hj⟩,b⟩ ⟨⟨⟨i',j'⟩,hj'⟩,b'⟩ h
    have he : (P i).pick j b = (P i').pick j' b' := congrArg Subtype.val h
    have hi : i = i' := by
      by_contra hne
      exact Set.disjoint_left.mp (dis hne) (pick_mem _ j b) (he ▸ pick_mem _ j' b')
    subst i'
    have hjs : j = j' := (P i).inj_pt (hj.trans hj'.symm)
    subst j'
    have hb : b = b' := (P i).pick_injective j he
    subst b'
    rfl

end Packet
end Erdos184.Portal
