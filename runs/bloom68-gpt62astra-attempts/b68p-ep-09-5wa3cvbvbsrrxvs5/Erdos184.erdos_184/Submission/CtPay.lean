import Submission.CtEdges
import Submission.CtPrice

/-! Group external tokens and router tokens by their physical output cycle. -/
namespace EG.Ct.Board
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (Z : Board V) (T : Parts Z.Q)
abbrev Group := (T.C ⊕ T.S) ⊕ Fin (3*Z.B.card)
def outerOwner : Z.Ext T → Z.Group T
  | .inl (.inl a) => .inl (.inl a.1)
  | .inl (.inr j) => .inl (.inr j)
  | .inr wt => .inr wt.1.1

def joinOwner : Z.Req T → Z.Group T
  | .inl r => .inl (.inl r.val.1)
  | .inr w => .inr w.1

namespace Routes
variable {Z T} (R : Z.Routes T)
def owned (g : Z.Group T) : Set (Sym2 V) := {e |
    (∃ a, Z.outerOwner T a = g ∧ Z.outer T a = e) ∨
    ∃ r, Z.joinOwner T r = g ∧ e ∈ (R.mp r).edges}

theorem unique_owner (g h e) (hg : e ∈ R.owned g) (hh : e ∈ R.owned h) : g=h := by
  have no {a r} (eq : Z.outer T a = e) (hr : e ∈ (R.mp r).edges) :=
    ((Z.outer_spec T e).2 ⟨a,eq⟩).2 (R.walk_grid hr)
  rcases hg with ⟨a,og,eq⟩|⟨r,og,er⟩ <;> rcases hh with ⟨b,oh,eq'⟩|⟨j,oh,ej⟩
  · exact og.symm.trans ((congrArg (Z.outerOwner T) (Z.outer_inj T (eq.trans eq'.symm))).trans oh)
  · exact (no eq ej).elim
  · exact (no eq' er).elim
  · exact og.symm.trans ((congrArg (Z.joinOwner T) (R.walk_fresh er ej)).trans oh)

theorem owned_cover (e) : e ∈ (Z.F \ R.residue).edgeSet ↔ ∃ g, e ∈ R.owned g := by
  rw [R.spectrum]; constructor
  · rintro (⟨a,eq⟩|⟨r,hr⟩)
    · exact ⟨_,Or.inl ⟨a,rfl,eq⟩⟩
    · exact ⟨_,Or.inr ⟨r,rfl,hr⟩⟩
  · rintro ⟨g,⟨a,_,eq⟩|⟨r,_,hr⟩⟩
    · exact Or.inl ⟨a,eq⟩
    · exact Or.inr ⟨r,hr⟩

theorem legal (g : Z.Group T) : Legal Z.F (R.owned g) := by
  cases g with
  | inl g =>
    cases g with
    | inl c =>
      obtain ⟨v,p,hp,hh⟩ := R.qcycle c
      refine Or.inr (Or.inr ⟨v,p,hp,?_⟩)
      ext e; change _ ↔ e ∈ p.edges
      rw [hh]; simp [owned,Sum.exists,Prod.exists,Sigma.exists,outerOwner,joinOwner,outer,qedge]
    | inr j =>
      refine Or.inr (Or.inl ⟨Z.repr (T.single j).val,?_⟩)
      ext e; simp [owned,Sum.exists,Prod.exists,Sigma.exists,outerOwner,joinOwner,outer,qedge,eq_comm]
  | inr k =>
    have sp (e) : e ∈ R.owned (.inr k) ↔ (∃ i t, Z.wedge ⟨k,i⟩ t = e) ∨ ∃ i, e ∈ (R.mp (.inr ⟨k,i⟩)).edges := by
      simp [owned,Sum.exists,Prod.exists,Sigma.exists,outerOwner,joinOwner,outer,qedge]
    by_cases hn : 0 < Z.tiles.n k
    · obtain ⟨v,p,hp,hh⟩ := R.wcycle k hn
      exact Or.inr (Or.inr ⟨v,p,hp,Set.ext fun e => (sp e).trans (hh e).symm⟩)
    · apply Or.inl; apply Set.eq_empty_iff_forall_notMem.mpr
      intro e he; rcases (sp e).1 he with ⟨i,_⟩|⟨i,_⟩ <;> have := i.isLt <;> omega

theorem payment : q Z.F ≤ q R.leftOver + (Fintype.card T.C + Fintype.card T.S + 3*Z.B.card) := by
  have pay := price R.owned R.legal R.owned_cover R.unique_owner
  have sz : Fintype.card (Z.Group T) = Fintype.card T.C + Fintype.card T.S + 3*Z.B.card := by simp
  rw [sz] at pay
  exact (q_split R.residue_sub).trans (Nat.add_le_add (push_map R.leftOver (emb Z.B)) pay)
end Routes
end
end EG.Ct.Board
