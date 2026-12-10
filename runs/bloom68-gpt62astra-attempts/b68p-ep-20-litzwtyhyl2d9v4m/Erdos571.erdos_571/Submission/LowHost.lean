import Submission.LowChart

/-! The uniform polynomial host, with an edge for every input. -/
namespace E571.Low
noncomputable section
open Finset Function SimpleGraph

abbrev arity (A : Atom) := A.b * A.r + 2
abbrev rows (A : Atom) := arity A * A.b
abbrev Coord (A : Atom) := Fin A.a ⊕ Fin (A.b - A.a)
abbrev Input (A : Atom) := Coord A ⊕ Fin (A.b - A.a)
abbrev HC (A : Atom) (K : Type) := Coeff K (Input A) (Fin A.a) (rows A)
abbrev HostV (A : Atom) (F : Type) := Bool × (Coord A → F)

variable (A : Atom) {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]

def inputAt (l r : HostV A F) : Input A → F := Sum.elim l.2 (r.2 ∘ Sum.inr)

def HRel (c : HC A K → F) (l r : HostV A F) :=
  l.1 = false ∧ r.1 = true ∧ ∀ o, response c (inputAt A l r) o = r.2 (.inl o)

def host (c : HC A K → F) : SimpleGraph (HostV A F) := SimpleGraph.fromRel (HRel A c)

/-- Distinct ordered host edges have distinct inputs, including when outputs coincide. -/
theorem input_inj {c : HC A K → F} {l r l' r' : HostV A F}
    (h : HRel A c l r) (h' : HRel A c l' r') (hi : inputAt A l r = inputAt A l' r') :
    l = l' ∧ r = r' := by
  refine ⟨Prod.ext (h.1.trans h'.1.symm) (funext fun d ↦ congrFun hi (.inl d)),
    Prod.ext (h.2.1.trans h'.2.1.symm) (funext fun d ↦ ?_)⟩
  cases d with
  | inl o => rw [← h.2.2, ← h'.2.2, hi]
  | inr u => exact congrFun hi (.inr u)

private def lh (x : Input A → F) : HostV A F := (false, x ∘ Sum.inl)
private def rh (c : HC A K → F) (x : Input A → F) : HostV A F :=
  (true, Sum.elim (response c x) (x ∘ Sum.inr))

@[simp] private theorem input_lr (c : HC A K → F) (x : Input A → F) :
    inputAt A (lh A x) (rh A c x) = x := by funext i; cases i <;> rfl

private theorem rel_lr (c : HC A K → F) (x : Input A → F) : HRel A c (lh A x) (rh A c x) :=
  ⟨rfl, rfl, fun o ↦ by rw [input_lr]; rfl⟩

open scoped Classical in
/-- The host has one edge per input, independent of its coefficients. -/
theorem host_edge_card [Fintype F] (c : HC A K → F) :
    (host A c).edgeFinset.card = (Fintype.card F) ^ Fintype.card (Input A) := by
  let edge (x : Input A → F) : (host A c).edgeSet := ⟨s(lh A x, rh A c x),
    ⟨by intro h; exact Bool.false_ne_true (congrArg Prod.fst h), Or.inl (rel_lr A c x)⟩⟩
  have inj : Injective edge := by
    intro x y h
    have h' : s(lh A x, rh A c x) = s(lh A y, rh A c y) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp h' with ⟨hl,hr⟩ | ⟨hl,_⟩
    · simpa using congrArg₂ (inputAt A) hl hr
    · exact (Bool.false_ne_true (congrArg Prod.fst hl)).elim
  have surj : Surjective edge := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with | h l r =>
      change (host A c).Adj l r at he
      have hit (l r : HostV A F) (h : HRel A c l r) : (edge (inputAt A l r)).val = s(l,r) := by
        let x := inputAt A l r
        have heq := input_inj A (rel_lr A c x) h (input_lr A c x)
        exact congrArg₂ (fun l r ↦ s(l,r)) heq.1 heq.2
      rcases he.2 with h | h
      · exact ⟨_,Subtype.ext (hit l r h)⟩
      · exact ⟨_,Subtype.ext ((hit r l h).trans Sym2.eq_swap)⟩
  rw [← SimpleGraph.card_edgeSet, ← Fintype.card_congr (Equiv.ofBijective edge ⟨inj,surj⟩),
    Fintype.card_fun]

theorem card_coord (hab : A.a ≤ A.b) : Fintype.card (Coord A) = A.b := by
  simp only [Coord, Fintype.card_sum, Fintype.card_fin]; omega

theorem card_input (hab : A.a ≤ A.b) : Fintype.card (Input A) = A.b + (A.b - A.a) := by
  rw [Fintype.card_sum,card_coord A hab,Fintype.card_fin]

omit [Field F] in
theorem card_host [Fintype F] (hab : A.a ≤ A.b) :
    Fintype.card (HostV A F) = 2 * (Fintype.card F)^A.b := by
  simp only [HostV,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,card_coord A hab]

end
end E571.Low
