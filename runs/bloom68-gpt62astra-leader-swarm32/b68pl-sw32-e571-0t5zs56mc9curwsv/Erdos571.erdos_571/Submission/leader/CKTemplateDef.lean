import Submission.CKOE
import Submission.CKChain

/-! The anchored length-`(l+1)` subdivision transform of a rooted template. -/

open Function SimpleGraph

namespace Erdos571.CK


variable {R I : Type*}

/-- Only sides occupied by an interior vertex receive an apex. -/
abbrev Side (c : R ⊕ I → Bool) := {s : Bool // ∃ i : I, c (.inr i) = s}

def sideOf (c : R ⊕ I → Bool) (i : I) : Side c := ⟨_, i, rfl⟩
@[simp] theorem sideOf_val (c : R ⊕ I → Bool) (i : I) : (sideOf c i).val = c (.inr i) := rfl

abbrev NewR (c : R ⊕ I → Bool) := R ⊕ Side c
abbrev NewI (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ) := I ⊕ (OE T c × Fin l)
abbrev CV (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ) := NewR c ⊕ NewI T c l

variable (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ)

def old : R ⊕ I ↪ CV T c l where
  toFun := Sum.map Sum.inl Sum.inl
  inj' := Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩

@[simp] theorem old_root (r : R) : old T c l (.inl r) = .inl (.inl r) := rfl
@[simp] theorem old_inner (i : I) : old T c l (.inr i) = .inr (.inl i) := rfl

def anchor (s : Side c) : CV T c l := .inl (.inr s)
def subv (e : OE T c) (j : Fin l) : CV T c l := .inr (.inr (e,j))

def chain (e : OE T c) : Fin (l+2) → CV T c l :=
  Chain.node (old T c l) (fun ei => subv T c l ei.1 ei.2) (fun f => f.val.1) (fun f => f.val.2) e

@[simp] theorem chain_zero (e : OE T c) : chain T c l e 0 = old T c l e.val.1 := rfl
@[simp] theorem chain_last (e : OE T c) : chain T c l e (Fin.last (l+1)) = old T c l e.val.2 := by
  rw [← Fin.succ_last]; simp only [chain, Chain.node, Fin.cases_succ, Fin.lastCases_last]
@[simp] theorem chain_interior (e : OE T c) (j : Fin l) :
    chain T c l e j.castSucc.succ = subv T c l e j := by simp [chain, Chain.node]

theorem old_ne_subv (v : R ⊕ I) (e : OE T c) (j : Fin l) : old T c l v ≠ subv T c l e j := by
  cases v <;> simp [subv]

/-- Each subdivided old edge is a simple path with the indicated vertex sequence. -/
theorem chain_injective (e : OE T c) : Injective (chain T c l e) :=
  Chain.node_injective _ _ _ _ (old T c l).injective
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
    (fun v p => old_ne_subv T c l v p.1 p.2) (fun e => e.property.1.ne) e

def edgeOf : ((OE T c × Fin (l+1)) ⊕ I) → Sym2 (CV T c l)
  | .inl (e,h) => s(chain T c l e h.castSucc, chain T c l e h.succ)
  | .inr i => s(old T c l (.inr i), anchor T c l (sideOf c i))

def transform : SimpleGraph (CV T c l) := fromEdgeSet (Set.range (edgeOf T c l))

theorem edgeOf_not_isDiag (e : ((OE T c × Fin (l+1)) ⊕ I)) : ¬ (edgeOf T c l e).IsDiag := by
  rcases e with ⟨e,h⟩|i
  · exact (chain_injective T c l e).ne (a₁ := h.castSucc) (a₂ := h.succ) (by intro hh; have h := congrArg Fin.val hh; simp at h)
  · simp [edgeOf, anchor]

theorem transform_adj {u v : CV T c l} :
    (transform T c l).Adj u v ↔ ∃ e, edgeOf T c l e = s(u,v) := by
  rw [transform, fromEdgeSet_adj]
  constructor
  · exact fun h => h.1
  · intro ⟨e, he⟩
    refine ⟨⟨e, he⟩, ?_⟩
    rintro rfl
    have hd := edgeOf_not_isDiag T c l e
    rw [he] at hd
    exact hd rfl

theorem adj_chain (e : OE T c) (h : Fin (l+1)) :
    (transform T c l).Adj (chain T c l e h.castSucc) (chain T c l e h.succ) :=
  (transform_adj T c l).mpr ⟨.inl (e,h), rfl⟩

theorem adj_anchor (i : I) : (transform T c l).Adj (old T c l (.inr i))
    (anchor T c l (sideOf c i)) := (transform_adj T c l).mpr ⟨.inr i, rfl⟩

theorem transform_root_indep (hR : ∀ r r', ¬ T.Adj (.inl r) (.inl r')) :
    ∀ r r' : NewR c, ¬ (transform T c l).Adj (.inl r) (.inl r') := by
  intro r s hadj
  obtain ⟨e, he⟩ := (transform_adj T c l).mp hadj
  rcases e with ⟨⟨⟨x,y⟩,hxy,hcx,hcy⟩,j⟩ | i
  · cases l with
    | zero =>
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      change s(old T c 0 x, old T c 0 y) = _ at he
      cases x <;> cases y <;> first | exact hR _ _ hxy | simp at he
    | succ l =>
      cases j using Fin.cases with
      | zero =>
        change s(old T c _ x, chain T c _ _ (0 : Fin (l+1)).castSucc.succ) = _ at he
        rw [chain_interior] at he
        simp [subv] at he
      | succ j =>
        simp only [edgeOf, ← Fin.succ_castSucc, chain_interior, subv, Sym2.eq_iff,
          reduceCtorEq, false_and, or_self] at he
  · simp [edgeOf] at he

end Erdos571.CK
