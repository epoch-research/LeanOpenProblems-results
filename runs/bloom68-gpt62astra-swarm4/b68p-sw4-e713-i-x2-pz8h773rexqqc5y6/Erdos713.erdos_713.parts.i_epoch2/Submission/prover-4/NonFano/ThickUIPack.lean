import Mathlib

/-! # Finite disjoint packing with a shrinking common pool -/

namespace NonFano.ThickUI.Aux
open Finset

variable {α β γ V : Type*} {n : ℕ}

/-- Extend a group of leaves by an unused center. -/
def withCenter (w : V) (e : α ↪ V) (h : ∀ i, w ≠ e i) : Option α ↪ V where
  toFun := fun o => o.elim w e
  inj' := by
    rintro (_ | a) (_ | b) he
    · rfl
    · exact False.elim (h b he)
    · exact False.elim (h a he.symm)
    · exact congrArg some (e.injective he)

/-- Disjoint embeddings give an embedding of the sum. -/
def sumEmb (e : α ↪ V) (f : β ↪ V) (h : ∀ a b, e a ≠ f b) : α ⊕ β ↪ V where
  toFun := Sum.elim e f
  inj' := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (e.injective he)
    · exact False.elim (h a b he)
    · exact False.elim (h b a he.symm)
    · exact congrArg Sum.inr (f.injective he)

/-- Add the new group at index zero; shift the old indices with `Fin.succ`. -/
def packCons (e : α ↪ V) (f : (Fin n × α) ↪ V) (h : ∀ a p, e a ≠ f p) :
    (Fin (n+1) × α) ↪ V where
  toFun p := Fin.cases (e p.2) (fun i => f (i,p.2)) p.1
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    induction i using Fin.cases <;> induction j using Fin.cases <;> intro he
    · exact congrArg (fun a => (0,a)) (e.injective he)
    · exact False.elim (h _ _ he)
    · exact False.elim (h _ _ he.symm)
    · exact congrArg (fun p : Fin n × α => (p.1.succ,p.2)) (f.injective he)

variable [Fintype α]

/-- Accumulate disjoint groups, with a common pool shrinking by a fixed factor.
`P` describes a single group, `Q` its relation to a pool element, and `good`
expresses the invariant needed to continue sampling. -/
theorem pack_pools (n D : ℕ) (B₀ : Finset β) (good : Finset β → Prop)
    (P : (α → V) → Prop) (Q : (α → V) → β → Prop) (h₀ : good B₀)
    (step : ∀ B, good B → ∀ F : Finset V, F.card ≤ n * Fintype.card α →
      ∃ (e : α ↪ V) (B' : Finset β), good B' ∧ B' ⊆ B ∧ B.card ≤ D*B'.card ∧
        (∀ j, e j ∉ F) ∧ P e ∧ ∀ b ∈ B', Q e b) :
    ∃ (e : (Fin n × α) ↪ V) (B : Finset β), good B ∧ B ⊆ B₀ ∧ B₀.card ≤ D^n*B.card ∧
      (∀ i, P (fun j => e (i,j))) ∧ ∀ i b, b ∈ B → Q (fun j => e (i,j)) b := by
  classical
  induction n with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, B₀, h₀, Subset.rfl, by simp, (fun i => i.elim0), (fun i => i.elim0)⟩
  | succ n ih =>
    obtain ⟨f,B,hg,hsub,hsz,hP,hQ⟩ := ih fun B hg F hF => step B hg F
      (hF.trans (Nat.mul_le_mul_right _ (Nat.le_succ n)))
    let F := univ.map f
    have hF : F.card ≤ (n+1)*Fintype.card α := by
      simp [F]; exact Nat.mul_le_mul_right _ (Nat.le_succ n)
    obtain ⟨e,B',hg',hsub',hsz',hfree,he,hq⟩ := step B hg F hF
    let g := packCons e f fun a p heq => hfree a (heq ▸ mem_map.mpr ⟨p,mem_univ _,rfl⟩)
    refine ⟨g,B',hg',hsub'.trans hsub,?_,?_,?_⟩
    · calc B₀.card ≤ D^n*(D*B'.card) := hsz.trans (Nat.mul_le_mul_left _ hsz')
           _ = _ := by rw [pow_succ, mul_assoc]
    · exact Fin.cases he hP
    · exact Fin.cases hq (fun i b hb => hQ i b (hsub' hb))

/-- Greedily realize each indexed predicate outside a fixed forbidden set and all
previous groups. -/
theorem pack_indexed [DecidableEq V] (n : ℕ) (F₀ : Finset V) (P : Fin n → (α → V) → Prop)
    (step : ∀ i (F : Finset V), F.card ≤ F₀.card + n * Fintype.card α →
      ∃ e : α ↪ V, (∀ j, e j ∉ F) ∧ P i e) :
    ∃ e : (Fin n × α) ↪ V, (∀ p, e p ∉ F₀) ∧ ∀ i, P i (fun j => e (i,j)) := by
  classical
  induction n with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, fun p => p.1.elim0, (fun i => i.elim0)⟩
  | succ n ih =>
    obtain ⟨f,hf,hP⟩ := ih (fun i => P i.succ) (fun i F hF => step i.succ F
      (hF.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ n)) _)))
    let F := F₀ ∪ univ.map f
    have hF : F.card ≤ F₀.card + (n+1)*Fintype.card α := by
      apply (card_union_le ..).trans; simp; exact Nat.mul_le_mul_right _ (Nat.le_succ n)
    obtain ⟨e,hfree,he⟩ := step 0 F hF
    let g := packCons e f fun a p heq => hfree a (mem_union_right _ (heq ▸ mem_map.mpr ⟨p,mem_univ _,rfl⟩))
    refine ⟨g,?_,Fin.cases he hP⟩
    rintro ⟨i,j⟩
    exact Fin.cases (fun hm => hfree j (mem_union_left _ hm)) (fun k => hf (k,j)) i

end NonFano.ThickUI.Aux
