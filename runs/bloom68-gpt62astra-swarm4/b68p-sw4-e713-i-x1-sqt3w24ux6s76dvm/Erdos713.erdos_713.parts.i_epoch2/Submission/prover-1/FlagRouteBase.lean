import Submission.FlagWalkDefs

/-! # Ordinary label and robust-path interface for dense flag routing -/
namespace FlagWalk
open Finset Function SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def flagCoord (f : V × V) : Bool → V
  | false => f.1
  | true => f.2

def labels (C : Complex G) {A : Type*} (w : A → C.F) (z : A × Bool) : V :=
  flagCoord (w z.1).val z.2

def Cross (C : Complex G) (x y : C.F) : Prop :=
  (x.val.1,y.val.2) ∈ C.flags ∧ (y.val.1,x.val.2) ∈ C.flags

theorem Cross.symm {C : Complex G} {x y : C.F} (h : Cross C x y) : Cross C y x := ⟨h.2,h.1⟩

def Compatible (C : Complex G) (ell M : ℕ) (x y : C.F) : Prop :=
  ∀ B : Finset V, B.card ≤ M → ∃ w : Fin (ell+1) → C.F,
    w 0 = x ∧ w (Fin.last ell) = y ∧
    (∀ i : Fin ell, Cross C (w i.castSucc) (w i.succ)) ∧
    Injective (labels C w) ∧
    ∀ i : Fin (ell+1), i ≠ 0 → i ≠ Fin.last ell → ∀ b : Bool, labels C w (i,b) ∉ B

open scoped Classical in
noncomputable def badPairs (C : Complex G) (ell M : ℕ) {N : ℕ} (sample : Fin N → C.F) : ℕ :=
  ((univ : Finset (Fin N × Fin N)).filter
    (fun z => ¬ Compatible C ell M (sample z.1) (sample z.2))).card

def routeSize (T : ℕ) : ℕ := 1000*(T+2)

def Fresh (C : Complex G) (m : ℕ) : Prop := ∀ (x : C.F) (B : Finset V), B.card ≤ m →
  ∃ y : C.F, Cross C x y ∧ y.val.1 ∉ B ∧ y.val.2 ∉ B

end FlagWalk
