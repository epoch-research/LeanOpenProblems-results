import Submission.Proof.F160Data
import Submission.Proof.MaskFamily

/-! Source-independent finite certificate adapters. All computation is reduced by
Lean's kernel. Forests use the original parent-before-child `ForestPlan` API. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Cleanup MaskCleanup Finite713
namespace Density160

theorem fin_all {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (h : (List.finRange n).all (fun a => decide (P a)) = true) : ∀ a, P a := by
  intro a
  exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_finRange a))

theorem injective_of_codes {n : ℕ} {β : Type*} (f : Fin n → β) (c : β → ℕ)
    (h : ∀ a, c (f a) = a.val) : Function.Injective f := by
  intro a b hab
  apply Fin.ext
  simpa only [h] using congrArg c hab

instance forestDecEq {β : Type*} [DecidableEq β] (m : ℕ) :
    DecidableEq (ForestVertex β m) := by
  induction m with
  | zero => exact inferInstanceAs (DecidableEq β)
  | succ m ih =>
    letI : DecidableEq (ForestVertex β m) := ih
    exact inferInstanceAs (DecidableEq (Option (ForestVertex β m)))

noncomputable instance forestDecAdj {β : Type*} [DecidableEq β] (Q : SimpleGraph β)
    [DecidableRel Q.Adj] {m : ℕ} (p : ForestPlan β m) :
    DecidableRel (forestGraph Q p).Adj := by
  induction p with
  | nil => exact inferInstanceAs (DecidableRel Q.Adj)
  | @snoc m p v ih =>
    letI : DecidableEq (ForestVertex β m) := forestDecEq m
    intro x y
    cases x with
    | none => cases y with
      | none => exact isFalse id
      | some y => exact forestDecEq m v y
    | some x => cases y with
      | none => exact forestDecEq m x v
      | some y => exact ih x y

/-- Explicit kernel recursor: no auxiliary unsafe executable recursion is emitted. -/
noncomputable def forestCode {β : Type*} (base : β → ℕ) (n : ℕ) :
    (m : ℕ) → ForestVertex β m → ℕ :=
  Nat.rec (motive := fun m => ForestVertex β m → ℕ) base
    (fun m f x => match x with
      | none => n+m
      | some y => f y)

/-- A source's single global clone-pair injection becomes an ordinary copy.
No separate shorewise injection is substituted. -/
def literalMaskCopy {n q k : ℕ} (es : List (Fin n × Fin n))
    (Q : SimpleGraph (Fin q)) (side : Fin q → Bool) (M : LabeledMask k)
    (code : Fin n → Fin q × Fin k)
    (avail : ∀ v, (code v).2 ∈ if side (code v).1 then M.1 else M.2.1)
    (inj : Function.Injective code)
    (edges : ∀ e ∈ es, Q.Adj (code e.1).1 (code e.2).1 ∧
      ((side (code e.1).1 = true ∧ side (code e.2).1 = false ∧
          ((code e.1).2,(code e.2).2) ∈ M.2.2) ∨
       (side (code e.1).1 = false ∧ side (code e.2).1 = true ∧
          ((code e.2).2,(code e.1).2) ∈ M.2.2))) :
    (edgeGraph es).Copy (maskProduct Q side M) where
  toHom := {
    toFun := fun v => ⟨code v, avail v⟩
    map_rel' := by
      intro a b hab
      exact edgeGraph_hom (G := maskProduct Q side M)
        (f := fun v => ⟨code v, avail v⟩) edges hab }
  injective' := fun _ _ h => inj (congrArg Subtype.val h)

end Density160
