import Submission.Proof.CleanupForest
import Submission.Proof.Finite713Extensions

/-! Uncolored pendant extension. Unlike Cleanup.extend_pendant_forest this
interface imposes NO bipartition on the host. All freshness is global. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Cleanup
namespace ModelAudit.Forest
universe u v

instance forestDecEq {β : Type u} [DecidableEq β] (m : ℕ) :
    DecidableEq (ForestVertex β m) := by
  induction m with
  | zero => exact inferInstanceAs (DecidableEq β)
  | succ m ih =>
    letI : DecidableEq (ForestVertex β m) := ih
    exact inferInstanceAs (DecidableEq (Option (ForestVertex β m)))

noncomputable instance forestDecAdj {β : Type u} [DecidableEq β] (Q : SimpleGraph β)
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

noncomputable def forestCode {β : Type u} (base : β → ℕ) (n : ℕ) :
    (m : ℕ) → ForestVertex β m → ℕ :=
  Nat.rec (motive := fun m => ForestVertex β m → ℕ) base
    (fun m f x => match x with | none => n+m | some y => f y)

/-- Same global-injection construction as the shore-tracking theorem, with
only nonisolation and actual degree used. No graph adapter or source oracle. -/
theorem extend_uncolored {β : Type u} {α : Type v} [Fintype β] [Fintype α]
    (H : SimpleGraph β) {m : ℕ} (P : ForestPlan β m)
    (G : SimpleGraph α) (f : H.Copy G)
    (hcore : ∀ x, f x ∈ G.support)
    (hmin : ∀ v ∈ G.support, Fintype.card β + m ≤ Nat.card (G.neighborSet v)) :
    ∃ g : (forestGraph H P).Copy G,
      (∀ x, g (coreVertex m x) = f x) ∧ (∀ x, g x ∈ G.support) := by
  classical
  induction P with
  | nil => exact ⟨f,fun _ => rfl,hcore⟩
  | @snoc m P p ih =>
    obtain ⟨g,hgcore,hgsupp⟩ := ih (fun v hv => (by omega :
      Fintype.card β+m ≤ Fintype.card β+(m+1)).trans (hmin v hv))
    have hd : Fintype.card (ForestVertex β m) < Nat.card (G.neighborSet (g p)) := by
      rw [card_forestVertex]
      have := hmin (g p) (hgsupp p)
      omega
    obtain ⟨w,hwp,hnew⟩ := fresh_neighbor G g (g p) hd
    let g' := appendCopy g p w hwp hnew
    refine ⟨g',?_,?_⟩
    · intro x
      exact hgcore x
    · intro x
      cases x with
      | none => exact (G.degree_pos_iff_mem_support w).mp hwp.degree_pos_right
      | some x => exact hgsupp x

/-- Ordinary copies lift to full, globally injective clone copies. -/
def blowupCopy {α : Type u} {β : Type v} {A : SimpleGraph α} {B : SimpleGraph β}
    (f : A.Copy B) (k : ℕ) : (Finite713.blowup A k).Copy (Finite713.blowup B k) where
  toHom := { toFun := fun x => (f x.1,x.2), map_rel' := fun h => f.toHom.map_adj h }
  injective' := by
    intro x y he
    exact Prod.ext (f.injective (congrArg Prod.fst he)) (congrArg (fun z : β × Fin k => z.2) he)

end ModelAudit.Forest
