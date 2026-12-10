import Submission.Basic

/-! Finite averaging identities and the failure rank of a family. -/
namespace ES548
open Finset

/-- The mean of a function of the set preceding a distinguished marker in a
random order. We isolate its finite averaging identities. -/
structure OrderMean (V : Type*) [DecidableEq V] where
  avg : Finset V → (Finset V → ℚ) → ℚ
  mono : ∀ (X : Finset V) (f g : Finset V → ℚ),
    (∀ I ⊆ X, f I ≤ g I) → avg X f ≤ avg X g
  const : ∀ (X : Finset V) (c : ℚ), avg X (fun _ => c) = c
  add : ∀ (X : Finset V) (f g : Finset V → ℚ),
    avg X (fun I => f I + g I) = avg X f + avg X g
  reverse : ∀ (X : Finset V) (f : Finset V → ℚ), avg X (fun I => f (X \ I)) = avg X f
  last : ∀ (X : Finset V) (f : Finset V → ℚ),
    ((X.card : ℚ) + 1) * avg X f = f X + ∑ v ∈ X, avg (X.erase v) f

noncomputable def fail {V : Type*} (A : Finset V → Prop) (I : Finset V) : ℚ :=
  open scoped Classical in if A I then 0 else 1

noncomputable def rank {V : Type*} [DecidableEq V] (m : OrderMean V) (X : Finset V) (A : Finset V → Prop) : ℚ :=
  m.avg X (fail A)

lemma OrderMean.congr {V : Type*} [DecidableEq V] (m : OrderMean V) (X : Finset V)
    {f g : Finset V → ℚ} (h : ∀ I ⊆ X, f I = g I) : m.avg X f = m.avg X g :=
  le_antisymm (m.mono _ _ _ (fun I hI => (h I hI).le))
    (m.mono _ _ _ (fun I hI => (h I hI).ge))

lemma rank_anti {V : Type*} [DecidableEq V] (m : OrderMean V) (X : Finset V)
    {A B : Finset V → Prop} (h : ∀ I ⊆ X, A I → B I) : rank m X B ≤ rank m X A := by
  classical
  apply m.mono
  intro I hI
  simp only [fail]
  have hi := h I hI
  split_ifs <;> simp_all

lemma rank_false {V : Type*} [DecidableEq V] (m : OrderMean V) (X : Finset V)
    {A : Finset V → Prop} (h : ∀ I ⊆ X, ¬ A I) : rank m X A = 1 := by
  rw [rank, ← m.const X 1]
  exact m.congr _ fun I hI => by simp [fail, h I hI]

lemma rank_true {V : Type*} [DecidableEq V] (m : OrderMean V) (X : Finset V) :
    rank m X (fun _ => True) = 0 := by
  rw [rank, ← m.const X 0]
  exact m.congr _ fun I _ => by simp [fail]

end ES548
