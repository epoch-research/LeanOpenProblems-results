import Submission.EarPlanDefs
import Submission.EarColor
import Submission.EarExtract

/-! Finite, typed batching statement shared between packing and ear extraction. -/
namespace EG.EarPlan
open Finset
universe u c i j
variable {V : Type u} {C : Type c} {I : Type i} {T : Type j} [DecidableEq V] [DecidableEq T]

def classSet (I₀ : Finset I) (tag : I → T) (t : T) := I₀.filter (fun i => tag i = t)

/-- The graph-independent packing interface: an indexed family of short ears with tags encoding the
ordered cluster pair. `f t` bounds the closed conflict degree in its own class. -/
def PackInstance (K : C → Finset V) (I₀ : Finset I) (A : I → Segment V)
    (T₀ : Finset T) (tag : I → T) (l r : T → C) (f : T → ℕ) (R : ℕ) : Prop :=
  0 < R → (∀ t ∈ T₀, 0 < f t) → (∀ i ∈ I₀, tag i ∈ T₀) →
  (∀ i ∈ I₀, (A i).Short ∧ (A i).src ∈ K (l (tag i)) ∧ (A i).dst ∈ K (r (tag i))) →
  (∀ t ∈ T₀, ∀ i ∈ classSet I₀ tag t,
      (EarColor.conflicts (classSet I₀ tag t) (fun j => (A j).support) i).card ≤ f t) →
  ∃ p : EarPlan V C, OK K R p ∧ p.edges = ∑ i ∈ I₀, (↑(A i).edges : Multiset (Sym2 V)) ∧
    p.cost ≤ 4 * ((∑ t ∈ T₀, f t) + I₀.card / R) ∧ p.jobs ≤ I₀.card ∧
    ∀ v, p.load v ≤ EarExtract.endCount I₀ A v
end EG.EarPlan
