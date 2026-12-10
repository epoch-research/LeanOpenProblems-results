import Submission.Core

/-! # Well-founded choice of the sequence of stages -/

universe u

namespace Erdos595.Fusion

/-- A local extension depending on the entire prefix can be made along a well-order. -/
theorem realize_stages {A D : Type u} [LinearOrder A] [WellFoundedLT A] [Nonempty A]
    (R : (a : A) → Prior a D → D → Prop)
    (extend : ∀ a p, (∀ b hb, R b (restrict p hb) (p b hb)) → ∃ d, R a p d) :
    ∃ f : A → D, ∀ a, R a (fun b _ => f b) (f a) := by
  classical
  obtain ⟨a₀, -, h₀⟩ := wellFounded_lt.has_min (Set.univ : Set A) Set.univ_nonempty
  let emptyPast : Prior a₀ D := fun b hb => (h₀ b (Set.mem_univ b) hb).elim
  obtain ⟨d₀, -⟩ := extend a₀ emptyPast (fun b hb => (h₀ b (Set.mem_univ b) hb).elim)
  let next (a : A) (p : Prior a D) := if h : ∃ d, R a p d then h.choose else d₀
  let f : A → D := wellFounded_lt.fix next
  have eqn (a : A) : f a = next a (fun b _ => f b) := wellFounded_lt.fix_eq next a
  refine ⟨f, fun a => wellFounded_lt.induction (C := fun j => R j (fun b _ => f b) (f j)) a ?_⟩
  intro a ih
  have h : ∃ d, R a (fun b _ => f b) d := extend a _ ih
  exact (eqn a).symm ▸ (show R a (fun b _ => f b) (next a (fun b _ => f b)) by
    simpa only [next, dif_pos h] using h.choose_spec)

end Erdos595.Fusion
