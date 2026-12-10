import Submission.TuranTheta.Realize
import Submission.TuranTheta.Sampling

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Quadratic weighting of endpoint fibers, in finite cardinal arithmetic.
Each projected noninjective pair of walks encodes a bad labelled closed walk. -/
namespace TuranTheta
open Finset SimpleGraph
open scoped Classical
variable {V U : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : SimpleGraph U} (π : V → U) {m t : ℕ}

theorem pair_fiber_bound (hom : ∀ ⦃u v⦄, G.Adj u v → H.Adj (π u) (π v)) (ht : 2 ≤ t)
    (hf : (theta m t).Free H) :
    Z G (m+2) ≤ t^2 * Fintype.card {F : Cyc G (m+1) // ¬ Function.Injective (π ∘ F.val)} := by
  let Bad (xy : V × V) (s : W G (m+2) xy.1 xy.2 × W G (m+2) xy.1 xy.2) :=
    ¬Function.Injective (π ∘ pairFn s.1 s.2)
  have h (xy : V × V) : w G (m+2) xy.1 xy.2 ^ 2 ≤ t^2 * Fintype.card {s // Bad xy s} := by
    apply sample_bound t ht; intro p
    by_contra! he
    apply hf; apply contains_of_good_pairs π hom ht p; intro j j' hj
    exact Classical.not_not.mp (he j j' hj)
  let f (p : (xy : V × V) × {s // Bad xy s}) : {F : Cyc G (m+1) // ¬Function.Injective (π ∘ F.val)} :=
    ⟨pairCyc p.2.val.1 p.2.val.2, p.2.prop⟩
  have hi : Function.Injective f := by
    rintro ⟨xy,⟨s,hs⟩⟩ ⟨xy',⟨u,hu⟩⟩ he
    have e := @pair_encode_inj _ G (m+1) ⟨xy,s⟩ ⟨xy',u⟩ (congrArg Subtype.val he)
    cases e; rfl
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_sigma] at hc
  calc Z G (m+2) ≤ ∑ xy, t^2 * Fintype.card {s // Bad xy s} := sum_le_sum fun xy _ ↦ h xy
       _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hc

end TuranTheta
