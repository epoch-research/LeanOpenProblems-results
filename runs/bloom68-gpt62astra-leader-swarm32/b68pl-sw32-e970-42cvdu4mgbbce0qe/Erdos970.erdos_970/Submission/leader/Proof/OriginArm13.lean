import Submission.Proof.Origin13
import Submission.Proof.HostLaw20

/-! # Handoff from a zero-based inverse to the normalized host arm

`normalized` retains the inverse's particular shifted marks at all primes,
so `Dense.avoids` is valid without a hypothesis on the origin at primes
outside the queried finite set. The common integer `1-a` realizes the
shifted palette on precisely the finite set used for the host square. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Origin13
open Finset HostArm20

lemma dense_shift {δ : ℝ} {w N G : ℕ} {D : Finset ℕ} {h : ℚ} {r : ℕ→ℤ}
    (A : Dense δ w N G D h r) (k : ℤ) (s : ℕ→ℤ)
    (hs : ∀ p : ℕ, p.Prime → Int.ModEq p (r p+k) (s p)) : Dense δ w N G D (h+k) s := by
  refine ⟨A.sub,A.card,A.rough,?_⟩
  intro d hd p hp hG hn
  apply A.avoids d hd p hp hG
  exact fun ht => hn ((good_iff h k r s p (hs p hp)).mpr ht)

/-- The original `[a,a+Y)` primorial count is the true `[1,1+Y)` count on
exactly the shifted inverse arm, with its common signed lift made explicit. -/
theorem normalized (a : ℤ) (H : ℕ) (P : Finset ℕ) {δ : ℝ} {w N G : ℕ}
    {D : Finset ℕ} {h : ℚ} {r : ℕ→ℤ}
    (A : Dense δ w N G D h r) (hr : ∀ p∈P, Int.ModEq p (-a) (r p)) :
    Dense δ w N G D (h+1) (fun p=>r p+1) ∧
    (∀ p∈P, Int.ModEq p (1-a) (r p+1)) ∧
    ((Ico a (a+H)).filter fun x => ∀ p∈P, ¬(p:ℤ)∣x).card =
      ((Ico 1 (1+(H:ℤ))).filter fun x => ∀p∈P,¬Int.ModEq p x (r p+1)).card := by
  have he : ∀ p∈P, Int.ModEq p (1-a) (r p+1) := by
    intro p hp
    convert (hr p hp).add_right (1:ℤ) using 1; ring
  exact ⟨dense_shift A 1 _ (fun p _ => Int.ModEq.refl _), he, exact_sieve a H P _ he⟩

/-- Canonical zero-based residue representatives from `(-a) % p`. -/
theorem canonical (a : ℤ) (p : ℕ) : Int.ModEq p (-a) ((-a) % (p:ℤ)) := (Int.mod_modEq _ _).symm

end Erdos970.Origin13
