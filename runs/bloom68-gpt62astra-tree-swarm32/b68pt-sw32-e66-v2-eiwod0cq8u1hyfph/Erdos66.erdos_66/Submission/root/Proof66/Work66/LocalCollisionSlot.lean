import Submission.Proof66.Work66.Local
import Submission.Proof66.Research.LocalCollision

/-! # Bounding the nonregular tag count in a parabola slot -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Slot

open Finset Erdos66.LocalCollision

private theorem mem_bad_iff' {ι T K : Type*} [Field K] {Z : ι → Type*}
    {I : Finset ι} {R : ∀ i, Set (Z i)} {f : ∀ i, Z i → K} {H : K → T} {i : ι} :
    i ∈ bad I R f H ↔ i ∈ I ∧ ¬ Set.InjOn (H ∘ f i) (R i) := by
  classical
  simp [bad]

open scoped Classical in
/-- For a fixed target and sum of coefficients, the number of nonregular tags is
at most twice the line collision bound from the scalar hash. `left` and `right`
need not be different. This version allows arbitrary color codes, provided
equality of slot colors implies equality under the hash. -/
theorem card_not_regular_le_of_code {ι T : Type*} {P : ℕ} [Fact P.Prime]
    (l : E66.Slot) (hp : l.p = P) (I : Finset ι) (left right : ι → ℕ)
    (d e : ι → ZMod P) (H : ZMod P → T) (θ : ι → ZMod P) (χ : ι → Bool)
    (C : Bool → ZMod P) (sx sy : ℕ) (s : ZMod P) {k : ℕ}
    (hl : ∀ i ∈ I, ∀ x < P, (l.val (left i) x : ZMod P) = (x:ZMod P)^2 / d i)
    (hr : ∀ i ∈ I, ∀ x < P, (l.val (right i) x : ZMod P) = (x:ZMod P)^2 / e i)
    (hcol : ∀ i ∈ I, ∀ x < P, ∀ y < P, l.col (left i) x = l.col (left i) y →
      H ((x:ZMod P) / d i) = H ((y:ZMod P) / d i))
    (hs : s ≠ 0) (hd : ∀ i ∈ I, d i ≠ 0) (he : ∀ i ∈ I, e i ≠ 0)
    (hds : ∀ i ∈ I, d i + e i = s) (hC : ∀ i ∈ I, C (χ i) ≠ 0)
    (hθ : ∀ i ∈ I, θ i ^ 2 * d i = C (χ i) * e i)
    (hH : ∀ (b : Bool) V, V ≠ 0 → (colliding (classSet I χ b) H θ (sx/s) V).card ≤ k) :
    (I.filter fun i ↦ ¬l.regular (left i) (right i) sx sy).card ≤ 2 * k := by
  classical
  let R (i : ι) : Set (ℕ × ℕ) := ↑(l.roots (left i) (right i) sx sy)
  have hm {i : ι} {z : ℕ × ℕ} (hz : z ∈ R i) :
      (z.1<P ∧ z.2<P) ∧ ((z.1+z.2)%P=sx ∧ (l.val (left i) z.1 + l.val (right i) z.2)%P=sy) := by
    simpa [R, E66.Slot.roots, hp] using hz
  have hb := root_family I d e H θ χ C R (fun _ z ↦ ((z.1 : ZMod P), (z.2 : ZMod P))) sx sy s
      (k := k) (fun i _ ↦ bounded_pair_injOn <| fun _ hz ↦ (hm hz).1) (fun i hi z hz ↦ ?_)
      hs hd he hds hC hθ hH
  · apply le_trans (card_le_card ?_) hb
    intro i hi
    obtain ⟨hi,hirr⟩ := mem_filter.mp hi
    apply mem_bad_iff'.mpr ⟨hi, ?_⟩
    intro hreg
    apply hirr
    intro x hx y hy heq
    exact hreg hx hy (hcol i hi _ (hm hx).1.1 _ (hm hy).1.1 heq)
  · rcases hm hz with ⟨⟨hx,hy⟩,hx',hy'⟩
    constructor
    · simpa using congr_arg (Nat.cast : ℕ → ZMod P) hx'
    · simpa [hl i hi z.1 hx, hr i hi z.2 hy] using congr_arg (Nat.cast : ℕ → ZMod P) hy'

open scoped Classical in
/-- Specialization when slot colors are literally the hash of the normalized
abscissa rather than a more refined code. No restrictions on the target needed. -/
theorem card_not_regular_le_of_hash {ι : Type*} {P : ℕ} [Fact P.Prime]
    (l : E66.Slot) (hp : l.p = P) (I : Finset ι) (left right : ι → ℕ)
    (d e : ι → ZMod P) (H : ZMod P → ℕ) (θ : ι → ZMod P) (χ : ι → Bool)
    (C : Bool → ZMod P) (sx sy : ℕ) (s : ZMod P) {k : ℕ}
    (hl : ∀ i ∈ I, ∀ x < P, (l.val (left i) x : ZMod P) = (x:ZMod P)^2 / d i)
    (hr : ∀ i ∈ I, ∀ x < P, (l.val (right i) x : ZMod P) = (x:ZMod P)^2 / e i)
    (hcol : ∀ i ∈ I, ∀ x < P, l.col (left i) x = H ((x:ZMod P) / d i))
    (hs : s ≠ 0) (hd : ∀ i ∈ I, d i ≠ 0) (he : ∀ i ∈ I, e i ≠ 0)
    (hds : ∀ i ∈ I, d i + e i = s) (hC : ∀ i ∈ I, C (χ i) ≠ 0)
    (hθ : ∀ i ∈ I, θ i ^ 2 * d i = C (χ i) * e i)
    (hH : ∀ (b : Bool) V, V ≠ 0 → (colliding (classSet I χ b) H θ (sx/s) V).card ≤ k) :
    (I.filter fun i ↦ ¬l.regular (left i) (right i) sx sy).card ≤ 2 * k :=
  card_not_regular_le_of_code l hp I left right d e H θ χ C sx sy s hl hr
    (fun i hi x hx y hy ↦ by rw [hcol i hi x hx, hcol i hi y hy]; exact id) hs hd he hds hC hθ hH

end E66.Slot
