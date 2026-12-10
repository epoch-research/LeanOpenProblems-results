import Submission.Proof66.Work66.CurveSlot
import Submission.Proof66.Research.SlopeBounds

/-! # Certified nonregularity bound for cleared slopes in a parabola slot -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Slot

open Finset Erdos66.SlopeData

section Bound

variable {J P : ℕ} [Fact P.Prime] {T : Type*} (d : Fin J → ℕ) (η : ℕ)
    (flags : Fin J → Bool) {α : Fin J → ZMod P} (H : ZMod P → T) {k : ℕ}
    (hα : ∀ i, α i ^ 2 = (c d η flags i : ZMod P)) (hf : CastFacts (ZMod P) d η flags)
    (hH : HashInStrips d (signClass flags) (theta d η flags α) H k)
    (l : E66.Slot) (hp : l.p = P)
    (hl : ∀ i : Fin J, ∀ x < P, (l.val i.val x : ZMod P) = (x:ZMod P)^2 / d i)
    (hc : ∀ i : Fin J, ∀ x < P, ∀ y < P, l.col i.val x = l.col i.val y →
      H ((x:ZMod P)/d i) = H ((y:ZMod P)/d i))

include hα hf hH hp hl hc

open scoped Classical in
/-- The split bound for arbitrary root-family indices in a single ordinary
coefficient-sum strip, specialized to the concrete SlopeData API. -/
theorem not_regular_slope_fin (I : Finset (Fin J)) (v : Fin J → Fin J) (h : ℕ)
    (hstrip : ∀ i ∈ I, d i + d (v i) = h) (sx sy : ℕ) :
    (I.filter fun i ↦ ¬l.regular i.val (v i).val sx sy).card ≤ 2*k := by
  apply card_not_regular_fin hf.d_ne_zero (fun i j ↦ ?_) (fun i j ↦ ?_)
    hf.eta_ne_zero hf.mass_ne_zero (theta_sq_mul d η flags hα) hH l hp hl hc I v h hstrip sx sy
  · simpa using hf.dSum_ne_zero i j
  · cases h : flags i ^^ flags j <;> simp [signClass, h]

open scoped Classical in
/-- For the true natural tag pairs `(u,v)` with `u+v=a`, the shift `dᵢ=t+i`
makes the coefficient sum fixed. There is no modular wrap factor in this lemma. -/
theorem not_regular_slope_pairs (t a : ℕ) (hshift : ∀ i : Fin J, d i = t+i.val) (sx sy : ℕ) :
    (((range J) ×ˢ (range J)).filter fun z ↦ z.1+z.2=a ∧ ¬l.regular z.1 z.2 sx sy).card ≤ 2*k := by
  apply card_bad_nat_pairs_le_fin l
  apply not_regular_slope_fin d η flags H hα hf hH l hp hl hc (stripDomain J a) (stripPartner a) (2*t+a)
  intro i hi
  rw [hshift, hshift]
  have := strip_sum hi
  omega

open scoped Classical in
/-- Version with the right tag supplied as the truncated natural complement `a-u`. -/
theorem not_regular_slope_left (t a : ℕ) (hshift : ∀ i : Fin J, d i = t+i.val) (sx sy : ℕ) :
    ((range J).filter fun u ↦ u ≤ a ∧ a-u < J ∧ ¬l.regular u (a-u) sx sy).card ≤ 2*k :=
  card_bad_nat_left_le_pairs l (not_regular_slope_pairs d η flags H hα hf hH l hp hl hc t a hshift sx sy)

end Bound

end E66.Slot
