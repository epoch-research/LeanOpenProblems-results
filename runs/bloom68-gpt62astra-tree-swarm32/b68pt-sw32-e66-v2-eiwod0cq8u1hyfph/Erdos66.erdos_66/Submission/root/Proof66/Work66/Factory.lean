import Submission.Proof66.Research.HashPrime
import Submission.Proof66.Work66.SlopeSlot
import Submission.Proof66.Work66.Protected
/-! # Construction of the protected parabolic slots used in the mixed-radix model -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Slot
open Finset Filter Erdos66.SlopeData Erdos66Hash
noncomputable section

/-- Fixed consecutive integer denominators with independent twisted square classes yield,
over all sufficiently large primes with the prescribed signs, a protected slot for any
pair of guard widths (here both widths equal `S`). `D` is the virtual dimension and `r`
the square-root degree parameter. -/
theorem eventually_exists_protected {T J η D r : ℕ} (f : Fin J → Bool)
    (hT : 0<T) (hη : 0<η) (hD : 0<D) (hDr : D≤r^2)
    (hind : ∀ t : Finset (Fin J), t.Nonempty → ¬IsSquare (∏ i ∈ t, (c (fun j : Fin J => T+j.val) η f i : ℚ))) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], (∀ i : Fin J, legendreSym p (T+i.val) = if f i then -1 else 1) →
      legendreSym p η = -1 → ∀ S : ℕ, 1<S → ∃ l : E66.Slot,
        l.p=p ∧ l.S=S ∧ Real.log l.C ≤ (3/(D:ℝ))*Real.log p ∧ IsProtected T J r l ∧
          ∀ u x : ℕ, l.val u x = ((x : ZMod p)^2 / (↑(T+u) : ZMod p)).val := by
  classical
  let d (i : Fin J) := T + i.val
  have hd (i : Fin J) : 0 < d i := by dsimp [d]; omega
  have hi : Function.Injective d := fun i j hij => Fin.ext <| Nat.add_left_cancel hij
  filter_upwards [eventually_prime_hash d η f hd hη hi hind D r hD hDr, eventually_gt_atTop (castThreshold d η f),
    eventually_gt_atTop (2*(T+J)), eventually_gt_atTop 2] with p hc hp hbig htwo pp hχ hχη S hS
  obtain ⟨α,hα⟩ := exists_roots_of_legendre (d := d) (s := f) hχ hχη
  obtain ⟨N,H,hlog,hH⟩ := hc α hα
  letI : Nonempty (Fin N) := ⟨H 0⟩
  let l := mkParabolicSlot p S T hS H
  have key : HashInStrips d (signClass f) (theta d η f α) H (2*r-1) := by
    intro B v h b ht hs μ V hV
    convert! hH B v h b ht hs μ V hV using 1
    apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]
  have hf := castFacts_of_lt_char (ZMod p) hd hη hi hp
  refine ⟨l,rfl,rfl,?_,?_,fun u x => rfl⟩
  · simpa [l] using hlog
  · apply isProtected_mk_of_irregular hS hT htwo hbig H
    intro K sx sy
    exact not_regular_slope_left d η f H hα hf key l rfl (fun i x _ => mkParabolicSlot_cast_val _ _)
      (fun i x _ y _ => (mkParabolicSlot_col_eq_iff _ _ _ _).mp) T K (fun _ => rfl) sx sy

/-- The explicit private-prime hypotheses used to choose a progression for the
physical characteristic imply the squareclass independence of the slot factory. -/
theorem eventually_exists_protected_private {T J η D r : ℕ} (f : Fin J → Bool)
    (hT : 0<T) (hη : 0<η) (hD : 0<D) (hDr : D≤r^2) (q : Fin J → ℕ)
    (hpq : ∀ i, (q i).Prime) (hq : ∀ i, q i ∣ (T+i.val)) (hq2 : ∀ i, ¬q i^2 ∣ (T+i.val))
    (hother : ∀ i j : Fin J, i≠j → ¬q i ∣ (T+j.val)) (hcop : ∀ i, ¬q i ∣ η) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], (∀ i : Fin J, legendreSym p (T+i.val) = if f i then -1 else 1) →
      legendreSym p η = -1 → ∀ S : ℕ, 1<S → ∃ l : E66.Slot,
        l.p=p ∧ l.S=S ∧ Real.log l.C ≤ (3/(D:ℝ))*Real.log p ∧ IsProtected T J r l ∧
          ∀ u x : ℕ, l.val u x = ((x : ZMod p)^2 / (↑(T+u) : ZMod p)).val :=
  eventually_exists_protected f hT hη hD hDr (fun _ hs =>
    prod_c_nonsquare_of_private_primes (fun i : Fin J => T+i.val) q η f hpq hq hq2 hother hcop hs)

end
end E66.Slot
