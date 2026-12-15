import Submission.SeededLayers322

/-!
# Combining independent finite congruence boxes

A finite family of pairwise coprime moduli, together with injective families of
solutions to the same sum-of-powers congruence, combines coordinatewise by CRT.
-/

open Finset
open scoped BigOperators

namespace Polylog322

/-- General coordinatewise CRT for injectively parametrized local boxes.
No primality assumptions are needed, only pairwise coprimality and positivity.
Each tuple is assembled from its specified local residues, the parameter map is
injective, and the sum of kth powers is divisible by the product modulus. -/
theorem combine_finite_boxes {ι : Type} [Fintype ι]
    {α : ι → Type} [∀ i, Fintype (α i)] (k : ℕ) (d : ι → ℕ)
    (hdpos : ∀ i, 0 < d i) (hdcop : Pairwise (Function.onFun Nat.Coprime d))
    (localBox : ∀ i, α i → Fin k → ℕ)
    (hinj : ∀ i, Function.Injective (localBox i))
    (hbound : ∀ i a j, localBox i a j < d i)
    (hmod : ∀ i a, d i ∣ ∑ j, (localBox i a j) ^ k) :
    ∃ raw : ((i : ι) → α i) → Fin k → ℕ,
      Function.Injective raw ∧
      (∀ a j, raw a j < ∏ i, d i) ∧
      (∀ a i j, (raw a j : ZMod (d i)) = (localBox i (a i) j : ZMod (d i))) ∧
      (∀ a, (∏ i, d i) ∣ ∑ j, (raw a j) ^ k) := by
  classical
  let q : ℕ := ∏ i, d i
  have hqpos : 0 < q := by
    dsimp [q]
    exact Finset.prod_pos (fun i _ ↦ hdpos i)
  let : NeZero q := ⟨Nat.ne_of_gt hqpos⟩
  let e : ZMod q ≃+* ∀ i, ZMod (d i) := ZMod.prodEquivPi d hdcop
  let raw : ((i : ι) → α i) → Fin k → ℕ := fun a j ↦
    (e.symm (fun i ↦ (localBox i (a i) j : ZMod (d i)))).val
  have hproject (a : (i : ι) → α i) (j : Fin k) (i : ι) :
      e (raw a j : ZMod q) i = (localBox i (a i) j : ZMod (d i)) := by
    dsimp only [raw]
    rw [ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
  have hres (a : (i : ι) → α i) (i : ι) (j : Fin k) :
      (raw a j : ZMod (d i)) = (localBox i (a i) j : ZMod (d i)) := by
    have h := hproject a j i
    change (ZMod.prodEquivPi d hdcop) (raw a j : ZMod (∏ i, d i)) i = _ at h
    rw [ZMod.prodEquivPi_apply, map_natCast] at h
    exact h
  have hrawinj : Function.Injective raw := by
    intro a b hab
    funext i
    apply hinj i
    funext j
    have hv : (localBox i (a i) j : ZMod (d i)) =
        (localBox i (b i) j : ZMod (d i)) := by
      rw [← hres a i j, ← hres b i j, congrFun hab j]
    have hh := congrArg ZMod.val hv
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (hbound i (a i) j),
      Nat.mod_eq_of_lt (hbound i (b i) j)] using hh
  have hrawmod (a : (i : ι) → α i) :
      q ∣ ∑ j, (raw a j) ^ k := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    apply e.injective
    ext i
    have hz : ((∑ j, (localBox i (a i) j) ^ k : ℕ) : ZMod (d i)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hmod i (a i))
    simpa only [Nat.cast_sum, Nat.cast_pow, map_sum, map_pow, Finset.sum_apply,
      Pi.pow_apply, map_zero, Pi.zero_apply, hproject] using hz
  refine ⟨raw, hrawinj, ?_, hres, hrawmod⟩
  intro a j
  dsimp only [raw]
  exact ZMod.val_lt _

end Polylog322
