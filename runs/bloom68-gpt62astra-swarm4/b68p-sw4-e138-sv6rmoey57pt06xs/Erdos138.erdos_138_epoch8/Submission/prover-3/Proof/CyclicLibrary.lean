import Submission.Proof.CyclicSparse

/-!
# Per-row masks on a prime cycle

The bound pays for the distinct masks above a *fixed projected row*. They may be
completely different for different rows, and arbitrarily many lifts may share a mask.
-/

namespace Erdos138.FiberTransfer

open Finset

/-- Avoid every mask in a bounded library at every unit-step progression on the prime cycle. -/
theorem avoid_cyclic_library {p k B : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkp : k ≤ p)
    (L : ZMod p → ZMod p → Finset (Fin k → Fin 2))
    (size : ∀ a d, d ≠ 0 → (L a d).card ≤ B) (bound : 4 * p * k^2 * B ≤ 2^k) :
    ∃ f : ZMod p → Fin 2, ∀ a d, d ≠ 0 → ∀ m ∈ L a d, ¬∀ j : Fin k,
      f (a + (j.val : ZMod p)*d) = m j := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let Step := {d : ZMod p // d ≠ 0}
  let Row := ZMod p × Step
  let I := (r : Row) × ↥(L r.1 r.2.val)
  let e (i : I) (j : Fin k) := i.1.1 + (j.val : ZMod p) * i.1.2.val
  have he (i : I) : Function.Injective (e i) := by
    intro a b h
    have eq : (a.val : ZMod p) * i.1.2.val = (b.val : ZMod p) * i.1.2.val := add_left_cancel h
    apply Fin.ext
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (a.isLt.trans_le hkp),
      Nat.mod_eq_of_lt (b.isLt.trans_le hkp)] using congrArg ZMod.val (mul_right_cancel₀ i.1.2.prop eq)
  let Q := Fin k × Fin k × Step
  let place (i : I) (q : Q) : Row := (e i q.1 - (q.2.1.val : ZMod p)*q.2.2.val, q.2.2)
  let R (i : I) : Finset Row := univ.image (place i)
  let D (i : I) : Finset I := (R i).sigma (fun r ↦ (univ : Finset ↥(L r.1 r.2.val)))
  have hover (i l : I) (a b : Fin k) (h : e i a = e l b) : l ∈ D i := by
    refine mem_sigma.mpr ⟨mem_image.mpr ⟨(a,b,l.1.2),mem_univ _,Prod.ext ?_ rfl⟩,mem_univ _⟩
    change e i a - (b.val : ZMod p)*l.1.2.val = l.1.1
    rw [h]; exact add_sub_cancel_right ..
  have hD (i : I) : 4 * (D i).card ≤ 2^k := by
    have hstep : Fintype.card Step ≤ p := (Fintype.card_subtype_le _).trans_eq (ZMod.card p)
    have hR : (R i).card ≤ k^2 * p := calc
      _ ≤ (univ : Finset Q).card := card_image_le
      _ = k * (k * Fintype.card Step) := by simp [Q]
      _ ≤ k * (k * p) := by gcongr
      _ = _ := by ring
    have hD' : (D i).card ≤ k^2*p*B := calc
      _ = ∑ z ∈ R i, (L z.1 z.2.val).card := by
        change (#((R i).sigma (fun r ↦ (univ : Finset ↥(L r.1 r.2.val))))) = _
        rw [Finset.card_sigma]; simp only [card_univ, Fintype.card_coe]
      _ ≤ ∑ _z ∈ R i, B := sum_le_sum (fun z _ ↦ size z.1 z.2.val z.2.prop)
      _ = (R i).card*B := by simp
      _ ≤ k^2*p*B := Nat.mul_le_mul_right _ hR
    calc
      4 * (D i).card ≤ 4 * (k^2*p*B) := Nat.mul_le_mul_left _ hD'
      _ = 4*p*k^2*B := by ring
      _ ≤ _ := bound
  have hM : 2 < 2^k := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨f,hf⟩ := PrimeSpectrum.exists_avoid_masks_of_sparse e (fun i ↦ i.2.val) D he hover hM hD
  exact ⟨f,fun a d hd m hm ↦ hf ⟨(a,⟨d,hd⟩),⟨m,hm⟩⟩⟩

end Erdos138.FiberTransfer
