import Submission.LCWords

/-! # Coarse states of two affine toral clocks -/

namespace LogCut

abbrev Clock (D : ℕ) := Fin D → ℝ

abbrev State (D : ℕ) := (Fin D → ℤ) × (Fin D → ℤ) × (Fin D → ℤ)

/-- Two ordinary bin vectors and the dyadic radius bins of the second clock. -/
noncomputable def state {D : ℕ} (m : ℕ) (x z : Clock D) : State D :=
  (fun j => bin m (x j), fun j => bin m (z j), fun j => radbin m (z j))

open Finset

/-- Every coarse state word of two affine clocks belongs to one finite dictionary.
Each coordinate costs `14 + 14 + 37` in the exponent. -/
theorem stateDictionary (m l D : ℕ) (hm : 0 < m) (hl : 0 < l) :
    ∃ S : Finset (Fin l → State D), S.card ≤ (128*(m+1)*(l+1))^(65*D) ∧
      ∀ x y z w : Clock D,
        (fun i : Fin l => state m (fun j => x j + (i.val : ℝ)*y j)
          (fun j => z j + (i.val : ℝ)*w j)) ∈ S := by
  classical
  let K := 128*(m+1)*(l+1)
  obtain ⟨B, hB, memB⟩ := binDictionary m l
  obtain ⟨R, hR, memR⟩ := radbinDictionary m l hm hl
  obtain ⟨BV, hBV, memBV⟩ := zipDictionary (α := fun _ : Fin D => ℤ) (fun _ => B)
  obtain ⟨RV, hRV, memRV⟩ := zipDictionary (α := fun _ : Fin D => ℤ) (fun _ => R)
  have hb : BV.card ≤ (K^14)^D :=
    (show BV.card ≤ B.card^D by simpa using hBV).trans (Nat.pow_le_pow_left hB D)
  have hr : RV.card ≤ (K^37)^D :=
    (show RV.card ≤ R.card^D by simpa using hRV).trans (Nat.pow_le_pow_left hR D)
  let collect (p : (Fin l → Fin D → ℤ) × (Fin l → Fin D → ℤ) × (Fin l → Fin D → ℤ))
      (i : Fin l) : State D := (p.1 i, p.2.1 i, p.2.2 i)
  refine ⟨(BV ×ˢ (BV ×ˢ RV)).image collect, card_image_le.trans ?_, ?_⟩
  · simp only [card_product]
    calc
      BV.card * (BV.card * RV.card) ≤ (K^14)^D * ((K^14)^D * (K^37)^D) :=
        Nat.mul_le_mul hb (Nat.mul_le_mul hb hr)
      _ = (K^(14 + (14+37)))^D := by simp only [pow_add, mul_pow]
      _ = K^(65*D) := (pow_mul K 65 D).symm
  intro x y z w
  let u (a b : Clock D) (i : Fin l) (j : Fin D) := bin m (a j + (i.val : ℝ)*b j)
  let v (i : Fin l) (j : Fin D) := radbin m (z j + (i.val : ℝ)*w j)
  have hu (a b : Clock D) : u a b ∈ BV := memBV _ (fun j => memB (a j) (b j))
  have hv : v ∈ RV := memRV _ (fun j => memR (z j) (w j))
  exact mem_image.mpr ⟨(u x y, u z w, v),
    mem_product.mpr ⟨hu x y, mem_product.mpr ⟨hu z w, hv⟩⟩, rfl⟩

end LogCut
