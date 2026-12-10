import FormalConjecturesUtil

/-! # Uniform finite menu for modular quadratic patterns. -/

namespace E138

/-- On a fixed index interval, all modular quadratic words use at most `q³` templates. -/
theorem good_templates (k q : ℕ) (hq : 0 < q) :
    ∃ T : Finset (Fin k → ℤ), T.card ≤ q^3 ∧ ∀ A D F : ℤ,
      (fun t : Fin k ↦ (A + (t.val : ℤ)*D + (t.val : ℤ)^2*F) % (q : ℤ)) ∈ T := by
  classical
  let P (a : Fin q × Fin q × Fin q) (t : Fin k) : ℤ :=
    ((a.1.val : ℤ) + (t.val : ℤ)*(a.2.1.val : ℤ) + (t.val : ℤ)^2*(a.2.2.val : ℤ)) % (q : ℤ)
  refine ⟨Finset.univ.image P, ?_, ?_⟩
  · calc
      _ ≤ (Finset.univ : Finset (Fin q × Fin q × Fin q)).card := Finset.card_image_le
      _ = _ := by simp; ring
  · have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    let r (x : ℤ) : Fin q := ⟨(x % (q : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg x hq'.ne')).2 (Int.emod_lt_of_pos x hq')⟩
    have hr (x : ℤ) : ((r x).val : ℤ) ≡ x [ZMOD (q : ℤ)] := by
      change (((x % (q : ℤ)).toNat : ℤ)) ≡ x [ZMOD (q : ℤ)]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg x hq'.ne')]
      exact Int.mod_modEq ..
    intro A D F
    refine Finset.mem_image.mpr ⟨(r A, r D, r F), Finset.mem_univ _, funext fun t ↦ ?_⟩
    exact ((hr A).add ((hr D).mul_left (t.val : ℤ))).add ((hr F).mul_left ((t.val : ℤ)^2))

end E138
