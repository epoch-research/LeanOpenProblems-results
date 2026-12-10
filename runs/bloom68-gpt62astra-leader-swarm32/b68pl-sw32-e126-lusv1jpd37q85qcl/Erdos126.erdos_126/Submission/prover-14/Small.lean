import Submission.Basic

namespace Erdos126

theorem card_le_of_nsum_le_sixteen (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hA : A.Nonempty)
    (hsmall : ∀ a ∈ A, ∀ b ∈ A, nsum a b ≤ 16) : A.card ≤ 289 := by
  obtain ⟨x, hx⟩ := hA
  let f (a : ℕ) := (a / a.gcd x, x / a.gcd x)
  let T := Finset.range 17
  have maps : Set.MapsTo f (A : Set ℕ) (↑(T ×ˢ T) : Set (ℕ × ℕ)) := by
    intro a ha
    have h := hsmall a ha x hx
    rw [nsum, Nat.add_div_of_dvd_left (Nat.gcd_dvd_right a x)] at h
    simpa only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, T, f] using
      (And.intro (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans h))
        (Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans h)))
  have inj : Function.Injective f := by
    intro a b h
    have h₁ : a / a.gcd x = b / b.gcd x := congrArg Prod.fst h
    have h₂ : x / a.gcd x = x / b.gcd x := congrArg Prod.snd h
    have hg : a.gcd x = b.gcd x := by
      simpa only [Nat.div_div_self (Nat.gcd_dvd_right _ _) (hpos x hx).ne'] using
        congrArg (fun z ↦ x / z) h₂
    calc a = a / a.gcd x * a.gcd x := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
         _ = b / b.gcd x * b.gcd x := congrArg₂ (· * ·) h₁ hg
         _ = b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  simpa [T] using Finset.card_le_card_of_injOn f maps inj.injOn

end Erdos126
