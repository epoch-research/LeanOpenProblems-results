import Submission.Basic
/-! The diameter of a positive set in normalized sums. -/
namespace Erdos126
theorem nsum_comm (a b : ℕ) : nsum a b = nsum b a := by simp only [nsum, add_comm a b, Nat.gcd_comm a b]
theorem nsum_mul_gcd (a b : ℕ) : nsum a b * a.gcd b = a + b :=
  Nat.div_mul_cancel (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
theorem nsum_self_pos {a : ℕ} (ha : 0 < a) : nsum a a = 2 := by
  unfold nsum
  simp only [Nat.gcd_self]
  rw [← two_mul, Nat.mul_div_cancel _ ha]
private theorem gcd_product_le {a b c : ℕ} (ha : 0<a) (hb : 0<b) :
    a.gcd b * b.gcd c ≤ a.gcd c * b := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) hb)
  rw [← Nat.gcd_mul_right a b c]
  apply Nat.dvd_gcd
  · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · rw [mul_comm c b]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
theorem nsum_triangle {a b c : ℕ} (ha : 0<a) (hb : 0<b) (_hc : 0<c) :
    nsum a c ≤ nsum a b * nsum b c := by
  apply Nat.le_of_mul_le_mul_right (c := a.gcd b * b.gcd c) _
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ hb))
  calc
    nsum a c * (a.gcd b * b.gcd c) ≤ nsum a c * (a.gcd c * b) := by
      apply Nat.mul_le_mul_left; exact gcd_product_le ha hb
    _ = (a+c)*b := by rw [← mul_assoc, nsum_mul_gcd]
    _ ≤ (a+b)*(b+c) := by nlinarith
    _ = _ := by simp only [mul_mul_mul_comm (nsum a b) (nsum b c), nsum_mul_gcd]
theorem exists_diameter (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hA : A.Nonempty) :
    ∃ x ∈ A, ∃ z ∈ A, (∀ a ∈ A, ∀ b ∈ A, nsum a b ≤ nsum x z) ∧
      ∀ y ∈ A, nsum x z ≤ (nsum x y)^2 ∨ nsum x z ≤ (nsum z y)^2 := by
  obtain ⟨⟨x, z⟩, hxz, hmax⟩ :=
    (A ×ˢ A).exists_max_image (fun pair => nsum pair.1 pair.2) (hA.product hA)
  obtain ⟨hx, hz⟩ := Finset.mem_product.mp hxz
  refine ⟨x, hx, z, hz, fun a ha b hb => hmax (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩), ?_⟩
  intro y hy
  have ht := nsum_triangle (hpos x hx) (hpos y hy) (hpos z hz)
  rw [nsum_comm y z] at ht
  rcases le_total (nsum x y) (nsum z y) with h|h
  · right; simpa only [pow_two] using ht.trans (Nat.mul_le_mul_right _ h)
  · left; simpa only [pow_two] using ht.trans (Nat.mul_le_mul_left _ h)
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
      simpa only [Nat.div_div_self (Nat.gcd_dvd_right _ _) (hpos x hx).ne'] using congrArg (fun z ↦ x / z) h₂
    calc a = a / a.gcd x * a.gcd x := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
         _ = b / b.gcd x * b.gcd x := congrArg₂ (· * ·) h₁ hg
         _ = b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  simpa [T] using Finset.card_le_card_of_injOn f maps inj.injOn
end Erdos126
