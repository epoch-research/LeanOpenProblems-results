import Submission.PairDefs

/-! # Bounds for the height of a reduced pair -/

namespace Erdos126

theorem rheight_comm (x y : ℕ) : rheight x y = rheight y x := by
  simp only [rheight, max_comm x y, Nat.gcd_comm x y]

theorem rheight_self {x : ℕ} (hx : 0 < x) : rheight x x = 1 := by
  simp [rheight, Nat.div_self hx]

private theorem reduced_coords_mem_Icc {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x / x.gcd y ∈ Set.Icc 1 (rheight x y) ∧ y / x.gcd y ∈ Set.Icc 1 (rheight x y) :=
  ⟨⟨Nat.div_gcd_pos_of_pos_left y hx, Nat.div_le_div_right (le_max_left x y)⟩,
   ⟨Nat.div_gcd_pos_of_pos_right x hy, Nat.div_le_div_right (le_max_right x y)⟩⟩

private theorem rheight_mul_right (x y : ℕ) {k : ℕ} (hk : 0 < k) :
    rheight (x * k) (y * k) = rheight x y := by
  simp only [rheight, ← max_mul, Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ hk]

theorem rheight_triangle {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    rheight x z ≤ rheight x y * rheight y z := by
  let g := x.gcd y
  let k := y.gcd z
  -- Multiply the two reduced numerators, and likewise the two reduced denominators.
  let u := x / g * (y / k)
  let v := y / g * (z / k)
  have cancel (s t : ℕ) (hs : g ∣ s) (ht : k ∣ t) :
      (s / g * (t / k)) * (g * k) = s * t := by
    rw [Nat.mul_mul_mul_comm, Nat.div_mul_cancel hs, Nat.div_mul_cancel ht]
  have hu : u * (g * k) = x * y := cancel x y (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_left y z)
  have hv : v * (g * k) = y * z := cancel y z (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_right y z)
  have hpos : 0 < g * k :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left y hx) (Nat.gcd_pos_of_pos_right y hz)
  obtain ⟨h₁, h₂⟩ := reduced_coords_mem_Icc hx hy
  obtain ⟨h₃, h₄⟩ := reduced_coords_mem_Icc hy hz
  calc
    rheight x z = rheight (x * y) (z * y) := (rheight_mul_right x z hy).symm
    _ = rheight (u * (g * k)) (v * (g * k)) := by rw [hu, hv, Nat.mul_comm z y]
    _ = rheight u v := rheight_mul_right u v hpos
    _ ≤ max u v := Nat.div_le_self _ _
    _ ≤ rheight x y * rheight y z :=
      max_le (Nat.mul_le_mul h₁.2 h₃.2) (Nat.mul_le_mul h₂.2 h₄.2)

theorem height_le_rsum {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : rheight x y ≤ rsum x y :=
  Nat.div_le_div_right (max_le (le_add_of_nonneg_right hy.le) (le_add_of_nonneg_left hx.le))

theorem rsum_le_twice_height {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    rsum x y ≤ 2 * rheight x y := by
  obtain ⟨hu, hv⟩ := reduced_coords_mem_Icc hx hy
  rw [rsum, Nat.add_div_of_dvd_right (Nat.gcd_dvd_left x y), two_mul]
  exact Nat.add_le_add hu.2 hv.2

theorem rdiff_le_twice_height {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    rdiff x y ≤ 2 * rheight x y := calc
  rdiff x y ≤ rsum x y := Nat.div_le_div_right (Nat.add_le_add (Nat.sub_le x y) (Nat.sub_le y x))
  _ ≤ 2 * rheight x y := rsum_le_twice_height hx hy

theorem card_le_of_height_le {B : Finset ℕ} {a H : ℕ} (ha : 0 < a) (hB : ∀ x ∈ B, 0 < x)
    (hh : ∀ x ∈ B, rheight a x ≤ H) : B.card ≤ (H + 1) ^ 2 := by
  let f (x : ℕ) : ℕ × ℕ := (a / a.gcd x, x / a.gcd x)
  -- Dividing `a` by the first coordinate recovers the gcd, so we can recover `x`.
  have recover : Function.LeftInverse (fun p : ℕ × ℕ => p.2 * (a / p.1)) f := by
    intro x
    dsimp [f]
    rw [Nat.div_div_self (Nat.gcd_dvd_left a x) ha.ne', Nat.div_mul_cancel (Nat.gcd_dvd_right a x)]
  let R := Finset.range (H + 1)
  calc
    B.card ≤ (R ×ˢ R).card := by
      refine Finset.card_le_card_of_injOn f ?_ recover.injective.injOn
      intro x hx
      obtain ⟨hu, hv⟩ := reduced_coords_mem_Icc ha (hB x hx)
      have h := hh x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hu.2.trans h)),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hv.2.trans h))⟩
    _ = (H + 1) ^ 2 := by simp [R, pow_two]

end Erdos126
