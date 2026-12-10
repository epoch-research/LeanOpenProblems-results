import Submission.Base

/-! Bounds on the relative height `redPlus` and the existence of a far anchor. -/

namespace Erdos126

theorem redPlus_comm (x y : ℕ) : redPlus x y = redPlus y x := by
  simp only [redPlus, Nat.add_comm x y, Nat.gcd_comm x y]

theorem redPlus_self {x : ℕ} (hx : 0 < x) : redPlus x x = 2 := by
  rw [redPlus, Nat.gcd_self, ← two_mul, Nat.mul_div_cancel _ hx]

/-- Multiplicative triangle inequality for the reduced sum. -/
theorem redPlus_triangle {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) :
    redPlus x z ≤ redPlus x y * redPlus y z := by
  -- The product of the intermediate gcds divides both `x * y` and `z * y`.
  have hd : x.gcd y * y.gcd z ∣ x.gcd z * y := by
    rw [← Nat.gcd_mul_right x y z]
    apply Nat.dvd_gcd
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
    · rw [Nat.mul_comm z y]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
  apply Nat.le_of_mul_le_mul_right (c := x.gcd y * y.gcd z) ?_
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) (Nat.gcd_pos_of_pos_left _ hy))
  calc
    redPlus x z * (x.gcd y * y.gcd z) ≤ redPlus x z * (x.gcd z * y) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) hy) hd)
    _ = (x + z) * y := by rw [← Nat.mul_assoc, redPlus_mul_gcd]
    _ ≤ (x + y) * (y + z) := by nlinarith [Nat.zero_le (x * z), Nat.zero_le (y * y)]
    _ = (redPlus x y * redPlus y z) * (x.gcd y * y.gcd z) := by
      rw [← redPlus_mul_gcd x y, ← redPlus_mul_gcd y z]
      ac_rfl

/-- With one positive anchor fixed, the two reduced coordinates are below `M`
whenever their sum is at most `M`, and together they determine the element. -/
theorem card_le_sq_of_redPlus_le {A : Finset ℕ} {x M : ℕ} (hx : 0 < x)
    (hpos : ∀ y ∈ A, 0 < y) (h : ∀ y ∈ A, redPlus x y ≤ M) : A.card ≤ M ^ 2 := by
  have hu_pos (y : ℕ) : 0 < x / x.gcd y :=
    Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hx)
  have hc : A.card ≤ ((Finset.range M).product (Finset.range M)).card := by
    apply Finset.card_le_card_of_injOn fun y => (x / x.gcd y, y / x.gcd y)
    · intro y hy
      have hsum := h y hy
      rw [redPlus, Nat.add_div_of_dvd_right (Nat.gcd_dvd_left x y)] at hsum
      have hv : 0 < y / x.gcd y := Nat.div_pos (Nat.le_of_dvd (hpos y hy) (Nat.gcd_dvd_right ..))
        (Nat.gcd_pos_of_pos_left _ hx)
      have hu := hu_pos y
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩ <;>
        dsimp only <;> omega
    · intro y _ z _ heq
      have hu : x / x.gcd y = x / x.gcd z := congrArg Prod.fst heq
      have hv : y / x.gcd y = z / x.gcd z := congrArg Prod.snd heq
      have hg : x.gcd y = x.gcd z := by
        apply Nat.eq_of_mul_eq_mul_left (hu_pos y)
        calc
          x / x.gcd y * x.gcd y = x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
          _ = x / x.gcd y * x.gcd z := by rw [hu, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
      calc
        y = y / x.gcd y * x.gcd y := (Nat.div_mul_cancel (Nat.gcd_dvd_right ..)).symm
        _ = z := by rw [hv, hg, Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  simpa [pow_two] using hc

/-- At least half of `A` is far from one endpoint of a pair of maximal height. -/
theorem exists_far_anchor (A : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x) (hcard : 256 ≤ A.card) :
    ∃ M : ℕ, ∃ a ∈ A, ∃ B : Finset ℕ,
      16 ≤ M ∧ B ⊆ A ∧ (∀ b ∈ B, b ≠ a) ∧ A.card ≤ 2 * B.card ∧
      (∀ x ∈ A, ∀ y ∈ A, redPlus x y ≤ M) ∧ (∀ b ∈ B, M ≤ redPlus a b ^ 2) := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨x, z⟩, hxz, htop⟩ := (A.product A).exists_max_image
    (fun p => redPlus p.1 p.2) (hne.product hne)
  obtain ⟨hx, hz⟩ := Finset.mem_product.mp hxz
  let M := redPlus x z
  have hmax (u : ℕ) (hu : u ∈ A) (v : ℕ) (hv : v ∈ A) : redPlus u v ≤ M :=
    htop (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)
  have hM : 16 ≤ M := by
    apply (sq_le_sq₀ (Nat.zero_le 16) (Nat.zero_le M)).mp
    exact hcard.trans (card_le_sq_of_redPlus_le (hpos x hx) hpos (hmax x hx))
  let far (a : ℕ) := A.filter fun b => M ≤ redPlus a b ^ 2
  have hcover : A ⊆ far x ∪ far z := by
    intro b hb
    have htri := redPlus_triangle (z := z) (hpos x hx) (hpos b hb)
    rw [redPlus_comm b z] at htri
    have hfar : M ≤ redPlus x b ^ 2 ∨ M ≤ redPlus z b ^ 2 := by
      rcases le_total (redPlus x b) (redPlus z b) with h | h
      · right
        simpa only [pow_two] using htri.trans (Nat.mul_le_mul_right _ h)
      · left
        simpa only [pow_two] using htri.trans (Nat.mul_le_mul_left _ h)
    exact Finset.mem_union.mpr (hfar.imp (fun h => Finset.mem_filter.mpr ⟨hb, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨hb, h⟩))
  have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hex : ∃ a ∈ A, A.card ≤ 2 * (far a).card := by
    rcases le_total (far x).card (far z).card with h | h
    · exact ⟨z, hz, by omega⟩
    · exact ⟨x, hx, by omega⟩
  obtain ⟨a, ha, hbig⟩ := hex
  have hfar (b : ℕ) (hb : b ∈ far a) : M ≤ redPlus a b ^ 2 := (Finset.mem_filter.mp hb).2
  refine ⟨M, a, ha, far a, hM, Finset.filter_subset _ _, ?_, hbig, hmax, hfar⟩
  intro b hb heq
  have hself := hfar b hb
  rw [heq, redPlus_self (hpos a ha)] at hself
  omega

end Erdos126
