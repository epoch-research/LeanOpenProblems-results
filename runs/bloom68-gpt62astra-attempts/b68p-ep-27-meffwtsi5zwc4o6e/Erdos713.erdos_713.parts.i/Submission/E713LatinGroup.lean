import Submission.E713LatinMetric

/-! # A finite group with more than three quarters self-inverses has binary order -/

namespace E713.Latin

open Equiv
noncomputable section

/-- The strict three-quarters test. Intersect four left translates of the dense set.
For an involution `g` this gives both `x` and `h*x` commuting with `g`, hence all `h`.
Every element is then a product of two commuting involutions. -/
theorem binary_group_order {G : Type*} [Group G] [Fintype G]
    (h : avg (fun g : G ↦ bit (g ^ 2 ≠ 1)) < 1/4) : ∃ a : ℕ, Nat.card G = 2 ^ a := by
  let B := fun g : G ↦ bit (g ^ 2 ≠ 1)
  have tr (g : G) : avg (fun x ↦ B (g*x)) = avg B := avg_perm (Equiv.mulLeft g) B
  have four (a b c d : G) : ∃ x : G,
      (a*x)^2 = 1 ∧ (b*x)^2 = 1 ∧ (c*x)^2 = 1 ∧ (d*x)^2 = 1 := by
    obtain ⟨x, hx⟩ := exists_le_avg fun x : G ↦ B (a*x) + B (b*x) + B (c*x) + B (d*x)
    simp only [avg_add, tr] at hx
    change avg B < _ at h
    have hall : B (a*x) + B (b*x) + B (c*x) + B (d*x) < 1 := by linarith
    have nn (g : G) : 0 ≤ B g := bit_nonneg _
    have yes {g : G} (hg : B g < 1) : g^2 = 1 := not_ne_iff.mp (not_of_bit_lt_one hg)
    exact ⟨x, yes (by linarith [nn (b*x), nn (c*x), nn (d*x)]),
      yes (by linarith [nn (a*x), nn (c*x), nn (d*x)]),
      yes (by linarith [nn (a*x), nn (b*x), nn (d*x)]),
      yes (by linarith [nn (a*x), nn (b*x), nn (c*x)])⟩
  have selfInv {g : G} (hg : g^2 = 1) : g⁻¹ = g := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hg)
  have comm {a b : G} (ha : a^2 = 1) (hb : b^2 = 1) (hab : (a*b)^2 = 1) : Commute a b := by
    change a*b = b*a
    simpa only [mul_inv_rev, selfInv ha, selfInv hb] using (selfInv hab).symm
  have central {g : G} (hg : g^2 = 1) (k : G) : Commute g k := by
    obtain ⟨x, hx, hgx, hkx, hgkx⟩ := four 1 g k (g*k)
    rw [one_mul] at hx
    rw [mul_assoc] at hgkx
    simpa using (comm hg hkx hgkx).mul_right (comm hg hx hgx).inv_right
  have allSq (g : G) : g^2 = 1 := by
    obtain ⟨x, hx, hgx, -, -⟩ := four 1 g 1 g
    rw [one_mul] at hx
    have he : g = (g*x)*x := by rw [mul_assoc, ← pow_two, hx, mul_one]
    calc g^2 = ((g*x)*x)^2 := congrArg (· ^ 2) he
         _ = 1 := by rw [(central hgx x).mul_pow, hx, hgx, one_mul]
  exact (IsPGroup.iff_card (p := 2)).mp (fun g ↦ ⟨1, by simpa using allSq g⟩)

end
end E713.Latin
