import Submission.KernelDefs

namespace Erdos126Aux

private lemma reduced_heights {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧ rs a b = u + v ∧ rd a b = Nat.dist u v := by
  obtain ⟨g, u, v, hg, huv, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  refine ⟨u, v, Nat.pos_of_mul_pos_right ha, Nat.pos_of_mul_pos_right hb,
    fun h => hne (congrArg (· * g) h), ?_, ?_⟩
  · simp [rs, ← add_mul, Nat.gcd_mul_right, huv.gcd_eq_one, hg]
  · simp [rd, Nat.dist_mul_right, Nat.gcd_mul_right, huv.gcd_eq_one, hg]

lemma rs_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) : 3 ≤ rs a b := by
  obtain ⟨u, v, hu, hv, huv, hs, _⟩ := reduced_heights ha hb hne
  rw [hs]
  omega

lemma rd_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < rd a b ∧ rd a b ≤ rs a b := by
  obtain ⟨u, v, _, _, huv, hs, hd⟩ := reduced_heights ha hb hne
  rw [hs, hd]
  exact ⟨Nat.dist_pos_of_ne huv, by unfold Nat.dist; omega⟩

private lemma rs_mul_gcd (a b : ℕ) : rs a b * a.gcd b = a + b :=
  Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

lemma rs_triangle {a b x : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    rs a b ≤ rs x a * rs x b := by
  -- The product of the two gcds divides both x * a and x * b.
  have hd : x.gcd a * x.gcd b ∣ x * a.gcd b := by
    rw [← Nat.gcd_mul_left x a b]
    apply Nat.dvd_gcd
    · rw [Nat.mul_comm x a]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right x a) (Nat.gcd_dvd_left x b)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left x a) (Nat.gcd_dvd_right x b)
  have hle := Nat.le_of_dvd (Nat.mul_pos hx (Nat.gcd_pos_of_pos_left b ha)) hd
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos (Nat.gcd_pos_of_pos_right x ha)
    (Nat.gcd_pos_of_pos_right x hb))).mp
  calc
    rs a b * (x.gcd a * x.gcd b) ≤ rs a b * (x * a.gcd b) := Nat.mul_le_mul_left _ hle
    _ = (a + b) * x := by rw [Nat.mul_comm x (a.gcd b), ← Nat.mul_assoc, rs_mul_gcd]
    _ ≤ (x + a) * (x + b) := by nlinarith only [Nat.zero_le (x * x), Nat.zero_le (a * b)]
    _ = _ := by rw [mul_mul_mul_comm (rs x a) (rs x b), rs_mul_gcd, rs_mul_gcd]

lemma rs_dvd_sum {a b : ℕ} : rs a b ∣ a+b := ⟨a.gcd b, (rs_mul_gcd a b).symm⟩

end Erdos126Aux
