import Submission.ConstructionDefs

/-! Coprimality of the parameters and uniqueness of the auxiliary residues. -/

namespace Erdos1Construction

private theorem residues_two_coprime_auxT (k : ℕ) : IsCoprime (2 : ℤ) (auxT k) := by
  induction k with
  | zero =>
      rw [auxT_zero]
      exact isCoprime_one_right
  | succ k ih =>
      rw [auxT_succ]
      exact ih.mul_right (IsCoprime.mul_sub_left_right_iff.mpr ih)

/-- Every auxiliary modulus is coprime to its translation parameter. -/
theorem auxN_coprime_auxT (k : ℕ) : IsCoprime (auxN k) (auxT k) := by
  have h (j : ℕ) : IsCoprime (auxN j) (auxT k) := by
    induction j with
    | zero =>
        rw [auxN_zero]
        exact residues_two_coprime_auxT k
    | succ j ih =>
        rw [auxN_succ]
        exact (residues_two_coprime_auxT k).mul_left ih.pow_left
  exact h k

/-- The coefficient needed for cancellation modulo `auxT k` is a unit there. -/
theorem twoP_coprime_T (k : ℕ) : IsCoprime (2 * auxP k) (auxT k) := by
  have h (j : ℕ) : IsCoprime (auxP j) (auxT k) := by
    induction j with
    | zero =>
        rw [auxP_zero]
        exact isCoprime_one_left
    | succ j ih =>
        rw [auxP_succ]
        exact (all_parameter_coprime j k).mul_left ih
  exact (residues_two_coprime_auxT k).mul_left (h k)

private theorem residues_auxN_ne_zero (k : ℕ) : auxN k ≠ 0 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [auxN_succ]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ ih)

/-- Distinct Boolean configurations have distinct residues modulo `auxN k`. -/
theorem X_mod_injective (k : ℕ) (u v : Cube k) :
    auxN k ∣ X k u - X k v → u = v := by
  induction k with
  | zero =>
      intro h
      have hb : u () = v () := by
        cases hu : u () <;> cases hv : v () <;>
          first | rfl | norm_num [hu, hv] at h
      funext i
      cases i
      exact hb
  | succ k ih =>
      intro h
      rw [← join_parts u, ← join_parts v, X_join, X_join, auxN_succ] at h
      -- Reduction modulo two first determines the root coordinate.
      have hroot : root u = root v := by
        have heven := dvd_trans (dvd_mul_right (2 : ℤ) (auxN k ^ 2)) h
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr heven
        cases hu : root u <;> cases hv : root v <;>
          simp [hu, hv, auxT_mod_two, show (2 : ZMod 2) = 0 by decide] at hz ⊢
      rw [hroot] at h
      -- Cancel two after removing the common root contribution.
      have hd : auxN k ^ 2 ∣
          auxN k * (X k (left u) - X k (left v)) +
            (auxN k - auxT k) * (X k (right u) - X k (right v)) := by
        apply (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp
        convert h using 1 <;> first | rfl | ring
      have hmod : auxN k ∣
          auxN k * (X k (left u) - X k (left v)) +
            (auxN k - auxT k) * (X k (right u) - X k (right v)) :=
        dvd_trans (show auxN k ∣ auxN k ^ 2 from ⟨auxN k, by ring⟩) hd
      have hcop : IsCoprime (auxN k) (auxN k - auxT k) := by
        simpa only [mul_one] using
          (IsCoprime.mul_sub_left_right_iff.mpr (auxN_coprime_auxT k) :
            IsCoprime (auxN k) (auxN k * 1 - auxT k))
      -- Modulo auxN, the right subtree is the only surviving contribution.
      have hrightDiv : auxN k ∣ X k (right u) - X k (right v) := by
        apply hcop.dvd_of_dvd_mul_left
        convert dvd_sub hmod
          (dvd_mul_right (auxN k) (X k (left u) - X k (left v))) using 1
        ring
      have hright : right u = right v := ih (right u) (right v) hrightDiv
      rw [hright, sub_self, mul_zero, add_zero] at hd
      -- Now cancel auxN to determine the left subtree.
      have hleftDiv : auxN k ∣ X k (left u) - X k (left v) := by
        apply (mul_dvd_mul_iff_left (residues_auxN_ne_zero k)).mp
        simpa only [pow_two] using hd
      have hleft : left u = left v := ih (left u) (left v) hleftDiv
      calc
        u = join (root u) (left u) (right u) := (join_parts u).symm
        _ = join (root v) (left v) (right v) := by rw [hroot, hleft, hright]
        _ = v := join_parts v

/-- The auxiliary subset-sum map is injective even before reducing modulo auxN. -/
theorem X_injective (k : ℕ) : Function.Injective (X k) := by
  intro u v h
  apply X_mod_injective k u v
  rw [h, sub_self]
  exact dvd_zero _

end Erdos1Construction
