import FormalConjecturesUtil

/-! # The integer scale used for port and reservoir bounds -/

namespace EG184

private theorem pow_gap (r j : ℕ) :
    (r + 1)^(j + 1) ≤ r^(j + 1) + (j + 1)*(r + 1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (r+1)^(j+1+1) = (r+1)^(j+1)*r + (r+1)^(j+1) := by rw [pow_succ (r+1) (j+1), Nat.mul_add, Nat.mul_one]
      _ ≤ (r^(j+1) + (j+1)*(r+1)^j)*r + (r+1)^(j+1) := Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ ≤ r^(j+1)*r + ((j+1)*(r+1)^j)*(r+1) + (r+1)^(j+1) := by
        rw [Nat.add_mul]
        gcongr
        omega
      _ = r^(j+1+1) + (j+1+1)*(r+1)^(j+1) := by rw [Nat.mul_assoc (j+1), ← pow_succ, ← pow_succ]; ring

/-- Every large enough order is within a factor two of a 1000th power with large base. -/
theorem exists_scale (r₀ : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ r ≥ r₀, r^1000 ≤ n ∧ n ≤ 2*r^1000 := by
  refine ⟨(max r₀ 2000)^1000, fun n hn => ?_⟩
  let r := Nat.nthRoot 1000 n
  have hmax : max r₀ 2000 ≤ r := (Nat.le_nthRoot_iff (by decide : 1000 ≠ 0)).2 hn
  have hr : 2000 ≤ r := (le_max_right _ _).trans hmax
  refine ⟨r, (le_max_left _ _).trans hmax, Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide)), ?_⟩
  have h : (r+1)^1000 ≤ r^1000 + 1000*(r+1)^999 := pow_gap r 999
  have h' : 2 * 1000 * (r+1)^999 ≤ (r+1)^1000 := by
    calc
      _ ≤ (r+1) * (r+1)^999 := Nat.mul_le_mul_right _ (hr.trans (Nat.le_succ _))
      _ = (r+1)^1000 := (pow_succ' _ 999).symm
  have h'' := Nat.lt_pow_nthRoot_add_one (by decide : 1000 ≠ 0) n
  change n < (r+1)^1000 at h''
  omega

/-- The degree condition for the global reduction implies the local threshold. -/
theorem pow999_le_of_scale {r n d : ℕ} (hr : 1 ≤ r) (hn : r^1000 ≤ n)
    (hd : n^9999 ≤ d^10000) : r^999 ≤ d := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10000 ≠ 0)).mp
  calc
    (r^999)^10000 = r^(999*10000) := (pow_mul _ _ _).symm
    _ ≤ r^(1000*9999) := Nat.pow_le_pow_right hr (by decide)
    _ = (r^1000)^9999 := pow_mul _ _ _
    _ ≤ n^9999 := Nat.pow_le_pow_left hn _
    _ ≤ d^10000 := hd

end EG184
