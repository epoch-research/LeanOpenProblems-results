import Mathlib

/-! Power comparisons for the binned DRC step. All exponents are natural;
only exponents and small coefficients need numerical comparison. -/

namespace EG.DRC

/-- Keep the surface power notation on both sides when specializing to very
large exponents. The proof itself only compares the exponents. -/
lemma pow_mono_exp {m i j : ℕ} (hm : 0 < m) (h : i ≤ j) : m^i ≤ m^j :=
  Nat.pow_le_pow_right hm h

private lemma pow_mono_base {a b k : ℕ} (h : a ≤ b) : a^k ≤ b^k := Nat.pow_le_pow_left h k

lemma pow_pos_nat {m : ℕ} (hm : 0 < m) (i : ℕ) : 0 < m^i := Nat.pow_pos hm

lemma twice_density_le {m : ℕ} (hm : 2 ≤ m) : 2*m^11 ≤ m^12 := by
  calc 2*m^11 ≤ m*m^11 := Nat.mul_le_mul_right _ hm
       _ = _ := by rw [mul_comm]; exact (pow_succ m 11).symm

lemma mass_budget {m : ℕ} (hm : 3 ≤ m) :
    3*m^993000*(m^12)^513*m^12 ≤ m^999500 := by
  calc
    _ ≤ m^1*m^993000*(m^12)^513*m^12 := by
      simp only [pow_one]; gcongr
    _ = m^(1+993000+12*513+12) := by simp only [pow_add, pow_mul]
    _ ≤ _ := pow_mono_exp (by omega) (by decide)

lemma bad_budget {m n u : ℕ} (hm : 0 < m) (hn : n ≤ m^1000001) (hu : m^969999 ≤ u) :
    n*n*(m^950000)^513 ≤ u^513 := by
  calc
    _ ≤ m^1000001*m^1000001*(m^950000)^513 := by gcongr
    _ = m^(1000001+1000001+950000*513) := by simp only [pow_add, pow_mul]
    _ ≤ m^(969999*513) := pow_mono_exp hm (by decide)
    _ = (m^969999)^513 := pow_mul ..
    _ ≤ _ := pow_mono_base hu

lemma repeats_budget {m n u : ℕ} (hm : 513*513 ≤ m) (hn : n ≤ m^1000001)
    (hu : m^969999 ≤ u) : n*(513*513) ≤ m^993000*u := by
  calc
    _ ≤ m^1000001*m^1 := Nat.mul_le_mul hn (by simpa using hm)
    _ = m^(1000001+1) := (pow_add ..).symm
    _ ≤ m^(993000+969999) := pow_mono_exp (by omega) (by decide)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ hu

end EG.DRC
