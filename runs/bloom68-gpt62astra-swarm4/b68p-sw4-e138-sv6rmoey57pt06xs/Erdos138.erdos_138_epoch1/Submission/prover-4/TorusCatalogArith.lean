import FormalConjecturesUtil

/-!
# Arithmetic bounds for the torus catalogs

A single threshold in `k`, independent of the scale `Q` and the radix `R`,
absorbs the coarse catalog factors into powers of `k`. The fine catalog costs
an additional factor of `R ^ 6` and a fixed power of `k`. The dyadic height
comparison does not need the threshold or a nonzero dimension.
-/

namespace Torus138

/-- Sufficient lower bound for the word length, uniform in the scales. -/
def catThreshold (G D : ℕ) : ℕ := 16 * (G + D + 3)

/-- Number of dyadic halvings used by the relative mesh. -/
def catLength (G D k : ℕ) : ℕ := G * k + D + 2

/-- Number of thresholds in the reflected geometric mesh. -/
def catMeshSize (G D k : ℕ) : ℕ := 2 * (4 * k * catLength G D k + 1)

/-- Coarse repeated-cell catalog bound, before absorbing its constants. -/
def catRepeatCost (G D k : ℕ) : ℕ :=
  k * (k + 2) ^ (8 * D) * (k * catMeshSize G D k + 1) ^ (6 * D)

/-- Exponent for the repeated-cell catalog and the `Q`-normalized arbitrary-cell catalog. -/
def catExponent (D : ℕ) : ℕ := 40 * D + 2

/-- Exponent for the `R ^ 6`-normalized fine catalog. -/
def catFineExponent (D : ℕ) : ℕ := 40 * D + 24

private theorem two_le_of_catThreshold {G D k : ℕ} (hk : catThreshold G D ≤ k) : 2 ≤ k := by
  unfold catThreshold at hk
  omega

private theorem two_mul_le_sq {k : ℕ} (hk : 2 ≤ k) : 2 * k ≤ k ^ 2 := by
  simpa only [sq] using Nat.mul_le_mul_right k hk

/-- The base raised to `6 * D` in all three catalog estimates. -/
theorem catMeshBase_le {G D k : ℕ} (hk : catThreshold G D ≤ k) :
    k * catMeshSize G D k + 1 ≤ k ^ 4 := by
  have hkpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_catThreshold hk)
  have hL : catLength G D k ≤ (G + D + 2) * k := by
    simpa only [catLength, add_mul, add_assoc] using
      Nat.add_le_add_left (Nat.le_mul_of_pos_right (D + 2) hkpos) (G * k)
  have hcoeff : 8 * (G + D + 2) + 3 ≤ k := by
    unfold catThreshold at hk
    omega
  have hk3 : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
  have h1 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hkpos
  calc
    k * catMeshSize G D k + 1 = 8 * k ^ 2 * catLength G D k + 2 * k + 1 := by
      unfold catMeshSize
      ring
    _ ≤ 8 * k ^ 2 * ((G + D + 2) * k) + 2 * k ^ 3 + k ^ 3 := by gcongr
    _ = (8 * (G + D + 2) + 3) * k ^ 3 := by ring
    _ ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hcoeff
    _ = k ^ 4 := by ring

/-- Repeated-cell catalog: no radix or scale factor is needed. -/
theorem catRepeatCost_le {G D k : ℕ} (hk : catThreshold G D ≤ k) :
    catRepeatCost G D k ≤ k ^ catExponent D := by
  have hk2 := two_le_of_catThreshold hk
  have hshift : k + 2 ≤ k ^ 2 := (show k + 2 ≤ 2 * k by omega).trans (two_mul_le_sq hk2)
  calc
    catRepeatCost G D k ≤ k ^ 2 * (k ^ 2) ^ (8 * D) * (k ^ 4) ^ (6 * D) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by decide) k)
        (Nat.pow_le_pow_left hshift _)) (Nat.pow_le_pow_left (catMeshBase_le hk) _)
    _ = k ^ catExponent D := by
      rw [← pow_mul k 2, ← pow_mul k 4, ← pow_add, ← pow_add]
      congr 1
      unfold catExponent
      ring

/-- Arbitrary-cell catalog: the factor `Q ^ D` is kept exactly, even for `Q = 0`. -/
theorem catAnyCost_le {G D k : ℕ} (hk : catThreshold G D ≤ k) (Q : ℕ) :
    k * (Q * (k + 2) ^ 6) ^ D * (k * catMeshSize G D k + 1) ^ (6 * D) ≤
      Q ^ D * k ^ catExponent D := by
  have hpow : (k + 2) ^ (6 * D) ≤ (k + 2) ^ (8 * D) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc
    k * (Q * (k + 2) ^ 6) ^ D * (k * catMeshSize G D k + 1) ^ (6 * D) =
        Q ^ D * (k * (k + 2) ^ (6 * D) * (k * catMeshSize G D k + 1) ^ (6 * D)) := by
      rw [mul_pow, ← pow_mul (k + 2) 6 D]
      simp only [mul_assoc]
      exact mul_left_comm k (Q ^ D) _
    _ ≤ Q ^ D * catRepeatCost G D k := by unfold catRepeatCost; gcongr
    _ ≤ Q ^ D * k ^ catExponent D := Nat.mul_le_mul_left _ (catRepeatCost_le hk)

/-- The base for the three quadratic coefficients in the fine catalog. -/
theorem catFineBase_le {G D k : ℕ} (hk : catThreshold G D ≤ k) (R : ℕ) (hR : 2 ≤ R) :
    k * (32 * D * R ^ 2 * k ^ 4 + 2) + 1 ≤ R ^ 2 * k ^ 7 := by
  have hk2 := two_le_of_catThreshold hk
  have hcoeff : 32 * D + 3 ≤ k ^ 2 := by
    apply le_trans _ (two_mul_le_sq hk2)
    unfold catThreshold at hk
    omega
  have hpad : k ≤ R ^ 2 * k ^ 5 := (Nat.le_self_pow (by decide) k).trans
    (Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 R (by omega)))
  calc
    k * (32 * D * R ^ 2 * k ^ 4 + 2) + 1 = 32 * D * (R ^ 2 * k ^ 5) + 2 * k + 1 := by ring
    _ ≤ 32 * D * (R ^ 2 * k ^ 5) + 2 * (R ^ 2 * k ^ 5) + R ^ 2 * k ^ 5 := by omega
    _ = (32 * D + 3) * (R ^ 2 * k ^ 5) := by ring
    _ ≤ k ^ 2 * (R ^ 2 * k ^ 5) := Nat.mul_le_mul_right _ hcoeff
    _ = R ^ 2 * k ^ 7 := by ring

/-- Fine catalog: only `R ^ 6` remains outside the fixed power of `k`. -/
theorem catFlatCost_le {G D k : ℕ} (hk : catThreshold G D ≤ k) (R : ℕ) (hR : 2 ≤ R) :
    catRepeatCost G D k * (k * (32 * D * R ^ 2 * k ^ 4 + 2) + 1) ^ 3 ≤
      R ^ 6 * k ^ catFineExponent D := by
  have hkpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_catThreshold hk)
  calc
    catRepeatCost G D k * (k * (32 * D * R ^ 2 * k ^ 4 + 2) + 1) ^ 3 ≤
        k ^ catExponent D * (R ^ 2 * k ^ 7) ^ 3 :=
      Nat.mul_le_mul (catRepeatCost_le hk) (Nat.pow_le_pow_left (catFineBase_le hk R hR) _)
    _ = R ^ 6 * k ^ (catExponent D + 21) := by
      rw [mul_pow, ← pow_mul R 2 3, ← pow_mul k 7 3, pow_add]
      ac_rfl
    _ ≤ R ^ 6 * k ^ catFineExponent D := Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right hkpos (by unfold catExponent catFineExponent; omega)

/-- The last dyadic height is below the shifted radix height. Valid even for `D = 0`. -/
theorem cat_relHeight (G D k : ℕ) :
    1 / (2 : ℝ) ^ catLength G D k ≤ 1 / (2 * ((2 ^ (G * k / D + 1) : ℕ) : ℝ) ^ D) := by
  have he : (G * k / D + 1) * D + 1 ≤ catLength G D k := by
    rw [add_mul, one_mul, catLength]
    have := Nat.div_mul_le_self (G * k) D
    omega
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  rw [← pow_mul, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) he

/-- Uniform arithmetic input to the parameter estimates; the height uses the geometric radix. -/
structure CatalogArithBounds (G D k : ℕ) : Prop where
  repeat_le : catRepeatCost G D k ≤ k ^ catExponent D
  any_le (Q : ℕ) : k * (Q * (k + 2) ^ 6) ^ D * (k * catMeshSize G D k + 1) ^ (6 * D) ≤
    Q ^ D * k ^ catExponent D
  flat_le (R : ℕ) (hR : 2 ≤ R) : catRepeatCost G D k * (k * (32 * D * R ^ 2 * k ^ 4 + 2) + 1) ^ 3 ≤
    R ^ 6 * k ^ catFineExponent D
  relHeight : 1 / (2 : ℝ) ^ catLength G D k ≤ 1 / (2 * ((2 ^ (G * k / D + 1) : ℕ) : ℝ) ^ D)

/-- All three catalog estimates and the height comparison at a single explicit threshold. -/
theorem catalogArith_bounds {G D k : ℕ} (hk : catThreshold G D ≤ k) : CatalogArithBounds G D k where
  repeat_le := catRepeatCost_le hk
  any_le := catAnyCost_le hk
  flat_le := catFlatCost_le hk
  relHeight := cat_relHeight G D k

open Filter in
/-- Eventual form: the choices of `Q` and `R` may depend on `k`. -/
theorem eventually_catalogArith_bounds (G D : ℕ) : ∀ᶠ k : ℕ in atTop, CatalogArithBounds G D k :=
  (eventually_ge_atTop (catThreshold G D)).mono fun _ hk => catalogArith_bounds hk

end Torus138
