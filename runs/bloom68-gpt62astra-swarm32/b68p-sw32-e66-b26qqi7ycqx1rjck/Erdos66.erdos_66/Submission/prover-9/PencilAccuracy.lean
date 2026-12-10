import FormalConjecturesUtil

/-! # Converting the patched absolute error into relative accuracy -/

namespace Erdos66.Pencil

/-- The patch adds `k²` singleton cells to `k` disjoint cells of size `p-1`.
Its effect on the normalized mean is at most `2*k+1`; the algebraic pencil
error is the larger term of order `k*sqrt k`. -/
theorem relative_accuracy {k p D R M : ℕ} (hk : 2 ≤ k) (hp : k^2 ≤ p)
    (hc : D = k*(p-1)+k^2) (hR : |(R:ℝ)-(k:ℝ)^2| ≤ 2*(k:ℝ)*Real.sqrt k+2*k+2)
    (hM : M ≤ 2*k+1) : p ≤ D ∧
      |(R:ℝ)-(D:ℝ)^2/(p:ℝ)^2| ≤ (50/Real.sqrt k)*((D:ℝ)^2/(p:ℝ)^2) ∧
      (M:ℝ) ≤ (50/Real.sqrt k)*((D:ℝ)^2/(p:ℝ)^2) := by
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hpp : 1 ≤ p := by nlinarith
  have hpR : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp2 : (k:ℝ)^2 ≤ p := by exact_mod_cast hp
  have hc' : (D:ℝ) = (k:ℝ)*((p:ℝ)-1)+(k:ℝ)^2 := by rw [hc]; push_cast [Nat.cast_sub hpp]; rfl
  have hLo : (k:ℝ) ≤ D / (p:ℝ) := by
    apply (le_div_iff₀ hpR).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hkp.le]
  have hHi : (D:ℝ)/p ≤ k+1 := by apply (div_le_iff₀ hpR).mpr; linarith
  have hμlo : (k:ℝ)^2 ≤ (D:ℝ)^2/(p:ℝ)^2 := by rw [← div_pow]; gcongr
  have hμhi : (D:ℝ)^2/(p:ℝ)^2 ≤ ((k:ℝ)+1)^2 := by rw [← div_pow]; gcongr
  have hdev : |(k:ℝ)^2-(D:ℝ)^2/(p:ℝ)^2| ≤ 2*k+1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hμlo)]
    linarith
  have hs1 : 1 ≤ Real.sqrt (k:ℝ) := Real.one_le_sqrt.mpr hk1
  have hspos : 0 < Real.sqrt (k:ℝ) := by positivity
  have hks : (k:ℝ) ≤ k*Real.sqrt k := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 hkp.le
  have hstep : 50*(k:ℝ)*Real.sqrt k ≤ (50/Real.sqrt k)*((D:ℝ)^2/(p:ℝ)^2) := by
    calc
      _ = (50/Real.sqrt k)*(k:ℝ)^2 := by
        field_simp
        exact Real.sq_sqrt hkp.le
      _ ≤ _ := by gcongr
  refine ⟨?_,le_trans ((abs_sub_le _ _ _).trans (add_le_add hR hdev)) (le_trans ?_ hstep),le_trans ?_ hstep⟩
  · have h : (p:ℝ) ≤ D := by
      have := (le_div_iff₀ hpR).mp (hk1.trans hLo)
      simpa using this
    exact_mod_cast h
  · linarith
  · have : (M:ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast hM
    linarith

end Erdos66.Pencil
