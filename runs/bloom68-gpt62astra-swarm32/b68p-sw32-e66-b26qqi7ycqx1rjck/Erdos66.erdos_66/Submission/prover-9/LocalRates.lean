import Submission.WindowProduct

/-! # Feeding raw-slot supply tolerances to buffered and windowed estimates -/

namespace Erdos66.WindowProduct

open Real Filter
open scoped Topology

/-- Raw supply tolerance simultaneously specified for the full plane row and
the equal-raw marked rows. -/
noncomputable def rawTol (l : ℕ) : ℝ := min (eta l / 16) (gamma l / 4)
noncomputable def guardNat (l : ℕ) : ℕ := max 2 ⌈16 / eta l⌉₊

theorem rawTol_pos (l : ℕ) : 0 < rawTol l :=
  lt_min (div_pos (eta_pos _) (by norm_num)) (div_pos (gamma_pos _) (by norm_num))
theorem two_le_guardNat (l : ℕ) : 2 ≤ guardNat l := le_max_left _ _
theorem inv_guardNat_le (l : ℕ) : (guardNat l : ℝ)⁻¹ ≤ eta l / 16 := by
  have hg : (16:ℝ) / eta l ≤ guardNat l :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈16/eta l⌉₊))
  rw [←one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast (show 0 < guardNat l by have := two_le_guardNat l; omega)) (by norm_num : (0:ℝ) < 16)).mpr
  have := (div_le_iff₀ (eta_pos l)).mp hg
  linarith

theorem buffer_factor_bounds {δ θ : ℝ} (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (1+δ)*(1+θ)^2 ≤ 1 + (4*δ+3*θ) ∧
    1-(4*δ+3*θ) ≤ (1-δ)*(1-θ)^2 ∧ δ*(1+θ)^2 ≤ 4*δ := by
  have hsq : θ^2 ≤ θ := by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hθ')]
  have hp : (1+θ)^2 ≤ 4 := by nlinarith
  have hm : (1-θ)^2 ≤ 1 := by nlinarith
  have hδp := mul_le_mul_of_nonneg_left hp hδ
  have hδm := mul_le_mul_of_nonneg_left hm hδ
  constructor
  · nlinarith
  · exact ⟨by nlinarith, by linarith⟩

/-- Choose the guard and `Good ε` parameters *before* imposing any entropy target:
rawTol and guardNat suffice to fund all local losses from two free buffers. -/
theorem raw_to_physical {l : ℕ} {s : ℕ} {err main mark : ℝ} (hs : guardNat l ≤ s)
    (he0 : 0≤err) (he : err ≤ rawTol l)
    (hlo : (1-err)*(1-(s:ℝ)⁻¹)^2 ≤ main) (hhi : main ≤ (1+err)*(1+(s:ℝ)⁻¹)^2)
    (hmark : mark ≤ err*(1+(s:ℝ)⁻¹)^2) :
    |main-1|≤eta l ∧ mark≤gamma l := by
  have hg2 : 2 ≤ s := (two_le_guardNat l).trans hs
  have hθ0 : 0 ≤ (s:ℝ)⁻¹ := by positivity
  have hθ1 : (s:ℝ)⁻¹ ≤ 1 := by exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ s by omega))
  have hθ : (s:ℝ)⁻¹ ≤ eta l/16 := by
    exact (inv_anti₀ (by exact_mod_cast (show 0 < guardNat l by have := two_le_guardNat l; omega)) (by exact_mod_cast hs)).trans (inv_guardNat_le l)
  have he₁ := he.trans (min_le_left (eta l/16) (gamma l/4))
  have he₂ := he.trans (min_le_right (eta l/16) (gamma l/4))
  have ⟨hp,hm,hb⟩ := buffer_factor_bounds he0 hθ0 hθ1
  have hη := eta_pos l
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- Windowed row and marked mass at one tier. Applies directly to
`DigitMean.row_bounds_ofFn` / `DigitMean.any_mark_ofFn` with `J=univ` and
`I` the active-active slots. -/
theorem moving_bounds {ι : Type*} {I J : Finset ι} {lev : ι→ℕ} {r D : ℕ}
    (hIJ : I⊆J) (hd : I.card≤D) (hw : D ≤ maxWidth r) (hlt : ∀ i∈I, r ≤ lev i+1)
    {lo hi β : ι→ℝ} {q z t : ℝ}
    (hl : ∀ i∈I, |lo i-1| ≤ eta (lev i)) (hh : ∀ i∈I, |hi i-1| ≤ eta (lev i))
    (hb : ∀ i∈I, β i ≤ gamma (lev i)) (hout : ∀ i∈J, i∉I → lo i=1 ∧ hi i=1 ∧ β i=0)
    (hₗ : (∏ i∈J, lo i) ≤ q) (hₕ : q ≤ ∏ i∈J, hi i) (hₚ : 0 ≤ ∏ i∈J, hi i)
    (hᵦ : z ≤ (∑ i∈J, β i)*∏ i∈J, hi i) (ht : t ≤ (r:ℝ)+1) :
    |q-1| ≤ exp (((r:ℝ)+1)⁻¹)-1 ∧ exp (t*(2:ℝ)^D)*z ≤ exp (((r:ℝ)+1)⁻¹)*(((r:ℝ)+1)^2)⁻¹ := by
  have hmin : ∀ i∈I, r-1 ≤ lev i := fun i hi ↦ by have := hlt i hi; omega
  let l := r-1
  have hr : r ≤ l+1 := by dsimp [l]; omega
  have hEt (i) (hi:i∈I) := anti_eta (hmin i hi)
  have hGt (i) (hi:i∈I) := anti_gamma (hmin i hi)
  have heu := eta_window_le hr hw
  have hgu := gamma_window_le hr hw ht
  have HA := row_approx hIJ hd (eta_pos l).le (fun i hi ↦ (hl i hi).trans (hEt i hi))
    (fun i hI ↦ (hh i hI).trans (hEt i hI)) (fun i hi hI ↦ (hout i hi hI).1)
    (fun i hi hI ↦ (hout i hi hI).2.1) hₗ hₕ
  have HB := row_marked hIJ hd (eta_pos l).le (gamma_pos l).le
    (fun i hi ↦ (hh i hi).trans (hEt i hi)) (fun i hi hI ↦ (hout i hi hI).2.1)
    (fun i hi ↦ (hb i hi).trans (hGt i hi)) (fun i hi hI ↦ (hout i hi hI).2.2) hₚ hᵦ
  constructor
  · exact HA.trans (by gcongr)
  · calc exp (t*2^D)*z ≤ exp (t*2^D)*((D:ℝ)*gamma l*exp ((D:ℝ)*eta l)) := by gcongr
      _ = exp ((D:ℝ)*eta l)*(exp (t*2^D)*D*gamma l) := by ring
      _ ≤ _ := by gcongr; positivity [gamma_pos l]

end Erdos66.WindowProduct
