import Submission.E773.PolarDefs

/-!
# Row polarisation at two multipliers

The second difference of the row error isolates a pair equation up to four
single-row errors. A signed combination of three pair equations cancels the
two unwanted first differences. Freezing the six curvatures of each array
then gives two affine fits to the *same* first difference on every column.
-/

namespace E773.Polar7

private theorem four_errors {x y z u : T} {δ : ℝ}
    (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) (hz : ‖z‖ ≤ δ) (hu : ‖u‖ ≤ δ) :
    ‖x - y - z + u‖ ≤ 4 * δ := by
  linarith only [norm_add_le (x - y - z) u, norm_sub_le (x - y) z, norm_sub_le x y,
    hx, hy, hz, hu]

private theorem three_errors (a b c : ℤ) {x y z : T} {E : ℝ}
    (hx : ‖x‖ ≤ E) (hy : ‖y‖ ≤ E) (hz : ‖z‖ ≤ E) :
    ‖a • x + b • y - c • z‖ ≤ ((↑|a| : ℝ) + ↑|b| + ↑|c|) * E := by
  have term (k : ℤ) (w : T) (hw : ‖w‖ ≤ E) : ‖k • w‖ ≤ (↑|k| : ℝ) * E := by
    rw [Int.cast_abs, ← Int.norm_eq_abs]
    exact (norm_zsmul_le k w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg k))
  calc
    _ ≤ ‖a • x + b • y‖ + ‖c • z‖ := norm_sub_le ..
    _ ≤ (‖a • x‖ + ‖b • y‖) + (↑|c| : ℝ) * E := add_le_add (norm_add_le ..) (term c z hz)
    _ ≤ ((↑|a| : ℝ) * E + ↑|b| * E) + ↑|c| * E := by
      gcongr
      · exact term a x hx
      · exact term b y hy
    _ = _ := by ring

/-- Transfer the exact scalar relation `d * cV = e * (cD + cU)` to the three
approximate witnesses, without any sign assumptions. -/
theorem row_relation_le {d e cD cU cV : ℤ} {r xD xU xV : T} {err : ℝ}
    (hrel : d * cV = e * (cD + cU))
    (hD : ‖xD - cD • r‖ ≤ err) (hU : ‖xU - cU • r‖ ≤ err) (hV : ‖xV - cV • r‖ ≤ err) :
    ‖d • xV - e • (xD + xU)‖ ≤ ((↑|d| : ℝ) + 2 * ↑|e|) * err := by
  have eq : d • xV - e • (xD + xU) =
      d • (xV - cV • r) + (-e) • (xD - cD • r) - e • (xU - cU • r) := by
    calc
      _ = (d * cV - e * (cD + cU)) • r +
          (d • (xV - cV • r) + (-e) • (xD - cD • r) - e • (xU - cU • r)) := by module
      _ = _ := by rw [hrel, sub_self, zero_smul, zero_add]
  rw [eq]
  exact (three_errors d (-e) e hV hD hU).trans_eq (by rw [abs_neg]; ring)

/-- Left side minus right side in the pair equation for steps `a,b`, where
`Wa,Wb` are first differences and `z,h` are curvatures. -/
private def pairResidual (d j a b : ℤ) (Wa Wb z h : T) : T :=
  b • Wa + a • Wb - (j • h - (d + a + b) • z)

private theorem pairResidual_le (Z H : ℤ → ℤ → T) (d j a b : ℤ) {δ : ℝ}
    (h₀ : ‖d • Z d j - j • H d j‖ ≤ δ)
    (ha : ‖(d + a) • Z (d + a) j - j • H (d + a) j‖ ≤ δ)
    (hb : ‖(d + b) • Z (d + b) j - j • H (d + b) j‖ ≤ δ)
    (hab : ‖(d + a + b) • Z (d + a + b) j - j • H (d + a + b) j‖ ≤ δ) :
    ‖pairResidual d j a b (Z (d + a) j - Z d j) (Z (d + b) j - Z d j)
      (curv Z d a b j) (curv H d a b j)‖ ≤ 4 * δ := by
  let R (r : ℤ) := r • Z r j - j • H r j
  calc
    _ = ‖R (d + a + b) - R (d + a) - R (d + b) + R d‖ := by
      congr 1
      dsimp only [pairResidual, curv, R]
      module
    _ ≤ _ := four_errors hab ha hb h₀

private def slope (v a b : ℤ) (h₁ h₂ h₃ : T) : T := b • h₁ + a • h₂ - v • h₃

private def intercept (d v a b : ℤ) (z₁ z₂ z₃ : T) : T :=
  (v * (d + a + b)) • z₃ - (b * (d + v + a)) • z₁ - (a * (d + v + b)) • z₂

/-- Weight the `(v,a)`, `(v,b)` and `(a,b)` residuals by `b`, `a` and `-v`.
Their `Wa` and `Wb` terms cancel exactly. -/
private theorem eliminate {d j v a b : ℤ} {Wv Wa Wb z₁ z₂ z₃ h₁ h₂ h₃ : T} {δ : ℝ}
    (hva : ‖pairResidual d j v a Wv Wa z₁ h₁‖ ≤ 4 * δ)
    (hvb : ‖pairResidual d j v b Wv Wb z₂ h₂‖ ≤ 4 * δ)
    (hab : ‖pairResidual d j a b Wa Wb z₃ h₃‖ ≤ 4 * δ) :
    ‖(2 * a * b) • Wv - (j • slope v a b h₁ h₂ h₃ + intercept d v a b z₁ z₂ z₃)‖ ≤
      4 * ((↑|v| : ℝ) + ↑|a| + ↑|b|) * δ := by
  calc
    _ = ‖b • pairResidual d j v a Wv Wa z₁ h₁ + a • pairResidual d j v b Wv Wb z₂ h₂ -
        v • pairResidual d j a b Wa Wb z₃ h₃‖ := by
      congr 1
      unfold pairResidual slope intercept
      module
    _ ≤ _ := (three_errors b a v hva hvb hab).trans_eq (by ring)

private theorem shifts_skip {a x : ℤ} {w : List ℤ} (hx : x ∈ shifts w) :
    x ∈ shifts (a :: w) := Finset.mem_union_left _ hx

private theorem shifts_take {a x : ℤ} {w : List ℤ} (hx : x ∈ shifts w) :
    a + x ∈ shifts (a :: w) := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)

private theorem shifts_zero (w : List ℤ) : (0 : ℤ) ∈ shifts w := by
  induction w with
  | nil => exact Finset.mem_singleton_self _
  | cons _ _ ih => exact shifts_skip ih

private theorem shifts_head (a : ℤ) (w : List ℤ) : a ∈ shifts (a :: w) := by
  simpa only [add_zero] using shifts_take (a := a) (shifts_zero w)

private theorem pair_shifts (v s t m n : ℤ) (i : Fin 6) :
    let p := pairs v s t m n i
    p.1 ∈ shifts [v,s,t,m,n] ∧ p.2 ∈ shifts [v,s,t,m,n] ∧ p.1 + p.2 ∈ shifts [v,s,t,m,n] := by
  fin_cases i <;> dsimp [pairs] <;> refine ⟨?_, ?_, ?_⟩ <;>
    solve_by_elim only [shifts_head, shifts_take, shifts_skip]

/-- Frozen pair curvatures give column-affine fits at `2*s*t` and `2*m*n`
for the same first difference `W`. The affine coefficients do not depend on `j`. -/
theorem two_affine_fits (d v s t m n : ℤ) (F : Finset ℤ) (Z H : ℤ → ℤ → T) (δ : ℝ)
    (hrow : ∀ j ∈ F, ∀ a ∈ shifts [v,s,t,m,n],
      ‖(d + a) • Z (d + a) j - j • H (d + a) j‖ ≤ δ)
    (z h : Fin 6 → T)
    (hfrozen : ∀ j ∈ F, ∀ i, let p := pairs v s t m n i
      curv Z d p.1 p.2 j = z i ∧ curv H d p.1 p.2 j = h i) :
    ∃ α b α' b' : T, ∀ j ∈ F, let W := Z (d + v) j - Z d j
      ‖(2 * s * t) • W - (j • α + b)‖ ≤ 4 * ((↑|v| : ℝ) + ↑|s| + ↑|t|) * δ ∧
      ‖(2 * m * n) • W - (j • α' + b')‖ ≤ 4 * ((↑|v| : ℝ) + ↑|m| + ↑|n|) * δ := by
  refine ⟨slope v s t (h 0) (h 1) (h 2), intercept d v s t (z 0) (z 1) (z 2),
    slope v m n (h 3) (h 4) (h 5), intercept d v m n (z 3) (z 4) (z 5), ?_⟩
  intro j hj
  have bound (i : Fin 6) : let p := pairs v s t m n i
      ‖pairResidual d j p.1 p.2 (Z (d + p.1) j - Z d j) (Z (d + p.2) j - Z d j)
        (z i) (h i)‖ ≤ 4 * δ := by
    obtain ⟨ha, hb, hab⟩ := pair_shifts v s t m n i
    obtain ⟨hz, hh⟩ := hfrozen j hj i
    dsimp only
    rw [← hz, ← hh]
    exact pairResidual_le Z H d j _ _ (by simpa only [add_zero] using hrow j hj 0 (shifts_zero _))
      (hrow j hj _ ha) (hrow j hj _ hb) (by simpa only [add_assoc] using hrow j hj _ hab)
  exact ⟨eliminate (bound 0) (bound 1) (bound 2), eliminate (bound 3) (bound 4) (bound 5)⟩

end E773.Polar7
