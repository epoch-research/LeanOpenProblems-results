import FormalConjecturesUtil

/-!
.                                                    

                                                                                  
                                                                        
                                                                       
                                                                                           
                                                                                    
-/

open Filter Set
open scoped Topology

namespace LocalLinearZero

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {z : E → F} {x₀ : E} {C : ℝ}

/-- .                                                                          -/
theorem eqOn_zero_of_norm_fderiv_le {s : Set E} (hs : Convex ℝ s) (hx₀ : x₀ ∈ s)
    (hzero : z x₀ = 0) (hd : ∀ x ∈ s, DifferentiableAt ℝ z x)
    (hb : ∀ x ∈ s, ‖fderiv ℝ z x‖ ≤ C * ‖z x‖) : EqOn z 0 s := by
  intro x hx
  let g : ℝ → E := AffineMap.lineMap x₀ x
  have hg : MapsTo g (Icc 0 1) s := hs.mapsTo_lineMap hx₀ hx
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (z ∘ g) (fderiv ℝ z (g t) (x - x₀)) t :=
    (hd _ (hg ht)).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖fderiv ℝ z (g t) (x - x₀)‖ ≤ (C * ‖x - x₀‖) * ‖(z ∘ g) t‖ := calc
    _ ≤ (C * ‖z (g t)‖) * ‖x - x₀‖ :=
      (fderiv ℝ z (g t)).le_of_opNorm_le (hb _ (hg (Ico_subset_Icc_self ht))) _
    _ = _ := mul_right_comm _ _ _
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simpa [g] using hzero) hbound 1 (right_mem_Icc.mpr zero_le_one)
  simpa [g] using h

/-- .                                                                                          
                                                                                          -/
theorem eventually_eq_zero_of_norm_fderiv_le (hzero : z x₀ = 0)
    (hd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ z x)
    (hb : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ z x‖ ≤ C * ‖z x‖) :
    ∀ᶠ x in 𝓝 x₀, z x = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hd.and hb)
  have heq := eqOn_zero_of_norm_fderiv_le (convex_ball x₀ r) (Metric.mem_ball_self hr)
    hzero (fun _ hx => (hball hx).1) (fun _ hx => (hball hx).2)
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx using heq hx

end NormedSpace

section Coordinates

variable {n m : ℕ}

/-- .                                                                                 
                                                                                
                                                                                 -/
theorem opNorm_le_of_coord_system {L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)}
    {w : Fin m → ℝ} {a : Fin n → Fin m → Fin m → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (heq : ∀ i j, L (Pi.single i 1) j = ∑ l, a i j l * w l)
    (ha : ∀ i j l, ‖a i j l‖ ≤ B) : ‖L‖ ≤ ((n : ℝ) * m * B) * ‖w‖ := by
  have hcol (i : Fin n) : ‖L (Pi.single i 1)‖ ≤ (m : ℝ) * (B * ‖w‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [heq]
    calc
      ‖∑ l, a i j l * w l‖ ≤ ∑ l, ‖a i j l * w l‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, B * ‖w‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]
        exact mul_le_mul (ha i j l) (norm_le_pi_norm w l) (norm_nonneg _) hB
      _ = _ := by simp [nsmul_eq_mul]
  apply L.opNorm_le_bound (by positivity)
  intro v
  have hv : ∑ i, v i • Pi.single i (1 : ℝ) = v := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).sum_repr v
  calc
    ‖L v‖ = ‖∑ i, v i • L (Pi.single i 1)‖ := by
      simpa only [map_sum, map_smul] using congrArg (fun u => ‖L u‖) hv.symm
    _ ≤ ∑ i, ‖v i • L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, ‖v‖ * ((m : ℝ) * (B * ‖w‖)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (hcol i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp [nsmul_eq_mul]
      ring

variable {z : (Fin n → ℝ) → Fin m → ℝ} {x₀ : Fin n → ℝ}
  {A : Fin n → Fin m → Fin m → (Fin n → ℝ) → ℝ}
  (hd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ z x)
  (heq : ∀ i j, ∀ᶠ x in 𝓝 x₀,
    lineDeriv ℝ (fun y => z y j) x (Pi.single i 1) = ∑ l, A i j l x * z x l)
  (hA : ∀ i j l, ∃ b : ℝ, ∀ᶠ x in 𝓝 x₀, ‖A i j l x‖ ≤ b)

include hd heq hA

/-- .                                                                                     
                                                                                          
                                                                                                   -/
theorem exists_norm_fderiv_le_of_partials :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ z x‖ ≤ C * ‖z x‖ := by
  choose b hb using hA
  obtain ⟨B, hB⟩ := Finite.exists_le (fun p : Fin n × Fin m × Fin m => b p.1 p.2.1 p.2.2)
  have hb' : ∀ᶠ x in 𝓝 x₀, ∀ i j l, ‖A i j l x‖ ≤ b i j l := by
    simpa only [eventually_all] using hb
  have heq' : ∀ᶠ x in 𝓝 x₀, ∀ i j,
      lineDeriv ℝ (fun y => z y j) x (Pi.single i 1) = ∑ l, A i j l x * z x l := by
    simpa only [eventually_all] using heq
  refine ⟨(n : ℝ) * m * ‖B‖, by positivity, ?_⟩
  filter_upwards [hd, heq', hb'] with x hdx hx hbx
  apply opNorm_le_of_coord_system (a := fun i j l => A i j l x) (norm_nonneg B)
  · intro i j
    have h := hx i j
    rwa [(differentiableAt_pi.mp hdx j).lineDeriv_eq_fderiv, fderiv_apply hdx j] at h
  · exact fun i j l => (hbx i j l).trans ((hB (i, j, l)).trans (Real.le_norm_self B))

/-- .                                                                                 -/
theorem eventually_eq_zero_of_partials (hzero : z x₀ = 0) : ∀ᶠ x in 𝓝 x₀, z x = 0 := by
  obtain ⟨C, _, hb⟩ := exists_norm_fderiv_le_of_partials hd heq hA
  exact eventually_eq_zero_of_norm_fderiv_le hzero hd hb

end Coordinates

end LocalLinearZero

#print axioms LocalLinearZero.eqOn_zero_of_norm_fderiv_le
#print axioms LocalLinearZero.eventually_eq_zero_of_norm_fderiv_le
#print axioms LocalLinearZero.opNorm_le_of_coord_system
#print axioms LocalLinearZero.exists_norm_fderiv_le_of_partials
#print axioms LocalLinearZero.eventually_eq_zero_of_partials
