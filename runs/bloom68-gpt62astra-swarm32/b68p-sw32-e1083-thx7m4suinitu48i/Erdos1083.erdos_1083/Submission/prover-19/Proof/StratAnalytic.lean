import Submission.Proof.StratAnalyticChart
import Submission.Proof.LocalLinearZero

/-! .                                                                            

                                                                                          
                                                                                          
                                                                                           
                                                                                         
                                                                                           
                         -/

namespace Erdos1083.Strat.Block
open MvPolynomial Filter RealCoords
open scoped Topology
noncomputable section

variable {σ : Type*} {m : ℕ}

/-- .                                                                                           -/
theorem RegularChart.eventually_eval_param_eq_zero [Fintype σ] {b : Block σ ℝ} {x : σ → ℝ}
    (c : RegularChart b x) (z : Fin m → MvPolynomial σ ℝ) (A : σ → Fin m → Fin m → MvPolynomial σ ℝ)
    (hclosed : ∀ i j, b.V i (z j) = ∑ l, A i j l * z l) (hminor : eval x b.minor ≠ 0)
    (hz : ∀ j, eval x (z j) = 0) :
    ∀ᶠ u in 𝓝 (c.free x), ∀ j, eval (c.param u) (z j) = 0 := by
  let u₀ := c.free x
  let Z (u : Fin c.n → ℝ) (j : Fin m) := eval (c.param u) (z j)
  let a (i : Fin c.n) (j l : Fin m) (u : Fin c.n → ℝ) :=
    eval (c.param u) (A (c.e (.inl i)) j l) / eval (c.param u) b.minor
  have smooth : ContDiffAt ℝ 1 Z u₀ := contDiffAt_pi.mpr fun j =>
    (contDiff_eval (z j)).contDiffAt.comp u₀ c.contDiffAt_param
  have hd : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ Z u :=
    (smooth.eventually (by decide)).mono fun _ h => h.differentiableAt one_ne_zero
  have hc (p : MvPolynomial σ ℝ) : ContinuousAt (fun u => eval (c.param u) p) u₀ :=
    p.continuous_eval.continuousAt.comp c.contDiffAt_param.continuousAt
  have hden : eval (c.param u₀) b.minor ≠ 0 := by simpa only [u₀, c.param_base] using hminor
  have heq (i : Fin c.n) (j : Fin m) : ∀ᶠ u in 𝓝 u₀,
      lineDeriv ℝ (fun t => Z t j) u (Pi.single i 1) = ∑ l, a i j l u * Z u l := by
    filter_upwards [c.eventually_lineDeriv, (hc b.minor).eventually_ne hden] with u hline hne
    have h := hline i (z j)
    rw [hclosed, map_sum] at h
    simp only [map_mul] at h
    calc
      _ = (∑ l, eval (c.param u) (A (c.e (.inl i)) j l) * Z u l) / eval (c.param u) b.minor :=
        (eq_div_iff_mul_eq hne).mpr ((mul_comm _ _).trans h.symm)
      _ = _ := by simp only [a, Finset.sum_div, div_mul_eq_mul_div]
  have ha (i : Fin c.n) (j l : Fin m) : ∃ B : ℝ, ∀ᶠ u in 𝓝 u₀, ‖a i j l u‖ ≤ B := by
    have hca : ContinuousAt (a i j l) u₀ := (hc _).div₀ (hc b.minor) hden
    exact ⟨_, hca.norm.tendsto.eventually_le_const (lt_add_one _)⟩
  have hZ : Z u₀ = 0 := funext fun j => by simp [Z, u₀, hz]
  exact (LocalLinearZero.eventually_eq_zero_of_partials hd heq ha hZ).mono fun u hu j => congrFun hu j

/-- .                                                                                      
                                                                                            
                                                                                        -/
theorem eventually_eval_eq_zero_of_closed [Finite σ] (b : Block σ ℝ)
    (z : Fin m → MvPolynomial σ ℝ) (A : σ → Fin m → Fin m → MvPolynomial σ ℝ)
    (hclosed : ∀ i j, b.V i (z j) = ∑ l, A i j l * z l) (x : σ → ℝ)
    (heqn : ∀ r, eval x (b.eqn r) = 0) (hminor : eval x b.minor ≠ 0)
    (hz : ∀ j, eval x (z j) = 0) :
    ∀ᶠ y in 𝓝[{y : σ → ℝ | ∀ r, eval y (b.eqn r) = 0}] x, ∀ j, eval y (z j) = 0 := by
  let _ := Fintype.ofFinite σ
  obtain ⟨c⟩ := b.nonempty_regularChart x ⟨heqn, hminor⟩
  have hu := c.eventually_eval_param_eq_zero z A hclosed hminor hz
  have hy := c.continuous_free.continuousAt.tendsto.eventually hu
  filter_upwards [c.eventually_param_free, hy.filter_mono nhdsWithin_le_nhds] with y hinv hzero
  rwa [hinv] at hzero

/-- .                                                                            -/
theorem ValidAt.eventually_eval_eq_zero_of_closed [Finite σ] {b : Block σ ℝ} {x : σ → ℝ}
    (hb : b.ValidAt (eval x)) (z : Fin m → MvPolynomial σ ℝ)
    (A : σ → Fin m → Fin m → MvPolynomial σ ℝ)
    (hclosed : ∀ i j, b.V i (z j) = ∑ l, A i j l * z l) (hz : ∀ j, eval x (z j) = 0) :
    ∀ᶠ y in 𝓝[{y : σ → ℝ | ∀ r, eval y (b.eqn r) = 0}] x, ∀ j, eval y (z j) = 0 :=
  b.eventually_eval_eq_zero_of_closed z A hclosed x hb.1 hb.2 hz

end
end Erdos1083.Strat.Block

#print axioms Erdos1083.Strat.Block.eventually_eval_eq_zero_of_closed
#print axioms Erdos1083.Strat.Block.ValidAt.eventually_eval_eq_zero_of_closed
