import Submission.Proof.StratAnalyticCoords
import Submission.Proof.StratAnalyticTangent

/-! .                                                 

                                                                                  
                                                                                        
                                                                                      
                                  -/

namespace Erdos1083.Strat.Block
open Filter Set MvPolynomial Matrix RealCoords
open scoped Topology Classical
noncomputable section

variable {σ : Type*}

/-- .                                                                          -/
structure RegularChart (b : Block σ ℝ) (x : σ → ℝ) where
  n : ℕ
  e : Fin n ⊕ Fin b.k ≃ σ
  col_eq : ∀ j, e (.inr j) = b.col j
  ψ : (Fin n → ℝ) → (Fin b.k → ℝ)
  base : ψ (splitCoords e x).1 = (splitCoords e x).2
  smooth : ContDiffAt ℝ 1 ψ (splitCoords e x).1
  solves : ∀ᶠ u in 𝓝 (splitCoords e x).1, ∀ r, splitEval e (b.eqn r) (u, ψ u) = 0
  graph_iff : ∀ᶠ y in 𝓝 x, (∀ r, eval y (b.eqn r) = 0) ↔
    ψ (splitCoords e y).1 = (splitCoords e y).2

variable (b : Block σ ℝ)

/-- .                                                                       -/
theorem exists_coordSplit [Finite σ] (hc : Function.Injective b.col) :
    ∃ (n : ℕ) (e : Fin n ⊕ Fin b.k ≃ σ), ∀ j, e (.inr j) = b.col j := by
  classical
  let S := Set.range b.col
  let _ := Fintype.ofFinite ↥(Sᶜ)
  let e := (Equiv.sumComm _ _).trans
    (((Equiv.ofInjective b.col hc).sumCongr (Fintype.equivFin ↥(Sᶜ)).symm).trans
      (Equiv.Set.sumCompl S))
  exact ⟨_, e, fun _ => rfl⟩

/-- .                                                                                    -/
theorem nonempty_regularChart [Fintype σ] (x : σ → ℝ) (hx : b.ValidAt (eval x)) :
    Nonempty (RegularChart b x) := by
  obtain ⟨n,e,he⟩ := b.exists_coordSplit hx.injective
  let w := splitCoords e x
  let F : (Fin n → ℝ) × (Fin b.k → ℝ) → (Fin b.k → ℝ) := fun t r => splitEval e (b.eqn r) t
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun r => contDiff_splitEval e (b.eqn r)
  have hF0 : F w = 0 := funext fun r => by simpa [F, w, splitEval] using hx.1 r
  let L := (fderiv ℝ F w).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin b.k → ℝ))
  have hL : (L : (Fin b.k → ℝ) → Fin b.k → ℝ) = (b.jacAt x).mulVec := by
    funext v r
    calc
      _ = fderiv ℝ (fun t => F t r) w (0,v) :=
        congrArg (fun D : _ →L[ℝ] ℝ => D (0,v)) (fderiv_apply (hF.differentiable one_ne_zero w) r).symm
      _ = _ := by
        change fderiv ℝ (splitEval e (b.eqn r)) w (0,v) = _
        rw [fderiv_splitEval]
        simp [he, splitEval, w, mulVec]
  have hu : IsUnit (b.jacAt x) := (isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_ne_zero.mpr (by rw [← b.eval_minor]; exact hx.2)
  have hi : Function.Injective L := by rw [hL]; exact mulVec_injective_iff_isUnit.mpr hu
  have hs : Function.Surjective L := by rw [hL]; exact mulVec_surjective_iff_isUnit.mpr hu
  have hInv : L.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩
  have cdf : ContDiffAt ℝ 1 F w := hF.contDiffAt
  let ψ := cdf.implicitFunction one_ne_zero hInv
  refine ⟨⟨n,e,he,ψ,cdf.implicitFunction_apply_self one_ne_zero hInv,
    cdf.contDiffAt_implicitFunction one_ne_zero hInv,?_,?_⟩⟩
  · filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero hInv] with u hu
    exact fun r => congrFun (hu.trans hF0) r
  · filter_upwards [(splitCoords e).continuous.continuousAt.tendsto.eventually
      (cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero hInv)] with y hy
    rw [hF0] at hy
    simpa [F, splitEval, ψ, funext_iff] using hy

namespace RegularChart
variable {b} {x : σ → ℝ} (c : RegularChart b x)

/-- .                                     -/
def free (y : σ → ℝ) : Fin c.n → ℝ := (splitCoords c.e y).1

/-- .                                                  -/
def param (u : Fin c.n → ℝ) : σ → ℝ := (splitCoords c.e).symm (u, c.ψ u)

@[simp] theorem free_param (u : Fin c.n → ℝ) : c.free (c.param u) = u := by
  simp [free, param]

@[simp] theorem param_base : c.param (c.free x) = x := by
  simp [param, free, c.base]

theorem continuous_free : Continuous c.free := continuous_fst.comp (splitCoords c.e).continuous

theorem eventually_param_free : ∀ᶠ y in 𝓝[{y | ∀ r, eval y (b.eqn r) = 0}] x,
    c.param (c.free y) = y := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [c.graph_iff] with y hy hzero
  simp [param, free, hy.mp hzero]

theorem contDiffAt_param [Fintype σ] : ContDiffAt ℝ 1 c.param (c.free x) :=
  (splitCoords c.e).symm.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk c.smooth)

/-- .                                                                          
                                                                                -/
theorem eventually_lineDeriv [Fintype σ] : ∀ᶠ u in 𝓝 (c.free x), ∀ (i : Fin c.n) (p : MvPolynomial σ ℝ),
    eval (c.param u) (b.V (c.e (.inl i)) p) = eval (c.param u) b.minor *
      lineDeriv ℝ (fun t => eval (c.param t) p) u (Pi.single i 1) := by
  filter_upwards [c.smooth.eventually (by decide), c.solves.eventually_nhds] with u hu hzero
  intro i p
  have hd := hu.differentiableAt one_ne_zero
  have hline (q : MvPolynomial σ ℝ) :
      lineDeriv ℝ (fun t => eval (c.param t) q) u (Pi.single i 1) =
        eval (c.param u) (pderiv (c.e (.inl i)) q) +
          (fun j => eval (c.param u) (pderiv (b.col j) q)) ⬝ᵥ fderiv ℝ c.ψ u (Pi.single i 1) := by
    simpa only [c.col_eq, splitEval, param] using lineDeriv_splitEval_graph c.e q hd i
  rw [hline]
  apply b.eval_V_of_tangent
  intro r
  have hloc : (fun t => eval (c.param t) (b.eqn r)) =ᶠ[𝓝 u] (fun _ => (0:ℝ)) :=
    hzero.mono fun t ht => ht r
  refine (hline (b.eqn r)).symm.trans ?_
  rw [hloc.lineDeriv_eq]
  simp [lineDeriv]

end RegularChart
end
end Erdos1083.Strat.Block
