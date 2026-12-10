import Submission.Proof.StratSpecial

/-! .                                                                      

                                                                                      
                                                                                        
                                                                                         
                                                                                         
-/

open Filter MvPolynomial
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat.Block

variable {σ B : Type*} [CommRing B]

/-- .                                                                             -/
def eqLocus (b : Block σ ℝ) : Set (σ → ℝ) := {y | ∀ r, eval y (b.eqn r) = 0}

/-- .                                                                           -/
def regLocus (b : Block σ ℝ) : Set (σ → ℝ) := {y | b.ValidAt (eval y)}

/-- .                                                                                
                                                                                    -/
def ZeroGerm (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ) (x : σ → ℝ) : Prop :=
  ∀ᶠ y in 𝓝[(b.mapCoeff μ).eqLocus] x, ∀ h ∈ H, eval y (MvPolynomial.map μ h) = 0

/-- .                                                                                        -/
@[simp] theorem V_col (b : Block σ B) (r : Fin b.k) (p : MvPolynomial σ B) :
    b.V (b.col r) p = 0 := by
  let e := snocEquiv b.k
  have h : e (.inl r) ≠ e (.inr ()) := e.injective.ne Sum.inl_ne_inr
  apply Matrix.det_zero_of_column_eq (M := (b.append (b.col r) p).jac) h
  intro a
  change pderiv (Sum.elim b.col (fun _ => b.col r) (e.symm (e (.inl r)))) _ =
    pderiv (Sum.elim b.col (fun _ => b.col r) (e.symm (e (.inr ())))) _
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

/-- .                                                                                      -/
theorem validAt_mapCoeff_iff (b : Block σ B) (μ : B →+* ℝ) (x : σ → ℝ) :
    (b.mapCoeff μ).ValidAt (eval x) ↔ b.ValidAt ((eval x).comp (MvPolynomial.map μ)) := by
  simp only [ValidAt, mapCoeff_minor, RingHom.comp_apply]
  rfl

/-- .                                                                               -/
theorem ValidAt.eventually_valid {b : Block σ ℝ} {x : σ → ℝ} (hx : b.ValidAt (eval x)) :
    ∀ᶠ y in 𝓝[b.eqLocus] x, b.ValidAt (eval y) := by
  filter_upwards [self_mem_nhdsWithin, (b.minor.continuous_eval.continuousAt.eventually_ne
    hx.2).filter_mono nhdsWithin_le_nhds] with y hy hm
  exact ⟨hy, hm⟩

variable [Fintype σ]

/-- .                                                                              
                                                                                         
                                                                                          -/
theorem RegularChart.eventually_V_eq_zero {b : Block σ ℝ} {x : σ → ℝ} (c : RegularChart b x)
    {p : MvPolynomial σ ℝ} (hp : ∀ᶠ y in 𝓝[b.eqLocus] x, eval y p = 0) (i : σ) :
    ∀ᶠ y in 𝓝[b.eqLocus] x, eval y (b.V i p) = 0 := by
  obtain ⟨i | r, rfl⟩ := c.e.surjective i
  · have ht : Tendsto c.param (𝓝 (c.free x)) (𝓝[b.eqLocus] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, c.solves⟩
      simpa only [c.param_base] using c.contDiffAt_param.continuousAt.tendsto
    have hp' := ht.eventually hp
    have hV : ∀ᶠ u in 𝓝 (c.free x), eval (c.param u) (b.V (c.e (.inl i)) p) = 0 := by
      filter_upwards [c.eventually_lineDeriv, hp'.eventually_nhds] with u hline hu
      have h0 : (fun t => eval (c.param t) p) =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := hu
      rw [hline i p, h0.lineDeriv_eq]
      simp [lineDeriv]
    have h := c.continuous_free.continuousAt.tendsto.eventually hV
    filter_upwards [c.eventually_param_free, h.filter_mono nhdsWithin_le_nhds] with y hy hv
    rwa [hy] at hv
  · simp [c.col_eq]

variable [IsNoetherianRing B]

/-- .                                                                                -/
def TestsZero (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ) (x : σ → ℝ) : Prop :=
  ∀ j, eval x (MvPolynomial.map μ ((b.cert H).Z j)) = 0

/-- .                                                                                         
                                                                                         
                                                                       -/
theorem testsZero_iff_zeroGerm (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ)
    {x : σ → ℝ} (hx : (b.mapCoeff μ).ValidAt (eval x)) :
    b.TestsZero H μ x ↔ b.ZeroGerm H μ x := by
  constructor
  · intro hz
    have hs : b.SettledAt H ((eval x).comp (MvPolynomial.map μ)) :=
      ⟨(b.validAt_mapCoeff_iff μ x).mp hx, hz⟩
    exact hs.zero_near μ x
  · intro hg
    obtain ⟨c⟩ := (b.mapCoeff μ).nonempty_regularChart x hx
    let good (p : MvPolynomial σ B) :=
      ∀ᶠ y in 𝓝[(b.mapCoeff μ).eqLocus] x, eval y (MvPolynomial.map μ p) = 0
    have hH : ∀ h ∈ H, good h := fun h hh => hg.mono fun _ hy => hy h hh
    have hV (p : MvPolynomial σ B) (hp : good p) (i : σ) : good (b.V i p) := by
      simpa only [mapCoeff_V] using c.eventually_V_eq_zero hp i
    rcases (b.cert H).locate good hH with h | ⟨j, i, hj, bad⟩
    · exact fun j => (h j).self_of_nhdsWithin hx.1
    · exact (bad (hV _ hj i)).elim

/-- .                                                                                   
                                                              -/
theorem eventually_zeroGerm_iff (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ)
    {x : σ → ℝ} (hx : (b.mapCoeff μ).ValidAt (eval x)) :
    ∀ᶠ y in 𝓝[(b.mapCoeff μ).eqLocus] x, b.ZeroGerm H μ y ↔ b.ZeroGerm H μ x := by
  by_cases h : b.ZeroGerm H μ x
  · exact (eventually_eventually_nhdsWithin.mpr h).mono fun _ hy => iff_of_true hy h
  · have hz : ¬ b.TestsZero H μ x := mt (b.testsZero_iff_zeroGerm H μ hx).mp h
    obtain ⟨j, hj⟩ := not_forall.mp hz
    have hn := (MvPolynomial.map μ ((b.cert H).Z j)).continuous_eval.continuousAt.eventually_ne hj
    filter_upwards [hx.eventually_valid, hn.filter_mono nhdsWithin_le_nhds] with y hy hne
    exact iff_of_false (fun h' => hne ((b.testsZero_iff_zeroGerm H μ hy).mpr h' j)) h

/-- .                                                                       -/
theorem eventually_testsZero_iff (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ)
    {x : σ → ℝ} (hx : (b.mapCoeff μ).ValidAt (eval x)) :
    ∀ᶠ y in 𝓝[(b.mapCoeff μ).eqLocus] x, b.TestsZero H μ y ↔ b.TestsZero H μ x := by
  filter_upwards [hx.eventually_valid, b.eventually_zeroGerm_iff H μ hx] with y hy he
  exact (b.testsZero_iff_zeroGerm H μ hy).trans (he.trans (b.testsZero_iff_zeroGerm H μ hx).symm)

/-- .                                                                                    -/
theorem isClopen_zeroGerm (b : Block σ B) (H : Finset (MvPolynomial σ B)) (μ : B →+* ℝ) :
    IsClopen {x : (b.mapCoeff μ).regLocus | b.ZeroGerm H μ x} := by
  have stable (x : (b.mapCoeff μ).regLocus) :
      ∀ᶠ y : (b.mapCoeff μ).regLocus in 𝓝 x, b.ZeroGerm H μ y ↔ b.ZeroGerm H μ x :=
    (eventually_nhds_subtype_iff _ x _).mpr ((b.eventually_zeroGerm_iff H μ x.property).filter_mono
      (nhdsWithin_mono _ fun _ hy => hy.1))
  constructor
  · apply isOpen_compl_iff.mp <| isOpen_iff_eventually.mpr ?_
    intro x hx
    exact (stable x).mono fun _ hy h => hx (hy.mp h)
  · apply isOpen_iff_eventually.mpr
    intro x hx
    exact (stable x).mono fun _ hy => hy.mpr hx

end Erdos1083.Strat.Block
end
