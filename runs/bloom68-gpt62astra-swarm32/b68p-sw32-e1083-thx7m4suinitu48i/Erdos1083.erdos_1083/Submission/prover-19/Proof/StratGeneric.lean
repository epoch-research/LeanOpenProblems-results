import Submission.Proof.ACDimension
import Submission.Proof.StratSpecial

/-! .                                               

                                                                                         
                                                                                        
                                                            
-/

namespace Erdos1083.Strat.Block.RegularChart
open Filter MvPolynomial
open scoped Topology

variable {σ : Type*} [Fintype σ] {b : Block σ ℝ} {x : σ → ℝ}

/-- .                                                                                      -/
theorem tendsto_param_nhdsWithin (c : RegularChart b x) :
    Tendsto c.param (𝓝 (c.free x)) (𝓝[{y | ∀ r, eval y (b.eqn r) = 0}] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, c.solves⟩
  simpa only [c.param_base] using c.contDiffAt_param.continuousAt.tendsto

/-- .                                                                                  
                                                                                   -/
theorem frequently_mem_validAt_algIndependent (c : RegularChart b x)
    (K : Type*) [Field K] [Algebra K ℝ] [Countable K] (hx : b.ValidAt (eval x))
    {S : Set (σ → ℝ)} (hS : S ∈ 𝓝[{y | ∀ r, eval y (b.eqn r) = 0}] x) :
    ∃ᶠ y in 𝓝[{y | ∀ r, eval y (b.eqn r) = 0}] x,
      y ∈ S ∧ b.ValidAt (eval y) ∧ AlgebraicIndependent K (c.free y) := by
  refine Eventually.and_frequently hS (Eventually.and_frequently ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin,
      (b.minor.continuous_eval.continuousAt.eventually_ne hx.2).filter_mono nhdsWithin_le_nhds]
      with y hy hminor
    exact ⟨hy, hminor⟩
  · apply c.tendsto_param_nhdsWithin.frequently
    have hi : ∃ᶠ u in 𝓝 (c.free x), AlgebraicIndependent K u :=
      mem_closure_iff_frequently.mp (AC.dense_algIndependent (K := K) (c.free x))
    simpa only [c.free_param] using hi

/-- .                                                                                 -/
theorem n_eq_card_sub (c : RegularChart b x) : c.n = Fintype.card σ - b.k := by
  rw [← Fintype.card_congr c.e]
  simp

/-- .                                                                                
                                                            -/
theorem card_sub_le_trdeg (c : RegularChart b x) {K : Type*} [Field K] [Algebra K ℝ]
    {y : σ → ℝ} (hi : AlgebraicIndependent K (c.free y)) :
    ((Fintype.card σ - b.k : ℕ) : Cardinal) ≤ Algebra.trdeg K (PointField K y) := by
  have hl : AlgebraicIndependent K (fun i : Fin c.n => pointLift K y (c.e (.inl i))) :=
    .of_comp (PointField K y).val hi
  simpa only [← c.n_eq_card_sub, Cardinal.mk_fintype, Fintype.card_fin] using hl.cardinalMk_le_trdeg

/-- .                                                                                      -/
theorem frequently_mem_trdeg_ge (c : RegularChart b x)
    (K : Type*) [Field K] [Algebra K ℝ] [Countable K] (hx : b.ValidAt (eval x))
    {S : Set (σ → ℝ)} (hS : S ∈ 𝓝[{y | ∀ r, eval y (b.eqn r) = 0}] x) :
    ∃ᶠ y in 𝓝[{y | ∀ r, eval y (b.eqn r) = 0}] x,
      y ∈ S ∧ b.ValidAt (eval y) ∧ AlgebraicIndependent K (c.free y) ∧
        ((Fintype.card σ - b.k : ℕ) : Cardinal) ≤ Algebra.trdeg K (PointField K y) :=
  (c.frequently_mem_validAt_algIndependent K hx hS).mono fun _ ⟨hyS, hv, hi⟩ =>
    ⟨hyS, hv, hi, c.card_sub_le_trdeg hi⟩

variable {K : Type*} [Field K] [Algebra K ℝ] {a : Block σ K}

/-- .                                                                                     -/
theorem trdeg_eq_of_mapCoeff (c : RegularChart (a.mapCoeff (algebraMap K ℝ)) x) {y : σ → ℝ}
    (hy : (a.mapCoeff (algebraMap K ℝ)).ValidAt (eval y)) (hi : AlgebraicIndependent K (c.free y)) :
    Algebra.trdeg K (PointField K y) = ((Fintype.card σ - a.k : ℕ) : Cardinal) := by
  have h : a.ValidAt ((aeval y).toRingHom.comp (MvPolynomial.map (RingHom.id K))) := by
    constructor
    · intro i
      simpa only [mapCoeff, eval_map, RingHom.comp_apply, MvPolynomial.map_id,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def] using hy.1 i
    · simpa only [mapCoeff_minor, eval_map, RingHom.comp_apply, MvPolynomial.map_id,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def] using hy.2
  exact le_antisymm h.trdeg_le (c.card_sub_le_trdeg hi)

/-- .                                                                                
                                                                                -/
theorem frequently_mem_trdeg_eq_mapCoeff [Countable K] (c : RegularChart (a.mapCoeff (algebraMap K ℝ)) x)
    (hx : (a.mapCoeff (algebraMap K ℝ)).ValidAt (eval x)) {S : Set (σ → ℝ)}
    (hS : S ∈ 𝓝[{y | ∀ r, eval y ((a.mapCoeff (algebraMap K ℝ)).eqn r) = 0}] x) :
    ∃ᶠ y in 𝓝[{y | ∀ r, eval y ((a.mapCoeff (algebraMap K ℝ)).eqn r) = 0}] x,
      y ∈ S ∧ (a.mapCoeff (algebraMap K ℝ)).ValidAt (eval y) ∧ AlgebraicIndependent K (c.free y) ∧
        Algebra.trdeg K (PointField K y) = ((Fintype.card σ - a.k : ℕ) : Cardinal) :=
  (c.frequently_mem_validAt_algIndependent K hx hS).mono fun _ ⟨hyS, hv, hi⟩ =>
    ⟨hyS, hv, hi, c.trdeg_eq_of_mapCoeff hv hi⟩

end Erdos1083.Strat.Block.RegularChart

section Client
open Erdos1083.Strat MvPolynomial

--                                                                                             
example {σ : Type*} [Fintype σ] (a : Block σ ℚ) (x : σ → ℝ)
    (hx : (a.mapCoeff (algebraMap ℚ ℝ)).ValidAt (eval x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : σ → ℝ, dist y x < ε ∧ (a.mapCoeff (algebraMap ℚ ℝ)).ValidAt (eval y) ∧
      Algebra.trdeg ℚ (PointField ℚ y) = ((Fintype.card σ - a.k : ℕ) : Cardinal) := by
  obtain ⟨c⟩ := (a.mapCoeff (algebraMap ℚ ℝ)).nonempty_regularChart x hx
  obtain ⟨y, hy, hv, _, hd⟩ := (c.frequently_mem_trdeg_eq_mapCoeff hx
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε))).exists
  exact ⟨y, hy, hv, hd⟩

end Client
