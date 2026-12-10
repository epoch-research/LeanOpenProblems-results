import Submission.StableScores
import Submission.FrameMenu
import Submission.CleanPattern

/-! Uniform extraction quantified *before* the input pattern. The two composite operations
at the boundary are the proper three-pair snapshot sampler and the sparse field-model ban. -/
noncomputable section
namespace Erdos104.FrontDesign
open StablePocket CoalescentFrame ScalarTemplate Filter MvPolynomial ComplexConjugate Finset

/-- Record the exact native score and budget in the interface to the characteristic-zero
curve model. No real quadratic incidence ban is assumed here: inputs already have a
bounded-width seed chart with literal X/1 owners, regular evaluations on a fixed ultrafilter,
and site-Jacobian defect from the same actual labeled pocket. -/
def ModelBarrier (J M K : ℕ) : Prop := ∀ {n m N₀} {A:Collapse.Pattern n m} {hp:Collapse.Populated A}
    (P : Ready A hp J 40 N₀) (e₀:P.run.sel.O) (s:Finset P.run.sel.U),
    let i₀ := P.tri e₀ 0
    ∀ (chart:Chart s ℂ M) (U:Ultrafilter ℕ), (U:Filter ℕ)≤atTop →
      (∀ᶠ t in U, chart.Matches (P.scalars i₀ i₀ e₀ t)) →
      K * (Fintype.card (Seeds s)+1)^2 ≤ P.run.sel.U.card → False

lemma tolerance (K : ℕ) : ∃ ε > (0:ℝ), ∃ N : ℕ, ∀ s u : ℕ, N≤u → (s:ℝ)≤ε*Real.sqrt u → K*(2*s+1)^2 ≤ u := by
  let k : ℝ := K+1; have hk : 0<k := by dsimp [k]; positivity
  refine ⟨1/(4*k),by positivity,4*(K+1)^2,fun s u hu h => ?_⟩
  have hn : (2*k)^2 ≤ (u:ℝ) := by dsimp [k]; push_cast at *; norm_num [mul_pow]; exact_mod_cast hu
  have hs : 2*k ≤ Real.sqrt u := (Real.le_sqrt (by positivity) (by positivity)).mpr hn
  have hc : (s:ℝ)*(4*k) ≤ Real.sqrt u := by apply (le_div_iff₀ (by positivity)).mp; simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using h
  have hc' : k*(2*(s:ℝ)+1) ≤ Real.sqrt u := by linarith only [hs,hc]
  have h2 := (pow_le_pow_left₀ (by positivity) hc' 2).trans_eq (Real.sq_sqrt (by positivity))
  have h3 : (K:ℝ) ≤ k^2 := by dsimp [k]; nlinarith only [sq_nonneg (K:ℝ), (Nat.cast_nonneg K : 0≤(K:ℝ))]
  have hh := (mul_le_mul_of_nonneg_right h3 (sq_nonneg (2*(s:ℝ)+1))).trans (by simpa only [mul_pow] using h2)
  exact_mod_cast hh

/-- Numerical all-in-one frontend. Thresholds depend ONLY on J and the fixed algorithm
constants, not on the coalescent pattern, number of centers, or a subsequent model. -/
theorem pattern_bound (fold : FoldLaw) {V : Type*} [Fintype V] (N D : Bool→MvPolynomial V ℂ)
    (cov : Frames N D) (ban : ∀ J:ℕ, 0<J → ∃ K:ℕ, ModelBarrier J (budget N D) K)
    (J:ℕ) (hJ:0<J) : ∃ n₀:ℕ, ∀ {n m:ℕ} (A:Collapse.Pattern n m) (hp:Collapse.Populated A),
     n₀ ≤ A.1.val → A.1.val^2 ≤ J*m → ¬Collapse.HasLimit A := by
  classical
  obtain ⟨K,hK⟩ := ban J hJ
  obtain ⟨ε,hε,B,hB⟩ := tolerance K
  obtain ⟨NC,hC⟩ := cov J ε hε
  obtain ⟨N₀,hN⟩ := clean_ready fold J 40 (max NC B) hJ (by decide)
  refine ⟨N₀,fun A hp hn hm hc => ?_⟩
  obtain ⟨P⟩ := hN A hp hn hm hc
  let R : Ready A hp J 40 NC := { P with large := (le_max_left ..).trans P.large }
  obtain ⟨e,_,_⟩ := P.exists_spoke
  let i := P.tri e 0
  have hsp : P.inc i e := P.tri_inc e 0
  let U := Ultrafilter.of (atTop:Filter ℕ)
  let z := P.scalars i i e
  have HH (t : ℕ) : ∃ s:Finset P.run.sel.U, (s.card:ℝ) ≤ ε*Real.sqrt P.run.sel.U.card ∧ Covered N D s (z t) := by
    let p := P.family.absZ t (.inl i)
    let u := P.family.spoke i e t
    have hu : ‖u‖ = 1 := by
      change ‖SnapshotCore.z (CircleJacobian.pts (P.run.snap t).x (P.tri e 0))-SnapshotCore.z ((P.run.snap t).o e)‖=1
      simpa only [P.run.snap_idx,StablePocket.Ready.tri] using PinnedPocket.pin_unit P.run t e 0
    obtain ⟨s,hs,ht⟩ := hC R t p u hu
    refine ⟨s,hs,?_⟩
    have he : affineRow (PinnedPocket.site R.run t p u) = z t := by
      funext ⟨a,b⟩; cases b
      · rfl
      · exact (P.family.snap_real i i e hsp t (.inl a)).symm
    exact he ▸ ht
  obtain ⟨s,hs,chart,hc⟩ := ultra N D (fun s:Finset P.run.sel.U => (s.card:ℝ) ≤ ε*Real.sqrt P.run.sel.U.card) U z (Eventually.of_forall HH)
  exact hK P e s chart U (Ultrafilter.of_le _) hc (by
    simpa only [Seeds,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,mul_comm 2 _] using
      hB s.card P.run.sel.U.card ((le_max_right ..).trans P.large) hs)
end Erdos104.FrontDesign
