import Submission.FlagBridge713
import Submission.FlagCenter713
import Submission.FlagRoute713
import Submission.FlagEntropy713
import Submission.FlagComplexMoments

/-! # Polynomial diffusion forces a fixed guarded graph

The depth `D`, maximum half-length `T`, and all sample and blocker sizes are
fixed before the order of the host. Only the dyadic half-length is selected
after seeing the complex. The two-sided entropy estimate at this length is
combined with the bridge, center sampling, and dyadic routing theorems.
-/

set_option maxHeartbeats 10000000

namespace FlagPolynomial
open Filter Real Topology SimpleGraph FlagWalk FlagGraph713

universe u

private noncomputable def threshold (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 6000 : ℝ)

private noncomputable def bridgeError (t M : ℕ) (p L : ℝ) : ℝ :=
  2 * ((t : ℝ) + t + 1)^2 * p + 2 * (t : ℝ) * M * L * p

private theorem bridgeError_mono {l T M : ℕ} {p L : ℝ} (hl : l ≤ T) (hp : 0 ≤ p) (hL : 0 ≤ L) :
    bridgeError l M p L ≤ bridgeError T M p L := by
  unfold bridgeError
  gcongr

private theorem decay (a A : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => A * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, mul_zero] using
    ((tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A

/-- Once all combinatorial sizes are fixed, each entropy tail costs less than
`1/10000`, while the repeat and blocker terms together cost at most `1/2000`.
The same order cutoff also works for center collisions and guard freshness. -/
private theorem eventually_budgets (D T N g : ℕ) (hD : 1000000000 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      1 < threshold n ∧
      (2 * log n / (D : ℝ) + 1) / log (threshold n) < 1/10000 ∧
      bridgeError T N (FlagComplex.width n) (threshold n) ≤ 1/2000 ∧
      2 * (N : ℝ)^2 * FlagComplex.width n < 1/8 ∧ (g : ℝ) * FlagComplex.width n < 1 := by
  have logLarge := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (1000000000 : ℝ)
  have repeats := (decay (1/3000) (2*((T : ℝ)+T+1)^2) (by norm_num)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/4000)
  have blockers := (decay (1/6000) (2*(T : ℝ)*N) (by norm_num)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/4000)
  have collisions := (decay (1/3000) (2*(N : ℝ)^2) (by norm_num)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/8)
  have guards := (decay (1/3000) (g : ℝ) (by norm_num)).eventually_lt_const zero_lt_one
  filter_upwards [eventually_ge_atTop (2 : ℕ), logLarge, repeats, blockers, collisions, guards]
    with n hn hlog hrep hblock hcoll hguard
  change (1000000000 : ℝ) ≤ log (n : ℝ) at hlog
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn'
  have hL : 1 < threshold n := one_lt_rpow hn' (by norm_num)
  refine ⟨hL, ?_, ?_, hcoll, hguard⟩
  · rw [div_lt_iff₀ (log_pos hL), threshold, log_rpow hn0]
    have hDr : (1000000000 : ℝ) ≤ D := by exact_mod_cast hD
    have hdiv := div_le_div_of_nonneg_left (by linarith only [hlog] : 0 ≤ 2 * log (n : ℝ))
      (by norm_num : (0 : ℝ) < 1000000000) hDr
    linarith only [hdiv, hlog]
  · have hprod : threshold n * FlagComplex.width n = (n : ℝ) ^ (-(1/6000) : ℝ) := by
      rw [threshold, FlagComplex.width, ← rpow_add hn0]; norm_num
    change 2*((T : ℝ)+T+1)^2*FlagComplex.width n < 1/4000 at hrep
    change 2*(T : ℝ)*N*(n : ℝ)^(-(1/6000) : ℝ) < 1/4000 at hblock
    rw [bridgeError, mul_assoc (2*(T : ℝ)*N), hprod]
    linarith only [hrep, hblock]

/-- Any sufficiently large fixed depth gives a single target for every
sufficiently large host, uniformly over its vertex type, graph and complex. -/
theorem eventually_contained_of_large_depth (D : ℕ) (hD : 1000000000 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ (G : SimpleGraph W) (C : FlagWalk.Complex G), C.diffuse (FlagComplex.width n) → H (2^D-2) ⊑ G := by
  let T : ℕ := 2^D
  let N := routeSize T
  have hN : 1000 ≤ N := le_mul_of_one_le_right' (Nat.succ_le_succ (Nat.zero_le (T+1)))
  filter_upwards [eventually_budgets D T N (guardBudget (T-2)) hD] with n budget
  obtain ⟨hL, hent, herr, hcoll, hguard⟩ := budget
  intro W _ hcard G C hd
  obtain ⟨s, hs, hf, hr⟩ := C.exists_dyadic_badMass_le_vertices D (by omega) (threshold n) hL
  rw [hcard] at hf hr
  let l : ℕ := 2^s
  have hl : l ≤ T := Nat.pow_le_pow_right (by decide) hs.le
  have hp : 0 ≤ FlagComplex.width n := rpow_nonneg (Nat.cast_nonneg n) _
  have hL0 : 0 ≤ threshold n := (zero_lt_one.trans hL).le
  have hcost := (bridgeError_mono (M := N) hl hp hL0).trans herr
  have cheap : C.badMass l (threshold n) + C.badMassRev l (threshold n) +
      bridgeError l N (FlagComplex.width n) (threshold n) ≤ 1/1000 := by
    have hf' : C.badMass l (threshold n) < 1/10000 := hf.trans_lt hent
    have hr' : C.badMassRev l (threshold n) < 1/10000 := hr.trans_lt hent
    linarith only [hf', hr', hcost]
  have mass := (C.incompatible_mass_le l N (FlagComplex.width n) (threshold n) hd hp hL0).trans cheap
  obtain ⟨sample, inj, dense⟩ := C.exists_denseSample_of_incompatible_mass l N N
    (FlagComplex.width n) (1/1000) (Nat.two_pow_pos s) hd mass hN le_rfl hcoll
  exact contained_of_dyadic_denseSample C (D := D) (s := s+1) (Nat.succ_le_of_lt hs)
    (N := N) (M := N) le_rfl le_rfl sample inj (by simpa only [l, Nat.pow_succ, Nat.mul_two] using dense)
    hd hguard

/-- A fixed forbidden graph is forced by a polynomially diffuse complex. -/
theorem exists_eventually_contained : ∃ k : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ (G : SimpleGraph W) (C : FlagWalk.Complex G), C.diffuse (FlagComplex.width n) → H k ⊑ G := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 1000000000 ≤ D := ⟨10000000000, by decide⟩
  exact ⟨2^D-2, eventually_contained_of_large_depth D hD⟩

/-- Recompute both moments on each spanning subgraph; its forbidden graph
is the same one, independent of the host and of the subgraph. -/
theorem exists_eventually_hereditary_counts : ∃ k : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ (G : SimpleGraph W), (H k).Free G → ∀ B ≤ G, FlagComplex.Counts n B 32 := by
  obtain ⟨k, he⟩ := exists_eventually_contained.{u}
  exact ⟨k, FlagComplex.eventually_hereditary_counts_H k he⟩

/-- The finite ordinal form used by the inverse estimates. -/
theorem exists_eventually_counts_fin : ∃ k : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ B : SimpleGraph (Fin n), (H k).Free B → FlagComplex.Counts n B 32 := by
  obtain ⟨k, hc⟩ := exists_eventually_hereditary_counts.{0}
  refine ⟨k, ?_⟩
  filter_upwards [hc] with n hn
  intro B hB
  exact hn (Fintype.card_fin n) B hB B le_rfl

end FlagPolynomial
