import Submission.Graph.Basic
import Submission.Graph.SampleBanks
import Submission.Graph.SampleReserve

/-!
# Sparse expanding reserves and vertex banks

* `CyclePartition.sample_reserve`: on any expanding part of an ambient `n`-set,
  produce a reserve with expansion `d n^(-.002)` and hereditary edge bound
  `6000 k^(2-.001)`. Only the ambient order must be sufficiently large.
* `CyclePartition.Sample.vertex_banks`: a true partition into any fixed
  positive number of nonempty banks, each meeting every prescribed large
  witness in at least `n^.96` vertices.
* `Sample.reserve_power` and `Sample.reserve_of_parameters` allow other scales;
  `Sample.exists_coloring`, `Sample.exists_sandwich`, and
  `Sample.bank_coloring_of_budget` are the underlying finite sampling tools.

We use `p = n^(-3a/2)` and tilt `(a/2) log n`. Then the upper-tail exponential
moment exponent on a `k`-set is at most `k² p exp(tilt) ≤ k^(2-a)`. At the
claimed threshold the exponential penalty is `3 (log n) k^(2-a)`, enough to
sum over *all* subsets. The other half of the budget protects the cuts.
-/

namespace CyclePartition
namespace Sample

open Finset Real Filter

/-- All size requirements explicit. The upper and lower tails use the *same*
sample, with retention probability `n^(-3a/2)`. The upper count saving is `a`
and the expansion loss exponent is `2a`. -/
theorem reserve_power_at_scale (Q : Vertices) (E : Edges) {n a d : ℝ}
    (hn : 4 ≤ n) (hQ : (Q.card : ℝ) ≤ n) (ha : 0 < a) (ha1 : a ≤ 1)
    (hgap : 4 ≤ n ^ (a/2)) (hscale : 8 * log n ≤ d * n ^ (-3*a/2))
    (he : Expands Q E d) :
    ∃ R ⊆ ins Q E, Expands Q R (d * n ^ (-2*a)) ∧
      ∀ U ⊆ Q, ((ins U R).card : ℝ) ≤ (6/a) * (U.card : ℝ) ^ (2-a) := by
  have hn0 : 0 < n := by linarith
  have hlog : 1 ≤ log n := by
    rw [← exp_le_exp, exp_log hn0]
    linarith only [exp_one_lt_three, hn]
  let p := n ^ (-3*a/2)
  let t := log n * (a/2)
  have hp : 0 < p := rpow_pos_of_pos hn0 _
  have hp1 : p ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have ht : 0 < t := mul_pos (by linarith) (by positivity)
  have hd : 0 ≤ d := by
    by_contra! h
    have hh : d * p < 0 := mul_neg_of_neg_of_pos h hp
    change 8 * log n ≤ d * p at hscale
    linarith only [hh, hlog, hscale]
  have hs : d * n ^ (-2*a) ≤ d*p/4 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd
    calc n ^ (-2*a) * 4 ≤ n ^ (-2*a) * n ^ (a/2) :=
           mul_le_mul_of_nonneg_left hgap (rpow_pos_of_pos hn0 _).le
         _ = p := by dsimp [p]; rw [← rpow_add hn0]; congr 1; ring
  have hmul : p * exp t = n ^ (-a) := by
    dsimp [p, t]
    rw [← rpow_def_of_pos hn0, ← rpow_add hn0]
    congr 1
    ring
  have htD : t * (6/a) = 3 * log n := by dsimp [t]; field_simp; ring
  refine reserve_of_parameters Q E he hp.le hp1 ht (budget_scale hQ hn) hs
    (by change 2 * log n ≤ d * n^(-3*a/2) / 4; linarith only [hscale])
    (fun k => (6/a) * (k : ℝ)^(2-a)) (by positivity) ?_
  intro k hk hkQ
  let x : ℝ := k
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hk
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hxn : x ≤ n := (Nat.cast_le.mpr hkQ).trans hQ
  have hmean : x^2 * p * exp t ≤ x ^ (2-a) := by
    rw [mul_assoc, hmul]
    calc x^2 * n ^ (-a) ≤ x^2 * x ^ (-a) := mul_le_mul_of_nonneg_left
           (rpow_le_rpow_of_nonpos hx0 hxn (neg_nonpos.mpr ha.le)) (sq_nonneg _)
         _ = _ := by rw [← rpow_two, ← rpow_add hx0, sub_eq_add_neg]
  have hxpow : x ≤ x^(2-a) := calc
    x = x^(1:ℝ) := (rpow_one x).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le hx (by linarith)
  change x^2 * p * exp t - t * (6/a * x^(2-a)) ≤ -(2 * log n) * x
  rw [← mul_assoc t, htD]
  linarith only [hmean, mul_le_mul_of_nonneg_right hlog (rpow_nonneg hx0.le (2-a)),
    mul_le_mul_of_nonneg_left hxpow (show 0 ≤ 2 * log n by linarith)]

/-- Uniform absolute-order threshold for fixed exponents. This form only
needs an upper bound `n` on `Q.card`, not a lower bound on `Q.card`. -/
theorem reserve_power {a δ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 3*a/2 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (Q : Vertices) (E : Edges) (d : ℝ), Q.card ≤ n →
      (n : ℝ)^δ ≤ d → Expands Q E d →
      ∃ R ⊆ ins Q E, Expands Q R (d * (n : ℝ)^(-2*a)) ∧
        ∀ U ⊆ Q, ((ins U R).card : ℝ) ≤ (6/a) * (U.card : ℝ)^(2-a) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 4, eventually_const_le_rpow 4 (half_pos ha),
    eventually_mul_log_le_rpow 8 (by norm_num) (sub_pos.mpr hδ)] with n hn hg hl
  intro Q E d hQ hd he
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  refine reserve_power_at_scale Q E hn' (Nat.cast_le.mpr hQ) ha ha1 hg ?_ he
  calc 8 * log n ≤ (n : ℝ)^(δ - 3*a/2) := hl
       _ = (n : ℝ)^δ * (n : ℝ)^(-3*a/2) := by rw [← rpow_add hn0]; congr 1; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hd (rpow_pos_of_pos hn0 _).le

end Sample

/-- A polynomially thin reserve in the ambient graph notation. The absolute
constant in the hereditary bound is `6000`. In particular the last conjunct
has the form `SparseHereditary 6000 0.001 Q R` of `Graph.SparseInduct`.
There are no simplicity or ambient minimum-degree hypotheses on `E`. -/
theorem sample_reserve : ∃ N : ℕ, ∀ (S Q : Vertices) (E : Edges) (d : ℝ),
    N ≤ S.card → Q ⊆ S → (S.card : ℝ)^(0.995 : ℝ) ≤ d → Expands Q E d →
    ∃ R ⊆ ins Q E, Expands Q R (d * (S.card : ℝ)^(-0.002 : ℝ)) ∧
      ∀ U ⊆ Q, ((ins U R).card : ℝ) ≤ 6000 * (U.card : ℝ)^(2 - 0.001 : ℝ) := by
  obtain ⟨N, hN⟩ := Sample.reserve_power (a := 0.001) (δ := 0.995)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N, fun S Q E d hn hQ hd he => ?_⟩
  simpa only [show -2 * (0.001 : ℝ) = -0.002 by norm_num,
    show (6 : ℝ) / 0.001 = 6000 by norm_num] using hN S.card hn Q E d (Finset.card_le_card hQ) hd he

end CyclePartition
