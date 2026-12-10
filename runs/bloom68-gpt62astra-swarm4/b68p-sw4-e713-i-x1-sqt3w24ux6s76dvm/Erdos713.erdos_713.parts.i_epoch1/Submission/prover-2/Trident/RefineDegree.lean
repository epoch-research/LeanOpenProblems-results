import Submission.Trident.ClusterDefs
import Submission.Trident.PencilError

/-!
# Refining the degree bound at peak volume

All trimmings are spanning: a label of excessive degree is made isolated, not
removed from the vertex type. The natural cutoff is chosen on the original
sequence using the normalized second moment, with no initial degree cap.
-/

namespace Trident.Descent
open Finset Filter SimpleGraph
open scoped Topology

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem degree_instance_eq (v : V) (a b : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree _ G v a = @SimpleGraph.degree _ G v b :=
  congrArg (@SimpleGraph.degree _ G v) (Subsingleton.elim a b)

open Classical in
/-- Keep precisely those edges whose two endpoints have original degree at most `D`. -/
noncomputable def trimDegree (D : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ G.degree u ≤ D ∧ G.degree v ≤ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem trimDegree_le (D : ℕ) : trimDegree G D ≤ G := fun _ _ h => h.1

theorem trimDegree_isolate {D : ℕ} {v : V} [Fintype (G.neighborSet v)]
    [Fintype ((trimDegree G D).neighborSet v)] (hv : D < G.degree v) :
    (trimDegree G D).degree v = 0 := by
  rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun u hu => hv.not_ge <| (degree_instance_eq G v _ _).le.trans
    (((trimDegree G D).mem_neighborFinset v u).mp hu).2.1

theorem trimDegree_cap (D : ℕ) (v : V) [Fintype ((trimDegree G D).neighborSet v)] :
    (trimDegree G D).degree v ≤ D := by
  classical
  by_cases hv : G.degree v ≤ D
  · exact (degree_le_of_le (trimDegree_le G D)).trans hv
  · rw [trimDegree_isolate G (lt_of_not_ge hv)]; exact Nat.zero_le _

open Classical in
/-- Volume carried by the vertices cut off at `D`, before deleting any edges. -/
noncomputable def highVolume (D : ℕ) : ℕ :=
  ∑ v : V, if D < G.degree v then G.degree v else 0

open Classical in
private noncomputable def arcInd (u v : V) : ℕ := if G.Adj u v then 1 else 0

open Classical in
private theorem sum_arcInd (u : V) : (∑ v : V, arcInd G u v) = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp only [arcInd, sum_boole, Nat.cast_id]

/-- Both orientations of each removed edge are charged, even if only one endpoint was high. -/
theorem vol_le_trim_add (D : ℕ) : vol G ≤ vol (trimDegree G D) + 2 * highVolume G D := by
  classical
  let U (u v : V) := if D < G.degree u then arcInd G u v else 0
  have hU : (∑ u : V, ∑ v : V, U u v) = highVolume G D := by
    simp only [U, highVolume, sum_ite_irrel, sum_const_zero, sum_arcInd]
  have hUr : (∑ u : V, ∑ v : V, U v u) = highVolume G D := sum_comm.trans hU
  calc
    vol G = ∑ u : V, ∑ v : V, arcInd G u v := by simp only [sum_arcInd, vol]
    _ ≤ ∑ u : V, ∑ v : V, (arcInd (trimDegree G D) u v + U u v + U v u) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      by_cases hu : G.degree u ≤ D <;> by_cases hv : G.degree v ≤ D <;>
        simp [U, arcInd, trimDegree, hu, hv, G.adj_comm v u] <;> split_ifs <;> omega
    _ = _ := by simp only [sum_add_distrib, sum_arcInd, hU, hUr, vol]; omega

theorem excess_le_of_le {H : SimpleGraph V} (k : ℕ) (hle : H ≤ G) : excess k H ≤ excess k G := by
  classical
  simp only [excess_eq_sum_erase]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => Nat.sub_le_sub_right ?_ k
  exact card_le_card fun z hz => mem_cn.mpr ⟨hle (mem_cn.mp hz).1, hle (mem_cn.mp hz).2⟩

/-- Cauchy-Schwarz on the degree sequence. -/
theorem vol_sq_le_card_mul_degreeSqSum : vol G ^ 2 ≤ Fintype.card V * degreeSqSum G := by
  classical
  simpa only [vol, degreeSqSum, card_univ, Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => G.degree v))

/-- Ambient-square version of the second moment balance, retaining the deficit on the left. -/
theorem degreeSqSum_add_deficit_le (k : ℕ) : degreeSqSum G + codegDeficit G k ≤
    vol G + k * (Fintype.card V) ^ 2 + excess k G := by
  rw [degreeSqSum_add_deficit, pow_two, ← Nat.mul_assoc]
  gcongr; exact Nat.sub_le _ _

open Classical in
/-- Ordered, incorrect *distinct* pairs (as a product finset, for open-count interfaces). -/
noncomputable def wrongPairs (k : ℕ) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ w G p.1 p.2 ≠ k

@[simp] theorem mem_wrongPairs {k : ℕ} {p : V × V} :
    p ∈ wrongPairs G k ↔ p.1 ≠ p.2 ∧ w G p.1 p.2 ≠ k := by simp [wrongPairs]

/-- Rewrite to a literal product filter even if the caller's `DecidablePred` is different. -/
theorem wrongPairs_eq_filter (k : ℕ) [DecidablePred (fun p : V × V => p.1 ≠ p.2 ∧ w G p.1 p.2 ≠ k)] :
    wrongPairs G k = univ.filter (fun p => p.1 ≠ p.2 ∧ w G p.1 p.2 ≠ k) := by
  ext p; simp

open Classical in
private theorem sum_wrongPairs (k : ℕ) (f : V → V → ℕ) :
    (∑ p ∈ wrongPairs G k, f p.1 p.2) =
      ∑ x : V, ∑ y ∈ univ.erase x with w G x y ≠ k, f x y := by
  simp only [wrongPairs, sum_filter, Fintype.sum_prod_type, ← filter_ne univ]
  simp only [ite_and]

theorem card_wrongPairs_le (k : ℕ) : (wrongPairs G k).card ≤ codegDeficit G k + excess k G := by
  classical
  rw [card_eq_sum_ones, sum_wrongPairs G k (fun _ _ => 1), codegDeficit, excess_eq_sum_erase]
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split <;> omega

theorem wrongPairs_weight_le_badN (k : ℕ) :
    (∑ p ∈ wrongPairs G k, w G p.1 p.2) ≤ ∑ l : V, badN G k l := by
  rw [sum_wrongPairs, sum_badN_eq]; omega

open Classical in
/-- Mean squared relative deviation of the degrees from the real scale `s`. -/
noncomputable def degreeVariance (s : ℝ) : ℝ :=
  (∑ v : V, ((G.degree v : ℝ) / s - 1) ^ 2) / (Fintype.card V : ℝ)

private theorem degreeVariance_nonneg (s : ℝ) : 0 ≤ degreeVariance G s := by
  unfold degreeVariance; positivity

private theorem degreeVariance_expand {s : ℝ} (hs : 0 < s) (hn : 0 < Fintype.card V) :
    degreeVariance G s = (degreeSqSum G : ℝ) / ((Fintype.card V : ℝ) * s ^ 2) -
      2 * ((vol G : ℝ) / ((Fintype.card V : ℝ) * s)) + 1 := by
  classical
  have he (x : ℝ) : (x / s - 1) ^ 2 = x ^ 2 / s ^ 2 - (2 * x) / s + 1 := by
    field_simp; ring
  simp only [degreeVariance, he, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, mul_one, degreeSqSum, vol, Nat.cast_sum, Nat.cast_pow]
  have hn' : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

private theorem tail_sq_charge {r t : ℝ} (ht : 0 ≤ t) (hr : 1 + t ≤ r) :
    t ^ 2 * r ≤ (1 + t) * (r - 1) ^ 2 := by
  have h : t * r ≤ (1 + t) * (r - 1) := by linarith
  calc
    _ = (t * r) * t := by ring
    _ ≤ ((1 + t) * (r - 1)) * (r - 1) := mul_le_mul h (by linarith) ht
      (mul_nonneg (by linarith) (by linarith))
    _ = _ := by ring

/-- A high label pays for its *degree*, not just for its occurrence. This is why
isolating all high labels has negligible cost even without an initial cap. -/
theorem highVolume_charge {s t : ℝ} {D : ℕ} (hs : 0 < s) (ht : 0 ≤ t)
    (hD : (1 + t) * s ≤ D) :
    t ^ 2 * ((highVolume G D : ℝ) / ((Fintype.card V : ℝ) * s)) ≤
      (1 + t) * degreeVariance G s := by
  classical
  let f (v : V) := if D < G.degree v then G.degree v else 0
  have one (v : V) : t ^ 2 * ((f v : ℝ) / s) ≤ (1 + t) * ((G.degree v : ℝ) / s - 1) ^ 2 := by
    by_cases hv : D < G.degree v
    · simp only [f, if_pos hv]
      exact tail_sq_charge ht ((le_div_iff₀ hs).mpr (hD.trans (Nat.cast_le.mpr hv.le)))
    · simp only [f, if_neg hv, Nat.cast_zero, zero_div, mul_zero]; positivity
  calc
    _ = (∑ v : V, t ^ 2 * ((f v : ℝ) / s)) / (Fintype.card V : ℝ) := by
      simp only [← mul_sum, ← sum_div, ← Nat.cast_sum]
      change t ^ 2 * ((∑ v, f v : ℕ) / ((Fintype.card V : ℝ) * s)) = _
      ring
    _ ≤ (∑ v : V, (1 + t) * ((G.degree v : ℝ) / s - 1) ^ 2) / (Fintype.card V : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun v _ => one v) (by positivity)
    _ = _ := by rw [← mul_sum, degreeVariance]; ring

/-- The predicted degree, as a real number (an abbreviation for `√(k*n)`). -/
noncomputable abbrev peakDegree (k n : ℕ) : ℝ := √((k : ℝ) * n)

private theorem peakDegree_sq (k n : ℕ) : peakDegree k n ^ 2 = (k : ℝ) * n :=
  Real.sq_sqrt (by positivity)

private theorem peakDegree_pos {k n : ℕ} (hk : 0 < k) (hn : 0 < n) : 0 < peakDegree k n :=
  Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn))

private theorem peakDegree_atTop {k : ℕ} (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hk : 0 < k) :
    Tendsto (fun i => peakDegree k (n i)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn).const_mul_atTop
    (Nat.cast_pos.mpr hk))

private theorem normalized_balance {m : ℕ} (G : SimpleGraph (Fin m)) (k : ℕ) (hm : 0 < m) :
    (degreeSqSum G : ℝ) / (m : ℝ) ^ 2 + (codegDeficit G k : ℝ) / (m : ℝ) ^ 2 ≤
      (vol G : ℝ) / (m : ℝ) ^ 2 + k + (excess k G : ℝ) / (m : ℝ) ^ 2 := by
  have h := (Nat.cast_le (α := ℝ)).mpr (degreeSqSum_add_deficit_le G k)
  push_cast [Fintype.card_fin] at h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  field_simp
  linarith only [h]

private theorem normalized_badN {m : ℕ} (G : SimpleGraph (Fin m)) (k : ℕ) (hm : 0 < m) :
    ((∑ l, badN G k l : ℕ) : ℝ) / (m : ℝ) ^ 2 ≤
      ((k : ℝ) + 1) * ((vol G : ℝ) / (m : ℝ) ^ 2) + (k : ℝ) ^ 2 +
      (2 * (k : ℝ) + 1) * ((excess k G : ℝ) / (m : ℝ) ^ 2) -
      k * ((degreeSqSum G : ℝ) / (m : ℝ) ^ 2) := by
  have h := (Nat.cast_le (α := ℝ)).mpr (sum_badN_linear G k)
  push_cast [Fintype.card_fin] at h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  field_simp
  push_cast
  linarith only [h]

section Limits
variable {k : ℕ} (n : ℕ → ℕ) (Gs : ∀ i, SimpleGraph (Fin (n i)))
  (hn : Tendsto n atTop atTop) (hk : 0 < k)
  (hvol : Tendsto (fun i => (vol (Gs i) : ℝ) / ((n i : ℝ) * peakDegree k (n i))) atTop (𝓝 1))
  (hex : Tendsto (fun i => (excess k (Gs i) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0))

include hn hk hvol in
private theorem tendsto_peak_vol_div_sq :
    Tendsto (fun i => (vol (Gs i) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) := by
  have hz := (peakDegree_atTop n hn hk).const_div_atTop (k : ℝ)
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) by simpa only [mul_zero] using hvol.mul hz).congr'
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  have hn' : 0 < (n i : ℝ) := Nat.cast_pos.mpr hi
  have hs := peakDegree_pos hk hi
  have he : (k : ℝ) / peakDegree k (n i) = peakDegree k (n i) / n i :=
    (div_eq_div_iff hs.ne' hn'.ne').mpr (by rw [← sq, peakDegree_sq])
  rw [he]
  field_simp

include hn hk hvol hex in
/-- At peak volume the lower (Cauchy-Schwarz) and upper second moments agree. -/
theorem tendsto_degreeSqSum_peak :
    Tendsto (fun i => (degreeSqSum (Gs i) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 (k : ℝ)) := by
  have hsmall := tendsto_peak_vol_div_sq n Gs hn hk hvol
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun i => (k : ℝ) * ((vol (Gs i) : ℝ) / ((n i : ℝ) * peakDegree k (n i))) ^ 2)
      (h := fun i => (vol (Gs i) : ℝ) / (n i : ℝ) ^ 2 + k + (excess k (Gs i) : ℝ) / (n i : ℝ) ^ 2)
      (by simpa using (hvol.pow 2).const_mul (k : ℝ))
      (by simpa using (hsmall.add_const (k : ℝ)).add hex)
  · filter_upwards [hn.eventually_gt_atTop 0] with i hi
    have hn' : 0 < (n i : ℝ) := Nat.cast_pos.mpr hi
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hcs := (Nat.cast_le (α := ℝ)).mpr (vol_sq_le_card_mul_degreeSqSum (Gs i))
    push_cast [Fintype.card_fin] at hcs
    calc
      _ = ((vol (Gs i) : ℝ) ^ 2 / n i) / (n i : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, peakDegree_sq]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hn').mpr (by linarith only [hcs])) (sq_nonneg _)
  · filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact (le_add_of_nonneg_right (by positivity)).trans (normalized_balance (Gs i) k hi)

include hn hk hvol hex in
/-- Degree concentration on the original labels, before any trimming. -/
theorem tendsto_degreeVariance_peak :
    Tendsto (fun i => degreeVariance (Gs i) (peakDegree k (n i))) atTop (𝓝 0) := by
  have hq := tendsto_degreeSqSum_peak n Gs hn hk hvol hex
  have hk' := (Nat.cast_pos (α := ℝ)).mpr hk
  have h := (((hq.div_const (k : ℝ)).sub (hvol.const_mul 2)).add_const 1)
  rw [div_self hk'.ne', mul_one] at h
  rw [show (1 : ℝ) - 2 + 1 = 0 by norm_num] at h
  apply h.congr'
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  rw [degreeVariance_expand (Gs i) (peakDegree_pos hk hi) (by simpa using hi),
    Fintype.card_fin, peakDegree_sq]
  ring

include hn hk hvol hex in
/-- All three ordered-pair errors vanish on the ambient-square scale at peak
volume: the pencil sum (including repeats), and the count and weight of wrong
distinct pairs. No degree cap is needed in this statement. -/
theorem tendsto_pair_errors_peak :
    Tendsto (fun i => ((∑ l, badN (Gs i) k l : ℕ) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun i => ((wrongPairs (Gs i) k).card : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun i => ((∑ p ∈ wrongPairs (Gs i) k, w (Gs i) p.1 p.2 : ℕ) : ℝ) /
      (n i : ℝ) ^ 2) atTop (𝓝 0) := by
  have hv := tendsto_peak_vol_div_sq n Gs hn hk hvol
  have hq := tendsto_degreeSqSum_peak n Gs hn hk hvol hex
  have hb : Tendsto (fun i => ((∑ l, badN (Gs i) k l : ℕ) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun i => by positivity)
      ((hn.eventually_gt_atTop 0).mono fun i hi => normalized_badN (Gs i) k hi)
    simpa only [mul_zero, zero_add, add_zero, sq, sub_self] using
      ((((hv.const_mul ((k : ℝ) + 1)).add_const ((k : ℝ) * k)).add
        (hex.const_mul (2 * (k : ℝ) + 1))).sub (hq.const_mul (k : ℝ)))
  have hd : Tendsto (fun i => (codegDeficit (Gs i) k : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun i => by positivity) _
      (by simpa only [zero_add, add_zero, sub_self] using (((hv.add_const (k : ℝ)).add hex).sub hq))
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    linarith only [normalized_balance (Gs i) k hi]
  refine ⟨hb, ?_, ?_⟩
  · apply squeeze_zero (fun i => by positivity) _ (by simpa using hd.add hex)
    intro i
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_wrongPairs_le (Gs i) k) (sq_nonneg _)
  · exact squeeze_zero (fun i => by positivity) (fun i =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (wrongPairs_weight_le_badN (Gs i) k)) (sq_nonneg _)) hb

end Limits

/-- An adaptive integer cutoff. The total *original degree* above the cutoff
is negligible at scale `n*s`. This only uses relative `L²` concentration and
`s → ∞`; even the rate at which the variance vanishes can be arbitrary. -/
theorem exists_degree_cutoff (n : ℕ → ℕ) (Gs : ∀ i, SimpleGraph (Fin (n i))) (s : ℕ → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hsTop : Tendsto s atTop atTop)
    (hvar : Tendsto (fun i => degreeVariance (Gs i) (s i)) atTop (𝓝 0)) :
    ∃ D : ℕ → ℕ, (∀ i, s i ≤ (D i : ℝ)) ∧ Tendsto D atTop atTop ∧
      Tendsto (fun i => (D i : ℝ) / s i) atTop (𝓝 1) ∧
      Tendsto (fun i => (highVolume (Gs i) (D i) : ℝ) / ((n i : ℝ) * s i)) atTop (𝓝 0) := by
  let t (i : ℕ) := √(√(degreeVariance (Gs i) (s i))) + 1 / s i
  let D (i : ℕ) := ⌈(1 + t i) * s i⌉₊
  have hinv := hsTop.const_div_atTop 1
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [t, Real.sqrt_zero, add_zero] using hvar.sqrt.sqrt.add hinv
  have ht0 (i) : 0 ≤ t i := add_nonneg (Real.sqrt_nonneg _) (div_nonneg zero_le_one (hs i))
  have hceil (i) : (1 + t i) * s i ≤ D i := Nat.le_ceil _
  have hmin (i) : s i ≤ (D i : ℝ) := (le_mul_of_one_le_left (hs i) (by linarith [ht0 i])).trans (hceil i)
  have hspos := hsTop.eventually_gt_atTop 0
  refine ⟨D, hmin, (tendsto_natCast_atTop_iff (R := ℝ)).mp (tendsto_atTop_mono hmin hsTop), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (1 : ℝ))
      (h := fun i => 1 + t i + 1 / s i) tendsto_const_nhds
      (by simpa only [add_zero] using (ht.const_add 1).add hinv)
    · filter_upwards [hspos] with i hi
      exact (one_le_div hi).mpr (hmin i)
    · filter_upwards [hspos] with i hi
      apply (div_le_iff₀ hi).mpr
      rw [add_mul, div_mul_cancel₀ _ hi.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [ht0 i]) (hs i))).le
  · apply squeeze_zero' (.of_forall fun i => by positivity [hs i])
      (g := fun i => (1 + t i) * t i ^ 2) _
      (by simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (ht.const_add 1).mul (ht.pow 2))
    filter_upwards [hspos] with i hi
    have htpos : 0 < t i := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (one_div_pos.mpr hi)
    have hfour : degreeVariance (Gs i) (s i) ≤ t i ^ 4 := by
      calc
        _ = (√(√(degreeVariance (Gs i) (s i)))) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt (degreeVariance_nonneg ..)]
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (one_div_pos.mpr hi).le) _
    have hcharge := highVolume_charge (Gs i) hi (ht0 i) (hceil i)
    rw [Fintype.card_fin] at hcharge
    apply le_of_mul_le_mul_left (a := t i ^ 2) _ (pow_pos htpos 2)
    calc
      _ ≤ _ := hcharge
      _ ≤ (1 + t i) * t i ^ 4 := mul_le_mul_of_nonneg_left hfour (by linarith)
      _ = _ := by ring

open Classical in
/-- All bounds on a single, same-label refinement. Limits use real division,
and the finsets in `badPairs_limit` and `badWeight_limit` exclude all diagonal pairs. -/
structure DegreeRefinement (n : ℕ → ℕ) (k : ℕ) (Gs H : ∀ i, SimpleGraph (Fin (n i)))
    (D : ℕ → ℕ) : Prop where
  trim_eq : ∀ i, H i = trimDegree (Gs i) (D i)
  le_graph : ∀ i, H i ≤ Gs i
  degree_le : ∀ i v, (H i).degree v ≤ D i
  degree_scale : Tendsto (fun i => (D i : ℝ) / peakDegree k (n i)) atTop (𝓝 1)
  cutoff_atTop : Tendsto D atTop atTop
  vol_limit : Tendsto (fun i => (vol (H i) : ℝ) / ((n i : ℝ) * D i)) atTop (𝓝 1)
  excess_limit : Tendsto (fun i => (excess k (H i) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0)
  badN_limit : Tendsto (fun i => ((∑ l, badN (H i) k l : ℕ) : ℝ) /
    ((n i : ℝ) * (D i : ℝ) ^ 2)) atTop (𝓝 0)
  badPairs_limit : Tendsto (fun i => ((wrongPairs (H i) k).card : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0)
  badWeight_limit : Tendsto (fun i => ((∑ p ∈ wrongPairs (H i) k, w (H i) p.1 p.2 : ℕ) : ℝ) /
    (n i : ℝ) ^ 2) atTop (𝓝 0)

namespace DegreeRefinement
variable {n D : ℕ → ℕ} {k : ℕ} {Gs H : ∀ i, SimpleGraph (Fin (n i))}

/-- Native or explicitly decidable neighborhoods may use a different `Fintype` instance. -/
theorem degree_le' (r : DegreeRefinement n k Gs H D) (i : ℕ) (v : Fin (n i))
    [Fintype ((H i).neighborSet v)] : (H i).degree v ≤ D i :=
  (degree_instance_eq (H i) v _ _).le.trans (r.degree_le i v)

/-- Finset-agnostic interface to open counts: it suffices to identify membership
in the consumer's own finset of ordered pairs. -/
theorem pair_limits_of_mem (r : DegreeRefinement n k Gs H D)
    (P : ∀ i, Finset (Fin (n i) × Fin (n i)))
    (hP : ∀ i p, p ∈ P i ↔ p.1 ≠ p.2 ∧ w (H i) p.1 p.2 ≠ k) :
    Tendsto (fun i => ((P i).card : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun i => ((∑ p ∈ P i, w (H i) p.1 p.2 : ℕ) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) := by
  have hp i : P i = wrongPairs (H i) k := Finset.ext fun p => (hP i p).trans (mem_wrongPairs _).symm
  simp_rw [hp]
  exact ⟨r.badPairs_limit, r.badWeight_limit⟩

/-- Equivalent squared scaling for applications that compare `n D²` with `n²`. -/
theorem cutoff_sq_limit (r : DegreeRefinement n k Gs H D) (hk : 0 < k) :
    Tendsto (fun i => (D i : ℝ) ^ 2 / n i) atTop (𝓝 (k : ℝ)) := by
  apply (show Tendsto _ atTop (𝓝 (k : ℝ)) by
    simpa only [one_pow, one_mul] using (r.degree_scale.pow 2).mul_const (k : ℝ)).congr
  intro i
  rw [div_pow, peakDegree_sq, mul_comm (k : ℝ), ← div_div, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

end DegreeRefinement

/-- Refine a peak sequence without taking a subsequence or assuming any maximum
degree bound. Only the two scalar input limits and divergence of the orders are needed. -/
theorem exists_refine_degree {k : ℕ} (n : ℕ → ℕ) (Gs : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hk : 0 < k)
    (hvol : Tendsto (fun i => (vol (Gs i) : ℝ) / ((n i : ℝ) * peakDegree k (n i))) atTop (𝓝 1))
    (hex : Tendsto (fun i => (excess k (Gs i) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0)) :
    ∃ (H : ∀ i, SimpleGraph (Fin (n i))) (D : ℕ → ℕ), DegreeRefinement n k Gs H D := by
  classical
  let s (i : ℕ) := peakDegree k (n i)
  have hs (i) : 0 ≤ s i := Real.sqrt_nonneg _
  obtain ⟨D, hmin, hDtop, hD1, hhigh⟩ := exists_degree_cutoff n Gs s hs (peakDegree_atTop n hn hk)
    (tendsto_degreeVariance_peak n Gs hn hk hvol hex)
  let H (i : ℕ) := trimDegree (Gs i) (D i)
  have hle (i) : H i ≤ Gs i := trimDegree_le ..
  have hHvol : Tendsto (fun i => (vol (H i) : ℝ) / ((n i : ℝ) * s i)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [mul_zero, sub_zero] using hvol.sub (hhigh.const_mul 2)) hvol
    · apply Eventually.of_forall; intro i
      have h := (Nat.cast_le (α := ℝ)).mpr (vol_le_trim_add (Gs i) (D i))
      push_cast at h
      have h' := div_le_div_of_nonneg_right h (mul_nonneg (Nat.cast_nonneg (α := ℝ) (n i)) (hs i))
      rw [add_div, mul_div_assoc] at h'
      change (vol (Gs i) : ℝ) / ((n i : ℝ) * s i) - 2 * _ ≤ _
      linarith only [h']
    · exact .of_forall fun i => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (sum_le_sum fun v _ => degree_le_of_le (v := v) (hle i)))
        (mul_nonneg (Nat.cast_nonneg _) (hs i))
  have hHvolD : Tendsto (fun i => (vol (H i) : ℝ) / ((n i : ℝ) * D i)) atTop (𝓝 1) := by
    apply (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa only [div_one] using hHvol.div hD1 one_ne_zero).congr'
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    change (vol (H i) : ℝ) / ((n i : ℝ) * s i) / ((D i : ℝ) / s i) = _
    rw [← div_div, div_div_div_cancel_right₀ (show s i ≠ 0 from (peakDegree_pos hk hi).ne'), div_div]
  have hHex : Tendsto (fun i => (excess k (H i) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (excess_le_of_le (Gs i) k (hle i))) (sq_nonneg _)) hex
  obtain ⟨hb, hc, hw⟩ := tendsto_pair_errors_peak n H hn hk hHvol hHex
  refine ⟨H, D, fun _ => rfl, hle, fun i v => trimDegree_cap (Gs i) (D i) v, hD1,
    hDtop, hHvolD, hHex, ?_, hc, hw⟩
  apply squeeze_zero' (.of_forall fun i => by positivity) _ hb
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  have hn' := (Nat.cast_pos (α := ℝ)).mpr hi
  have hns : (n i : ℝ) ≤ s i ^ 2 := by
    rw [peakDegree_sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hk)
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hn' 2)
  rw [sq (n i : ℝ)]
  exact mul_le_mul_of_nonneg_left (hns.trans (pow_le_pow_left₀ (hs i) (hmin i) 2)) hn'.le

/-- Adapter for the equivalent smooth input normalization `vol / n^(3/2) → √k`. -/
theorem peak_volume_of_rpow {k : ℕ} (n : ℕ → ℕ) (Gs : ∀ i, SimpleGraph (Fin (n i))) (hk : 0 < k)
    (hv : Tendsto (fun i => (vol (Gs i) : ℝ) / (n i : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 (√(k : ℝ)))) :
    Tendsto (fun i => (vol (Gs i) : ℝ) / ((n i : ℝ) * peakDegree k (n i))) atTop (𝓝 1) := by
  have h := hv.div_const (√(k : ℝ))
  rw [div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'] at h
  apply h.congr
  intro i
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (by positivity) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow, div_div, peakDegree, Real.sqrt_mul (Nat.cast_nonneg k)]
  ring

end Trident.Descent
