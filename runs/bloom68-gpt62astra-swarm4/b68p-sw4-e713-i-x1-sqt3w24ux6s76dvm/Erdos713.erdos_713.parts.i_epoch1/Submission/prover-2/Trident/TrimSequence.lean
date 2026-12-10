import Submission.Trident.TrimDegree
import Submission.Trident.Place

/-!
# From fixed degree thresholds to negligible editing on arbitrary sequences

`BoundedExcess` quantifies over each *fixed* positive integer `K`. No uniform rate
in `K` is assumed. In `trim_sequence` the actual threshold is chosen sufficiently slowly
and tends to infinity, for arbitrary vertex counts `N i → ∞` (not necessarily monotone).
-/

namespace Trident.Trim
open SimpleGraph Filter
open scoped Topology

variable {W : Type*}

open Classical in
/-- Sequence interface to the bounded-degree placement theorem. -/
def BoundedExcess (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ (K : ℕ), 0 < K → ∀ (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i))),
    Tendsto N atTop atTop → (∀ i, H.Free (G i)) →
    (∀ i v, ((G i).degree v : ℝ) ≤ K * Real.sqrt (N i)) →
    Tendsto (fun i => excessRatio k (G i)) atTop (𝓝 0)

/-- The existing finite A/B theorem supplies precisely the fixed-`K` hypothesis. -/
theorem boundedExcess_of_capped {r b p k : ℕ} (T : Fan r b p) (hc : T.Capped k) :
    BoundedExcess T.graph k := by
  classical
  intro K hK N G hN hg hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P,hP⟩ := exists_nat_gt ε⁻¹
  have hp : 0 < P := by exact_mod_cast (inv_pos.mpr hε).trans hP
  filter_upwards [hN.eventually_ge_atTop (Reserve.excessOrder k r P K (Place.budget T)),
    hN.eventually_ge_atTop 1] with i hi hn
  let n := N i
  let D := ⌊(K:ℝ)*Real.sqrt n⌋₊
  have hD : (D:ℝ)^2 ≤ K^2 * (n:ℝ) := calc
    _ ≤ ((K:ℝ)*Real.sqrt n)^2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcap : D^2 ≤ K^2 * Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact_mod_cast hD
  have he : P * excess k (G i) < n^2 := by
    apply lt_of_not_ge
    intro hh
    apply hg i
    apply Place.contains_of_excess T (G i) hc P K D hp hK (fun v => Nat.le_floor (hd i v)) hcap
    · simpa only [Fintype.card_fin] using hi
    · simpa only [Fintype.card_fin] using hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (excessRatio_nonneg ..),excessRatio,Fintype.card_fin]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by change 1 ≤ n at hn; omega)
  have hp' : 0 < (P:ℝ) := Nat.cast_pos.mpr hp
  calc
    (excess k (G i):ℝ) / (n:ℝ)^2 < 1/P := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hn') hp', one_mul, mul_comm]
      exact_mod_cast he
    _ < ε := (div_lt_iff₀ hp').mpr (by simpa [mul_comm] using (inv_lt_iff_one_lt_mul₀ hε).mp hP)

/-- A diagonal scale for a family of eventually true statements. There is no rate hypothesis
on the individual statements and no monotonicity assumption on their thresholds. -/
theorem slow_index (P : ℕ → ℕ → Prop) (h : ∀ j, ∀ᶠ i in atTop, P j i) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ ∀ᶠ i in atTop, P (s i) i := by
  classical
  let s i := Nat.findGreatest (fun j => P j i) i
  refine ⟨s,tendsto_atTop.mpr (fun j => ?_),?_⟩
  · filter_upwards [eventually_ge_atTop j,h j] with i hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (P := fun j => P j i) (Nat.zero_le i) hi

private theorem tendsto_inv_stage (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun i => ((s i:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    (tendsto_natCast_atTop_atTop.comp hs)

/-- Generic bridge. Each output graph is obtained by *isolating original vertices*, and
has the same labeled vertex type. Both normalized errors tend to zero along the full input
sequence, rather than merely along a subsequence. -/
theorem trim_sequence {H : SimpleGraph W} {k : ℕ} (htail : TailControl H)
    (hb : BoundedExcess H k) (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i)))
    (hN : Tendsto N atTop atTop) (hg : ∀ i, H.Free (G i)) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      Tendsto (fun i => lossRatio (G i) (degreeTrim (G i) (K i))) atTop (𝓝 0) ∧
      Tendsto (fun i => excessRatio k (degreeTrim (G i) (K i))) atTop (𝓝 0) := by
  classical
  choose L hL hcost using htail
  let G' j i := degreeTrim (G i) (L j)
  have hlim (j : ℕ) : Tendsto (fun i => excessRatio k (G' j i)) atTop (𝓝 0) :=
    hb (L j) (by have := hL j; omega) N (G' j) hN (fun i => free_degreeTrim _ _ (hg i) _)
      (fun i v => by simpa only [Fintype.card_fin] using degreeTrim_bound (G i) (L j) v)
  obtain ⟨s,hs,he⟩ := slow_index (fun j i => excessRatio k (G' j i) < ((j:ℝ)+1)⁻¹)
    (fun j => (hlim j).eventually_lt_const (by positivity))
  refine ⟨fun i => L (s i),tendsto_atTop_mono (fun i => (Nat.le_succ _).trans (hL (s i))) hs,?_,?_⟩
  · exact squeeze_zero' (.of_forall fun i => lossRatio_nonneg ..)
      (.of_forall fun i => hcost (s i) (N i) (G i) (hg i)) (tendsto_inv_stage _ hs)
  · exact squeeze_zero' (.of_forall fun i => excessRatio_nonneg ..) (he.mono fun _ h => h.le)
      (tendsto_inv_stage _ hs)

/-- The unrestricted trimming theorem for any capped fan. -/
theorem fan_trim_sequence {r b p k : ℕ} (T : Fan r b p) (hc : T.Capped k)
    (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i)))
    (hN : Tendsto N atTop atTop) (hg : ∀ i, T.graph.Free (G i)) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      Tendsto (fun i => lossRatio (G i) (degreeTrim (G i) (K i))) atTop (𝓝 0) ∧
      Tendsto (fun i => excessRatio k (degreeTrim (G i) (K i))) atTop (𝓝 0) :=
  trim_sequence (fan_tailControl T) (boundedExcess_of_capped T hc) N G hN hg

end Trident.Trim
