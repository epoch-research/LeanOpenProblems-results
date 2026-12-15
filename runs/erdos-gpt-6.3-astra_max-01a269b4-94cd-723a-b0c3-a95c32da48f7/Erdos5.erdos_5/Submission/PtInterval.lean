import Submission.AvZero

/-! # From approximations at finitely many sites to an interval of gap limits -/

open Filter Real
open scoped Topology

namespace Erdos5

/-- If an open set contains arbitrarily small positive numbers, it contains
arbitrarily many sites near zero together with all their pairwise distances. -/
private theorem sites_in_open {V : Set ℝ} (hV : IsOpen V)
    (hsmall : ∀ r : ℝ, 0 < r → ∃ x : ℝ, 0 < x ∧ x < r ∧ x ∈ V)
    {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∃ u : Fin k → ℝ, (∀ i, (0 < u i ∧ u i < d) ∧ u i ∈ V) ∧
      ∀ i j, i ≠ j → |u i - u j| ∈ V := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨u, hu, hdiff⟩ := ih
    have hev : ∀ᶠ x : ℝ in 𝓝 0, ∀ i, |u i - x| ∈ V := by
      refine eventually_all.mpr fun i => ?_
      have ht : Continuous (fun x : ℝ => |u i - x|) := by fun_prop
      exact ht.tendsto 0 (hV.mem_nhds (by simpa [abs_of_pos (hu i).1.1] using (hu i).2))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨x, hx, hxr, hxV⟩ := hsmall (min r d) (lt_min hr hd)
    obtain ⟨hxr, hxd⟩ := lt_min_iff.mp hxr
    have hdif := hr' (y := x) (by simpa [Real.dist_eq, abs_of_pos hx] using hxr)
    refine ⟨Fin.cons x u, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro (And.intro hx hxd) hxV
      | succ i => simpa using hu i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun h => (h rfl).elim
      · rename_i j
        intro _
        simpa [abs_sub_comm x] using hdif j
      · rename_i i
        intro _
        simpa using hdif i
      · rename_i i j
        simpa using hdiff i j

/-- On `X / B < p ≤ X` we may replace the reference logarithm by that of
the prime index, for any fixed positive `B`. -/
private theorem cluster_of_site_approx {B : ℕ} (hb : 1 ≤ B) {C : ℝ} {X p q : ℕ → ℕ}
    (hp : Tendsto p atTop atTop) (hl : ∀ i, X i / B < p i) (hu : ∀ i, p i ≤ X i)
    (hc : ∀ i, Consecutive (p i) (q i))
    (hg : Tendsto (fun i => ((q i : ℝ) - p i) / log (X i)) atTop (𝓝 C)) :
    MapClusterPt C atTop (fun n : ℕ => (primeGap n : ℝ) / log n) := by
  have hp1 (i : ℕ) : (1 : ℝ) < p i := by exact_mod_cast (hc i).1.one_lt
  have hlog : Tendsto (fun i => log (p i)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hzero : Tendsto (fun i => log B / log (p i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hupper : Tendsto (fun i => 1 + log B / log (p i)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := 1)).add hzero
  have hratio : Tendsto (fun i => log (X i) / log (p i)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro i
      exact (one_le_div (log_pos (hp1 i))).mpr
        (log_le_log (zero_lt_one.trans (hp1 i)) (by exact_mod_cast hu i))
    · intro i
      have hi : (X i : ℝ) ≤ (p i : ℝ) * B := by
        exact_mod_cast ((Nat.div_lt_iff_lt_mul hb).mp (hl i)).le
      have hx : (0 : ℝ) < X i := (zero_lt_one.trans (hp1 i)).trans_le (by exact_mod_cast hu i)
      have ht := log_le_log hx hi
      rw [log_mul (zero_lt_one.trans (hp1 i)).ne' (by positivity)] at ht
      simpa only [add_div, div_self (log_pos (hp1 i)).ne'] using
        div_le_div_of_nonneg_right ht (log_pos (hp1 i)).le
  have ht := (hg.mul hratio).div (log_index_ratio.comp hp) one_ne_zero
  rw [mul_one, div_one] at ht
  refine MapClusterPt.of_comp (Nat.tendsto_primeCounting'.comp hp) ?_
  apply Filter.Tendsto.mapClusterPt
  refine ht.congr fun i => ?_
  have hx : (1 : ℝ) < X i := (hp1 i).trans_le (by exact_mod_cast hu i)
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [(hc i).gap, div_mul_div_cancel₀ (log_pos hx).ne',
    div_div_div_cancel_right₀ (log_pos (hp1 i)).ne']

theorem interval_of_sites {k B : ℕ} (hb : 1 ≤ B) {d : ℝ} (hd : 0 < d)
    (h : ∀ u : Fin k → ℝ, Function.Injective u → (∀ i, 0 < u i ∧ u i < d) →
      ∀ ε : ℝ, 0 < ε → ∀ Y : ℕ, ∃ X p q : ℕ, Y ≤ X ∧ X / B < p ∧ p ≤ X ∧ Consecutive p q ∧
        ∃ i j : Fin k, i ≠ j ∧ abs (((q:ℝ)-p) / log X - |u i - u j|) < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c → ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => (primeGap (n i):ℝ) / log (n i)) atTop (𝓝 C) := by
  let f := fun n : ℕ => (primeGap n : ℝ) / log n
  let S := {C : ℝ | MapClusterPt C atTop f}
  have hs : IsClosed S := isClosed_setOfPred_clusterPt (f := map f atTop)
  have hz : 0 ∈ S := by
    obtain ⟨n, hn, ht⟩ := zero_gap_limit
    exact MapClusterPt.of_comp hn.tendsto_atTop ht.mapClusterPt
  by_contra hno
  have holes : ∀ r : ℝ, 0 < r → ∃ x : ℝ, 0 < x ∧ x < r ∧ x ∈ Sᶜ := by
    intro r hr
    by_contra hnone
    apply hno
    refine ⟨r / 2, half_pos hr, fun C hC hCr => ?_⟩
    have hmem : MapClusterPt C atTop f := by
      rcases eq_or_lt_of_le hC with rfl | hpos
      · exact hz
      · by_contra hbad
        exact hnone ⟨C, hpos, hCr.trans_lt (half_lt_self hr), hbad⟩
    exact hmem.tendsto_subseq
  obtain ⟨u, hu, hdiff⟩ := sites_in_open hs.isOpen_compl holes hd k
  have hinj : Function.Injective u := by
    intro i j he
    by_contra hij
    exact hdiff i j hij (by simpa [he] using hz)
  -- With errors tending to zero, one fixed pair of sites recurs arbitrarily late.
  have hf : ∃ᶠ m : ℕ in atTop, ∃ i j : Fin k, i ≠ j ∧ ∃ X p q : ℕ,
      m ≤ p ∧ X / B < p ∧ p ≤ X ∧ Consecutive p q ∧
        abs (((q : ℝ) - p) / log X - |u i - u j|) < 1 / ((m : ℝ) + 1) := by
    apply Eventually.frequently
    filter_upwards with m
    obtain ⟨X, p, q, hX, hl, hu', hc, i, j, hij, ha⟩ :=
      h u hinj (fun i => (hu i).1) (1 / ((m : ℝ) + 1)) (by positivity) (m * B)
    exact ⟨i, j, hij, X, p, q, ((Nat.le_div_iff_mul_le hb).mpr hX).trans hl.le, hl, hu', hc, ha⟩
  obtain ⟨i, hi⟩ := frequently_exists.mp hf
  obtain ⟨j, hj⟩ := frequently_exists.mp hi
  choose m hm hij X p q hp hl hu' hc ha using frequently_atTop.mp hj
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hp' : Tendsto p atTop atTop := tendsto_atTop_mono hp hm'
  apply hdiff i j (hij 0)
  refine cluster_of_site_approx hb hp' hl hu' hc ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm') (fun _ => dist_nonneg) ?_
  intro t
  simpa only [Real.dist_eq, Function.comp_apply] using (ha t).le

end Erdos5
