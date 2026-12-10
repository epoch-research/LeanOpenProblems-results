import Submission.HostSeq
import Submission.Regularization

/-!
# Bipartite counterexample hosts

When the extremal upper bound of exponent `1 + x` fails, regularization gives `H`-free
hosts of arbitrarily large minimum-degree score `d / n^x`, for one fixed degree ratio.
A maximum cut preserves at least half of each degree. Thus its maximum degree is still
large, and is at most a fixed multiple of every degree in the cut.
-/

namespace Erdos571

open SimpleGraph Filter Asymptotics Finset

namespace CounterHost

variable {V W : Type*}

private def crossing (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩

open scoped Classical in
/-- A spanning bipartite subgraph, with its proper coloring, retaining at least half
of every degree and hence at least half of all edges. -/
theorem exists_half_cut [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (B : SimpleGraph V) (c : V → Bool), B ≤ G ∧
      (∀ v w, B.Adj v w → c v ≠ c w) ∧ (∀ v, G.degree v ≤ 2 * B.degree v) ∧
      G.edgeFinset.card ≤ 2 * B.edgeFinset.card := by
  classical
  -- The local-flip argument for a maximum cut (as in DensifyUpper).
  let score (c : V → Bool) := Reg.cnt (Reg.wt (crossing G c)) univ univ
  obtain ⟨c, _, hm⟩ := univ.exists_max_image score univ_nonempty
  let B := crossing G c
  have half (v : V) : G.degree v ≤ 2 * B.degree v := by
    let c' := Function.update c v (!(c v))
    let B' := crossing G c'
    let A : Finset V := univ \ {v}
    have same : Reg.cnt (Reg.wt B) A A = Reg.cnt (Reg.wt B') A A := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have hnx : x ≠ v := by simpa [A] using hx
      have hny : y ≠ v := by simpa [A] using hy
      simp [B, B', Reg.wt, crossing, c', Function.update_of_ne hnx, Function.update_of_ne hny]
    have loss (J : SimpleGraph V) : Reg.cnt (Reg.wt J) univ univ - Reg.cnt (Reg.wt J) A A =
        2 * Reg.deg (Reg.wt J) univ v := by
      have h := Reg.cnt_sdiff (Reg.wt J) (Reg.wt_symm J) (singleton_subset_iff.mpr (mem_univ v))
      have hz : Reg.cnt (Reg.wt J) {v} {v} = 0 := by simp [Reg.cnt, Reg.deg, Reg.wt]
      simpa only [A, hz, sub_zero, Reg.cnt_singleton_left] using h
    have comp : Reg.deg (Reg.wt G) univ v = Reg.deg (Reg.wt B) univ v + Reg.deg (Reg.wt B') univ v := by
      unfold Reg.deg
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases hvy : y = v
      · subst y; simp [Reg.wt]
      · by_cases h : G.Adj v y <;> cases hc : c v <;> cases hy : c y <;>
          simp [B, B', Reg.wt, crossing, c', hc, hy, h, Function.update_of_ne hvy]
    have hmax : Reg.cnt (Reg.wt B') univ univ ≤ Reg.cnt (Reg.wt B) univ univ := hm c' (mem_univ _)
    have hr : (G.degree v : ℝ) ≤ 2 * (B.degree v : ℝ) := by
      rw [← Reg.deg_wt_univ G v, ← Reg.deg_wt_univ B v]
      linarith only [hmax, comp, loss B, loss B', same]
    exact_mod_cast hr
  refine ⟨B, c, fun _ _ h => h.1, fun _ _ h => h.2, half, ?_⟩
  have h := sum_le_sum (s := univ) fun v _ => half v
  rw [G.sum_degrees_eq_twice_card_edges, ← mul_sum, B.sum_degrees_eq_twice_card_edges] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

open scoped Classical in
/-- One degree ratio `K` works for all target scores `A`. The regular hosts are nonempty
and relabeled by `Fin n`; the forbidden graph needs no relabeling or decidability. -/
theorem exists_regular (H : SimpleGraph W) (x : ℝ) (hx : 0 < x)
    (hfail : ¬ (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (1 + x))) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 0 ≤ A → ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (d : ℝ),
      0 < n ∧ H.Free G ∧ A * (n : ℝ)^x < d ∧
      ∀ v, d ≤ G.degree v ∧ (G.degree v : ℝ) ≤ K * d := by
  classical
  obtain ⟨K, hK, hreg⟩ := Reg.regularize x hx
  refine ⟨K, hK, fun A hA => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 4*A*(n : ℝ)^(1+x) < (extremalNumber n H : ℝ) := by
    by_contra! h
    apply hfail
    apply IsBigO.of_bound (4*A) <| Eventually.of_forall fun n => ?_
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      using h n
  rw [← Fintype.card_fin n] at hn
  obtain ⟨G, _, hfree, hlarge⟩ := (lt_extremalNumber_iff_of_nonneg (V := Fin n) H (by positivity)).mp hn
  obtain ⟨T, hT, d, hscore, hdeg⟩ := hreg G A hA hlarge
  let J := G.induce (T : Set (Fin n))
  let e := J.overFinIso (Fintype.card_coe T)
  refine ⟨T.card, J.overFin (Fintype.card_coe T), d, card_pos.mpr hT,
    (free_congr_right e).mp (fun h => hfree (h.trans ⟨Copy.induce _ _⟩)), hscore, ?_⟩
  intro v
  obtain ⟨u, rfl⟩ := e.surjective v
  simpa only [e.degree_eq] using hdeg u

open scoped Classical in
/-- Quantitative passage from an almost-regular host to a bipartite host. `M` rounds
`2*K` up once, independently of the order, degree scale and target score. -/
private theorem bipartite_stage {n i M : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {x K d : ℝ} (hx : 0 < x) (hK : 0 < K) (hM : 2*K ≤ M)
    (hscore : 2*(i : ℝ)*(n : ℝ)^x < d)
    (hdeg : ∀ v, d ≤ G.degree v ∧ (G.degree v : ℝ) ≤ K*d) :
    ∃ (B : SimpleGraph (Fin n)) (c : Fin n → Bool), B ≤ G ∧
      (∀ v w, B.Adj v w → c v ≠ c w) ∧ n * B.maxDegree ≤ (2*M) * B.edgeFinset.card ∧
      (i : ℝ)*(n : ℝ)^x < B.maxDegree ∧ i < B.maxDegree ∧ B.maxDegree < n := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨B, c, hBG, hproper, hhalf, _⟩ := exists_half_cut G
  obtain ⟨u, hu⟩ := B.exists_maximal_degree_vertex
  have hlo (v : Fin n) : d ≤ 2 * (B.degree v : ℝ) :=
    (hdeg v).1.trans (by exact_mod_cast hhalf v)
  have hhi : (B.maxDegree : ℝ) ≤ K*d := by
    rw [hu]
    exact (Nat.cast_le.mpr (degree_le_of_le hBG)).trans (hdeg u).2
  have hpoint (v : Fin n) : B.maxDegree ≤ M * B.degree v := by
    have h : (B.maxDegree : ℝ) ≤ (M : ℝ) * B.degree v := calc
      _ ≤ K * (2 * (B.degree v : ℝ)) := hhi.trans (mul_le_mul_of_nonneg_left (hlo v) hK.le)
      _ = (2*K) * (B.degree v : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)
    exact_mod_cast h
  have hgrows : (i : ℝ) * (n : ℝ)^x < B.maxDegree := by
    rw [hu]
    linarith only [hscore, hlo u]
  refine ⟨B, c, hBG, hproper, ?_, hgrows, ?_, by simpa using B.maxDegree_lt_card_verts⟩
  · calc n * B.maxDegree = ∑ _v : Fin n, B.maxDegree := by simp
         _ ≤ ∑ v : Fin n, M * B.degree v := sum_le_sum fun v _ => hpoint v
         _ = (2*M) * B.edgeFinset.card := by rw [← mul_sum, B.sum_degrees_eq_twice_card_edges]; ring
  · have hpx := Real.one_le_rpow (show 1 ≤ (n : ℝ) by exact_mod_cast hn) hx.le
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg i) hpx).trans_lt hgrows

open scoped Classical in
/-- Pointwise form of the counter-host sequence. In particular, the density constant is
natural and fixed before choosing the stages, and all vertex types are nonempty. -/
theorem exists_all (H : SimpleGraph W) (x : ℝ) (hx : 0 < x)
    (hfail : ¬ (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (1 + x))) :
    ∃ (S : HostSeq) (C : ℕ), (∀ i, S.D i = (S.G i).maxDegree) ∧
      (∀ i, S.n i * S.D i ≤ C * (S.G i).edgeFinset.card) ∧
      (∀ i : ℕ, (i : ℝ) * (S.n i : ℝ)^x < S.D i) ∧
      (∀ i, i < S.D i) ∧ (∀ i, S.D i < S.n i) ∧ ∀ i, H.Free (S.G i) := by
  classical
  obtain ⟨K, hK, hregular⟩ := exists_regular H x hx hfail
  obtain ⟨M, hM⟩ := exists_nat_ge (2*K)
  have stages (i : ℕ) : ∃ (n : ℕ) (B : SimpleGraph (Fin n)) (c : Fin n → Bool),
      (∀ v w, B.Adj v w → c v ≠ c w) ∧ n * B.maxDegree ≤ (2*M) * B.edgeFinset.card ∧
      (i : ℝ) * (n : ℝ)^x < B.maxDegree ∧ i < B.maxDegree ∧ B.maxDegree < n ∧ H.Free B := by
    obtain ⟨n, G, d, hn, hfree, hscore, hdeg⟩ := hregular (2*(i : ℝ)) (by positivity)
    obtain ⟨B, c, hBG, hp, hd, hs, hi, hBn⟩ := bipartite_stage hn G hx hK hM hscore hdeg
    exact ⟨n, B, c, hp, hd, hs, hi, hBn, fun h => hfree (h.mono_right hBG)⟩
  choose n B c hp hd hs hi hBn hf using stages
  let S : HostSeq := { n := n, D := fun i => (B i).maxDegree, G := B, color := c, proper := hp }
  exact ⟨S, 2*M, fun _ => rfl, hd, hs, hi, hBn, hf⟩

end CounterHost

/-- Failure of the extremal upper bound gives a sequence of properly two-colored,
`H`-free hosts of unbounded order and degree, dense relative to `n * D`, with
`D` eventually dominating every fixed natural multiple of `n^x`.
Only `x > 0` is used in the construction (`CounterHost.exists_all`). -/
theorem exists_counterHost {W : Type*} (H : SimpleGraph W) (x : ℝ) (hx : 0 < x) (_hx' : x < 1)
    (hfail : ¬ (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (1 + x))) :
    ∃ S : HostSeq, S.Bounded ∧ S.Dense ∧ S.Grows x ∧
      Tendsto S.n atTop atTop ∧ Tendsto S.D atTop atTop ∧ ∀ i, H.Free (S.G i) := by
  classical
  obtain ⟨S, C, hD, hden, hscore, hlo, hhi, hfree⟩ := CounterHost.exists_all H x hx hfail
  refine ⟨S, fun i v => ?_, ⟨C, Eventually.of_forall hden⟩, ?_, ?_, ?_, hfree⟩
  · rw [hD i]
    exact (S.G i).degree_le_maxDegree v
  · intro A
    filter_upwards [eventually_ge_atTop A] with i hi
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
      (Real.rpow_nonneg (Nat.cast_nonneg (S.n i)) x)).trans (hscore i).le
  · exact tendsto_atTop_mono (fun i => ((hlo i).trans (hhi i)).le) tendsto_id
  · exact tendsto_atTop_mono (fun i => (hlo i).le) tendsto_id

end Erdos571
