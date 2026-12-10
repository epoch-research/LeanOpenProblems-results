import Submission.Ears
import Submission.LinkPlan
import Submission.Rings

/-! # Absorbing sparse edges crossing a cluster partition

The weak-ear budget is summed over bins: only diagonal bins pay for the
vertices of a cluster. The scheduler's remaining cost is the number of input
pieces divided by the batch size. The connectors are routed in the original
clusters, so every edge taken from the core is internal to a single part.
-/

open Finset SimpleGraph Filter

noncomputable section
namespace EG184
namespace WeakProof

private abbrev radius (n : ℝ) : ℕ := ⌊n ^ (0.30 : ℝ)⌋₊
private abbrev loadCap (n : ℝ) : ℕ := ⌊n ^ (0.9 : ℝ)⌋₊
private abbrev lengthCap (n : ℝ) := n ^ (0.01 : ℝ)
private abbrev allowance (n : ℝ) := n ^ (0.925 : ℝ)

/-- Absorb a fixed coefficient in a strict exponent gap, uniformly in all the graph data. -/
private lemma eventually_mul_rpow_lt (c : ℝ) {p q : ℝ} (hpq : p < q) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ p < (N : ℝ) ^ q := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (q - p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop c, eventually_ge_atTop (1 : ℕ)] with N h hN
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc
    _ < (N : ℝ) ^ (q - p) * (N : ℝ) ^ p :=
      mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hN₀ _)
    _ = _ := by rw [← Real.rpow_add hN₀, sub_add_cancel]

private lemma radius_pos {n : ℝ} (hn : 1 ≤ n) : 0 < radius n :=
  Nat.floor_pos.mpr (Real.one_le_rpow hn (by norm_num))

private lemma length_bound {n m : ℝ} (hn : 1 ≤ n) (hm : m ≤ n) :
    6 * m / (n ^ (0.9998 : ℝ) / 4) + 2 ≤ 26 * n ^ (0.0002 : ℝ) := by
  have hn₀ := zero_lt_one.trans_le hn
  have hid : n ^ (0.0002 : ℝ) * n ^ (0.9998 : ℝ) = n := by
    rw [← Real.rpow_add hn₀]; norm_num
  have h : 6 * m / (n ^ (0.9998 : ℝ) / 4) ≤ 24 * n ^ (0.0002 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hm, hid]
  linarith only [h, Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 0.0002)]

private lemma degree_budget {n : ℝ} (hn : 1 ≤ n) :
    allowance n + 2 + (loadCap n : ℝ) ≤ 4 * allowance n := by
  have hw : (loadCap n : ℝ) ≤ n ^ (0.9 : ℝ) := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn) _)
  have hwa : n ^ (0.9 : ℝ) ≤ allowance n := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hA : 1 ≤ allowance n := Real.one_le_rpow hn (by norm_num)
  linarith only [hw, hwa, hA]

/-- Traffic costs at most `2 n^0.345`; even the largest term (the degree
allowance) has exponent only `0.925`, below both safety thresholds. -/
private lemma safety_bound {n : ℝ} (hn : 1 ≤ n) {p : ℕ} (hp : (p : ℝ) ≤ n ^ (1.26 : ℝ)) :
    2 * (p : ℝ) * lengthCap n / allowance n +
      ((↑(6 * radius n) : ℝ) + (↑(2 * radius n) : ℝ) * (lengthCap n + 1)) +
      (allowance n + 2 + (loadCap n : ℝ)) ≤ 16 * allowance n := by
  have hn₀ := zero_lt_one.trans_le hn
  have hL := Real.rpow_nonneg hn₀.le (0.01 : ℝ)
  have hA := Real.rpow_pos_of_pos hn₀ (0.925 : ℝ)
  have traffic : 2 * (p : ℝ) * lengthCap n / allowance n ≤ 2 * allowance n := calc
    _ ≤ 2 * n ^ (1.26 : ℝ) * lengthCap n / allowance n := by gcongr
    _ = 2 * (n ^ (1.26 : ℝ) * lengthCap n / allowance n) := by ring
    _ = 2 * n ^ (0.345 : ℝ) := by rw [← Real.rpow_add hn₀, ← Real.rpow_sub hn₀]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by norm_num)
  have hr : (radius n : ℝ) ≤ n ^ (0.30 : ℝ) := Nat.floor_le (Real.rpow_nonneg hn₀.le _)
  have hrA : (radius n : ℝ) ≤ allowance n := hr.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  have hrL : (radius n : ℝ) * lengthCap n ≤ allowance n := calc
    _ ≤ n ^ (0.30 : ℝ) * lengthCap n := mul_le_mul_of_nonneg_right hr hL
    _ = n ^ (0.30 + 0.01 : ℝ) := (Real.rpow_add hn₀ _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  push_cast
  linarith only [traffic, hrA, hrL, degree_budget hn]

/-- `2 R` is at least the unrounded power, so rounding the radius down
still gives a batching cost at most `n^0.96`. -/
private lemma batch_bound {n : ℝ} (hn : 1 ≤ n) {p : ℕ} (hp : (p : ℝ) ≤ n ^ (1.26 : ℝ)) :
    ((p / (2 * radius n) : ℕ) : ℝ) ≤ n ^ (0.96 : ℝ) := by
  have hn₀ := zero_lt_one.trans_le hn
  have hr : 1 ≤ (radius n : ℝ) := by exact_mod_cast (radius_pos hn : 1 ≤ radius n)
  have hd : n ^ (0.30 : ℝ) ≤ ((2 * radius n : ℕ) : ℝ) := by
    have hr' : n ^ (0.30 : ℝ) < (radius n : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast
    linarith only [hr', hr]
  have hd₀ : 0 < ((2 * radius n : ℕ) : ℝ) := (Real.rpow_pos_of_pos hn₀ _).trans_le hd
  refine Nat.cast_div_le.trans ((div_le_iff₀ hd₀).mpr ?_)
  calc
    _ ≤ n ^ (1.26 : ℝ) := hp
    _ = n ^ (0.96 : ℝ) * n ^ (0.30 : ℝ) := by rw [← Real.rpow_add hn₀]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hn₀.le _)

/-- Each bin has positive budget, so its `3 D + 1` colors cost at most `4 D`.
Pay the initial singles, three times the total colors, and the batching cost. -/
private lemma cost_bound {ι : Type*} [Fintype ι] (D : ι → ℕ) {n : ℝ} (hn : 1 ≤ n) {p s : ℕ}
    (hp : (p : ℝ) ≤ n ^ (1.26 : ℝ)) (hs : (s : ℝ) ≤ 8 * n ^ (0.72 : ℝ))
    (hpos : ∀ a, 1 ≤ D a) (hD : ((∑ a, D a : ℕ) : ℝ) ≤ 5 * n) :
    ((s + 3 * (∑ a, (3 * D a + 1)) + p / (2 * radius n) : ℕ) : ℝ) ≤ 69 * n := by
  have colors : (∑ a, (3 * D a + 1)) ≤ 4 * ∑ a, D a := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun a _ => by have := hpos a; omega
  have hc : ((∑ a, (3 * D a + 1) : ℕ) : ℝ) ≤ 4 * ((∑ a, D a : ℕ) : ℝ) := by exact_mod_cast colors
  have hq := (batch_bound hn hp).trans (Real.rpow_le_self_of_one_le hn (by norm_num))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hs, Real.rpow_le_self_of_one_le hn (by norm_num : (0.72 : ℝ) ≤ 1), hq, hc, hD]

end WeakProof

open Classical WeakProof in
/-- Absorb all of `F` using only edges internal to the supplied parts. The
threshold is absolute and `69` is an absolute fitting constant. In particular,
one can take `N = Fintype.card V`; the proof needs only an upper bound on the order. -/
theorem weak_absorption.{u} :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {V : Type u} [Fintype V] [DecidableEq V] (_ : Fintype.card V ≤ N)
      (G F : SimpleGraph V) [DecidableRel G.Adj] [Fintype F.edgeSet] (P : Finpartition (univ : Finset V)),
      IsClusterPartition G P (2 * (N : ℝ) ^ (0.0001 : ℝ))
        ((N : ℝ) ^ (0.9998 : ℝ) / 8) ((N : ℝ) ^ (0.9998 : ℝ) / 4) →
      (F.edgeFinset.card : ℝ) ≤ (N : ℝ) ^ (1.26 : ℝ) →
      (∀ C ∈ P.parts, ∀ ⦃x y : V⦄, x ∈ C → y ∈ C → ¬ F.Adj x y) →
      ∃ K ≤ G, (∀ x y, K.Adj x y → ∃ C ∈ P.parts, x ∈ C ∧ y ∈ C) ∧
        (∀ x, (K.degree x : ℝ) ≤ (N : ℝ) ^ (0.94 : ℝ)) ∧ Fits (F ⊔ K) (69 * N) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_mul_rpow_lt 26 (by norm_num : (0.0002 : ℝ) < 0.01),
    eventually_mul_rpow_lt 4 (by norm_num : (0.925 : ℝ) < 0.94),
    eventually_mul_rpow_lt 128 (by norm_num : (0.925 : ℝ) < 0.9998)] with N hN hlength hdegree hsafety
  intro V _ d
  -- RingPlan uses the classical equality instance in the type of its partition.
  cases Subsingleton.elim (Classical.typeDecidableEq V) d
  intro hV G F _ _ P hP hE hout
  let n : ℝ := N
  have hn : 1 ≤ n := Nat.one_le_cast.mpr hN
  have hn₀ := zero_lt_one.trans_le hn
  have hW : F.support ⊆ ((univ : Finset V) : Set V) := by simp
  have hsize : ((univ : Finset V).card : ℝ) ≤ n := by rw [card_univ]; exact Nat.cast_le.mpr hV
  have ledger := Ears.Weak.powerBounds F P hW hn hsize hE hP.card_le
  let H := Ears.Weak.powerHigh F n
  let S := Ears.Weak.family F P H
  let D := Ears.Weak.powerBudget P n
  let p := Fintype.card (Ears.Weak.Label F P H)
  have hp : (p : ℝ) ≤ n ^ (1.26 : ℝ) := by
    have hc : p ≤ F.edgeFinset.card := (Nat.le_add_right ..).trans ledger.pieces_le
    exact (Nat.cast_le.mpr hc).trans hE
  obtain ⟨T, hT⟩ := (Ears.Weak.bins F P H hW).schedule D (radius n) (radius_pos hn)
    S.nontriv S.short S.disjoint ledger.hD

  have hload (x : V) : T.load x ≤ loadCap n := (hT.load_le x).trans (Nat.le_floor (ledger.endpoints_le x))
  have hL (C : Finset V) (_ : C ∈ P.parts) : 6 * (C.card : ℝ) / (n ^ (0.9998 : ℝ) / 4) + 2 ≤ lengthCap n :=
    (length_bound hn (Nat.cast_le.mpr ((card_le_univ C).trans hV))).trans hlength.le
  have hδ : 0 < n ^ (0.9998 : ℝ) / 4 := by positivity
  have hA : 0 < allowance n := Real.rpow_pos_of_pos hn₀ _
  change 128 * allowance n < n ^ (0.9998 : ℝ) at hsafety
  have hs := (safety_bound hn hp).trans_lt (show 16 * allowance n < n ^ (0.9998 : ℝ) / 8 by
    linarith only [hsafety])
  obtain ⟨J⟩ := T.exists_linkage hP hout hδ hL hA hT.labels_le hload hT.size_le hT.vertices_le
    hs (by linarith only [hs])

  refine ⟨J.K, J.le_core, ?_, ?_, fits_mono (T.fits J.q J.isPath J.disjointF J.pairwise J.avoid J.separate) ?_⟩
  · intro x y hxy
    obtain ⟨a, ha⟩ := iSup_adj.mp hxy
    exact ⟨T.cluster a.1 a.2, T.member a.1 a.2,
      J.inside a x ((J.q a).mem_support_of_adj_toSubgraph ha),
      J.inside a y ((J.q a).mem_support_of_adj_toSubgraph ha.symm)⟩
  · exact fun x => (J.degree_le x).trans ((degree_budget hn).trans hdegree.le)
  · have hd : 1 ≤ loadCap n := Nat.floor_pos.mpr (Real.one_le_rpow hn (by norm_num))
    have hpos (a : Ears.Bin P) : 1 ≤ D a := hd.trans (Nat.le_add_right ..)
    have hc := cost_bound D hn hp ledger.singles_le hpos ledger.sumD_le
    simpa only [Nat.cast_add] using (Nat.cast_le.mpr hT.cost_le_uniform).trans hc

end EG184
