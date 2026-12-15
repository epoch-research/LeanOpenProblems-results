import Submission.PoolLists
import Submission.PoolHitting
import Submission.PoolSeeds
import Submission.PoolDecay

/-!
# Reservoir preparation in a cut-dense partition

The seeds preserve heavy bridges. A separate hitting-set phase only adds
vertices: it ensures every local neighbor list and every earlier-neighbor
list still has many choices in each pool. The hypotheses are numerical and
parametric, so the construction does not require real-power estimates.

For the intended scales, `p = n^(-.02)` retains `1/4` times `n^1.085`
bridges per heavy pair of size at least `n^1.125`. The logarithmic budgets
in `PoolDecay` give rank depth `O(n^.003 log n)` for `d` of order
`n^(-.003)`, and `O(n^.005 log n)` choices per hitting pass when the
residual lists have size of order `n^.995`. Thus taking `r` of order
`n^.96` costs `O(n^.965 log n)` added vertices.
-/

namespace Erdos184.Pool

open CutDense

variable {V I : Type*}

/-- The two kinds of local routing lists, restricted to `W`. For an earlier
list the target `y` specifies the core and the ranking. -/
structure LocalHits (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (W : Finset V) (rank : V → V → ℕ) (r : ℕ) : Prop where
  neighbors : ∀ v ∈ s, r ≤ degreeIn G (core W cluster (cluster v)) v
  earlier : ∀ y ∈ s, ∀ v ∈ core s cluster (cluster y), 0 < rank y v →
    r ≤ (earlierNeighbors G (core W cluster (cluster y)) (rank y) v).card

open scoped Classical in
private noncomputable def localIndices (s : Finset V) (cluster : V → I)
    (rank : V → V → ℕ) : Finset (V ⊕ (V × V)) :=
  s.disjSum ((s ×ˢ s).filter (fun yv ↦ cluster yv.2 = cluster yv.1 ∧ 0 < rank yv.1 yv.2))

@[simp] private theorem inl_mem_localIndices {s : Finset V} {cluster : V → I}
    {rank : V → V → ℕ} {v : V} : Sum.inl v ∈ localIndices s cluster rank ↔ v ∈ s := by
  simp [localIndices]

@[simp] private theorem inr_mem_localIndices {s : Finset V} {cluster : V → I}
    {rank : V → V → ℕ} {y v : V} : Sum.inr (y, v) ∈ localIndices s cluster rank ↔
      y ∈ s ∧ v ∈ core s cluster (cluster y) ∧ 0 < rank y v := by
  simp [localIndices, and_assoc]

private theorem card_localIndices_le (s : Finset V) (cluster : V → I) (rank : V → V → ℕ) :
    (localIndices s cluster rank).card ≤ s.card + s.card ^ 2 := by
  classical
  rw [localIndices, Finset.card_disjSum, pow_two, ← Finset.card_product]
  exact Nat.add_le_add_left (Finset.card_filter_le _ _) _

private noncomputable def localList (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (rank : V → V → ℕ) : V ⊕ (V × V) → Finset V
  | .inl v => neighbors G (core s cluster (cluster v)) v
  | .inr (y, v) => earlierNeighbors G (core s cluster (cluster y)) (rank y) v

/-- Starting from two disjoint seeds, top up both pools using only the
fixed local lists. There are at most `|s| + |s|²` lists in total. -/
theorem exists_local_topups [DecidableEq V] {G : SimpleGraph V} {s A B : Finset V} {cluster : V → I}
    {rank : V → V → ℕ} {m : ℕ} (hlists : LocalHits G s cluster s rank m)
    (hA : A ⊆ s) (hB : B ⊆ s) (hAB : Disjoint A B)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {r t m' : ℕ} (hm' : 0 < m')
    (hdens : q * (s.card : ℝ) ≤ (m' : ℝ))
    (hdecay : (1 - q) ^ t * ((s.card : ℝ) + (s.card : ℝ)^2) < 1)
    (hroom : A.card + B.card + 2 * (r * t) + m' ≤ m) :
    ∃ W₀ W₁ : Finset V, A ⊆ W₀ ∧ B ⊆ W₁ ∧ W₀ ⊆ s ∧ W₁ ⊆ s ∧ Disjoint W₀ W₁ ∧
      W₀.card + W₁.card ≤ A.card + B.card + 2 * (r * t) ∧
      LocalHits G s cluster W₀ rank r ∧ LocalHits G s cluster W₁ rank r := by
  let J := localIndices s cluster rank
  let L := localList G s cluster rank
  have hL (j : V ⊕ (V × V)) (_ : j ∈ J) : L j ⊆ s := by
    rcases j with v | ⟨y, v⟩
    · exact (neighbors_subset _ _ _).trans (core_subset _ _ _)
    · exact (earlierNeighbors_subset _ _ _ _).trans (core_subset _ _ _)
  have hmin (j : V ⊕ (V × V)) (hj : j ∈ J) : m ≤ (L j).card := by
    rcases j with v | ⟨y, v⟩
    · simpa only [L, localList, card_neighbors] using hlists.neighbors v (inl_mem_localIndices.mp hj)
    · obtain ⟨hy, hv, hr⟩ := inr_mem_localIndices.mp hj
      exact hlists.earlier y hy v hv hr
  have hJ : (J.card : ℝ) ≤ (s.card : ℝ) + (s.card : ℝ)^2 := by
    exact_mod_cast card_localIndices_le s cluster rank
  have hdecay' := (mul_le_mul_of_nonneg_left hJ (pow_nonneg (sub_nonneg.mpr hq') t)).trans_lt hdecay
  obtain ⟨W₀, W₁, hAW, hBW, hW₀, hW₁, hdisj, hsize, hhit⟩ :=
    exists_disjoint_topups hA hB hAB J L hq hq' hm' hL hdens hdecay'
      (fun j hj ↦ hroom.trans (hmin j hj))
  have hcert (W : Finset V) (hW : W ⊆ s) (hh : ∀ j ∈ J, r ≤ (L j ∩ W).card) :
      LocalHits G s cluster W rank r := by
    refine ⟨fun v hv ↦ ?_, fun y hy v hv hr ↦ ?_⟩
    · have h := hh (Sum.inl v) (inl_mem_localIndices.mpr hv)
      simpa only [L, localList, neighbors_inter_core hW, card_neighbors] using h
    · have h := hh (Sum.inr (y, v)) (inr_mem_localIndices.mpr ⟨hy, hv, hr⟩)
      simpa only [L, localList, earlierNeighbors_inter_core hW] using h
  exact ⟨W₀, W₁, hAW, hBW, hW₀, hW₁, hdisj, hsize,
    hcert W₀ hW₀ (fun j hj ↦ (hhit j hj).1), hcert W₁ hW₁ (fun j hj ↦ (hhit j hj).2)⟩

/-- The standard heavy-pair relation for an edge threshold `E`. -/
def Heavy (G : SimpleGraph V) (s : Finset V) (cluster : V → I) (E : ℝ) (i j : I) : Prop :=
  i ≠ j ∧ E ≤ (crossEdges G (core s cluster i) (core s cluster j) : ℝ)

theorem Heavy.symm {G : SimpleGraph V} {s : Finset V} {cluster : V → I} {E : ℝ} {i j : I}
    (h : Heavy G s cluster E i j) : Heavy G s cluster E j i :=
  ⟨h.1.symm, by rw [crossEdges_comm]; exact h.2⟩

@[simp] theorem not_heavy_self (G : SimpleGraph V) (s : Finset V) (cluster : V → I) (E : ℝ) (i : I) :
    ¬Heavy G s cluster E i i := fun h ↦ h.1 rfl

/-- All reservoir preparation data: the pool sizes, the rankings for every
target, local list hits in each pool, and preserved heavy-pair bridges. -/
structure IsPrepared (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (K : Finset I) (heavy : I → I → Prop) (W₀ W₁ : Finset V) (rank : V → V → ℕ)
    (p : ℝ) (m D r t : ℕ) : Prop where
  left_subset : W₀ ⊆ s
  right_subset : W₁ ⊆ s
  disjoint : Disjoint W₀ W₁
  size : (W₀.card : ℝ) + (W₁.card : ℝ) ≤ 3 * p * (s.card : ℝ) + 2 * (r : ℝ) * (t : ℝ)
  ranks : ∀ y ∈ s, IsRanked G (core s cluster (cluster y)) y (rank y) m D
  left_hits : LocalHits G s cluster W₀ rank r
  right_hits : LocalHits G s cluster W₁ rank r
  bridges : ∀ i ∈ K, ∀ j ∈ K, heavy i j →
    (p / 2)^2 * (crossEdges G (core s cluster i) (core s cluster j) : ℝ) ≤
      (crossEdges G (core W₀ cluster i) (core W₀ cluster j) : ℝ) ∧
    (p / 2)^2 * (crossEdges G (core s cluster i) (core s cluster j) : ℝ) ≤
      (crossEdges G (core W₁ cluster i) (core W₁ cluster j) : ℝ)

/-- Deterministically prepare both reservoirs. `C, E, δ, d` bound the core
size, heavy edge count, internal minimum degree, and cut density respectively.
`m` bounds the original lists, `m'` is the room left during top-up, `q` is
its density lower bound, and `r` is the requested number of hits per list. -/
theorem exists_prepared_pools [DecidableEq V] (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (K : Finset I) (heavy : I → I → Prop)
    (hsym : ∀ ⦃i j⦄, heavy i j → heavy j i) (hirr : ∀ i, ¬heavy i i)
    (hcover : ∀ v ∈ s, cluster v ∈ K)
    {p C E δ d q : ℝ} {m D r t m' : ℕ}
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hC : 0 < C) (hE : 0 < E)
    (hsize : ∀ i ∈ K, C ≤ ((core s cluster i).card : ℝ))
    (hheavy : ∀ i ∈ K, ∀ j ∈ K, heavy i j → E ≤ (crossEdges G (core s cluster i) (core s cluster j) : ℝ))
    (hcap : 8 * (1 / C + 2 * (K.card : ℝ) * ((s.card : ℝ) / ((p / 2) * E))) ≤ p)
    (hd : 0 ≤ d) (hd' : d ≤ 2) (hδ : 0 < δ)
    (hdense : ∀ i ∈ K, IsCutDense G d (core s cluster i))
    (hdeg : ∀ v ∈ s, δ ≤ (degreeIn G (core s cluster (cluster v)) v : ℝ))
    (hm : (m : ℝ) ≤ d / 2 * δ) (hdepth : (1 - d / 2) ^ D * (s.card : ℝ) < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hm' : 0 < m') (hdens : q * (s.card : ℝ) ≤ (m' : ℝ))
    (hdecay : (1 - q) ^ t * ((s.card : ℝ) + (s.card : ℝ)^2) < 1)
    (hroom : 3 * p * (s.card : ℝ) + 2 * (r : ℝ) * (t : ℝ) + (m' : ℝ) ≤ (m : ℝ)) :
    ∃ W₀ W₁ : Finset V, ∃ rank : V → V → ℕ, IsPrepared G s cluster K heavy W₀ W₁ rank p m D r t := by
  obtain ⟨A, B, hA, hB, hAB, hseedSize, hbridges⟩ :=
    exists_bridge_seeds G s cluster K heavy hsym hirr hp hp' hC hE hsize hheavy hcap
  obtain ⟨rank, hrank⟩ := exists_core_ranks G s cluster hd hd' hδ
    (fun v hv ↦ hdense (cluster v) (hcover v hv)) hdeg hm hdepth
  have hlist : LocalHits G s cluster s rank m := by
    refine ⟨fun v hv ↦ ?_, fun y hy ↦ (hrank y hy).earlier⟩
    have h : (m : ℝ) ≤ (degreeIn G (core s cluster (cluster v)) v : ℝ) :=
      hm.trans ((mul_le_of_le_one_left hδ.le (by linarith only [hd'])).trans (hdeg v hv))
    exact_mod_cast h
  have hroom' : A.card + B.card + 2 * (r * t) + m' ≤ m := by
    have h : (A.card : ℝ) + (B.card : ℝ) + 2 * ((r : ℝ) * (t : ℝ)) + (m' : ℝ) ≤ (m : ℝ) := by
      linarith only [hseedSize, hroom]
    exact_mod_cast h
  obtain ⟨W₀, W₁, hAW, hBW, hW₀, hW₁, hdisj, hsz, hh₀, hh₁⟩ :=
    exists_local_topups hlist hA hB hAB hq hq' hm' hdens hdecay hroom'
  have hsz' : (W₀.card : ℝ) + (W₁.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) + 2 * ((r : ℝ) * (t : ℝ)) := by
    exact_mod_cast hsz
  refine ⟨W₀, W₁, rank, ⟨hW₀, hW₁, hdisj, ?_, hrank, hh₀, hh₁, fun i hi j hj hh ↦ ?_⟩⟩
  · linarith only [hsz', hseedSize]
  · obtain ⟨h₀, h₁⟩ := hbridges i hi j hj hh
    exact ⟨h₀.trans (by exact_mod_cast crossEdges_mono G (core_mono hAW cluster i) (core_mono hAW cluster j)),
      h₁.trans (by exact_mod_cast crossEdges_mono G (core_mono hBW cluster i) (core_mono hBW cluster j))⟩

end Erdos184.Pool
