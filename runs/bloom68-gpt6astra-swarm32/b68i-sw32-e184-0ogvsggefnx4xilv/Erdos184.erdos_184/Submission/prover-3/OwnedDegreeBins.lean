import Submission.OwnedSpokeScales

/-!
# Original-degree bins for owned reservoirs

For any natural-valued function on a finite vertex type, assign each vertex to
the first doubly-exponential degree bound containing its value. The resulting
finite bins are disjoint, have the exact required upper and strict lower bounds,
and their six-bin comparable windows have total support at most six times the
number of vertices. No graph decomposition hypothesis is used.
-/

namespace OwnedDegreeBins

open OwnedSpokeScales

lemma degreeBound_monotone : Monotone degreeBound := by
  intro i j hij
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  omega

lemma exists_degreeBound (d : ℕ) : ∃ j, d ≤ degreeBound j := by
  refine ⟨d, ?_⟩
  have h : d ≤ exponent d := by
    have h' : d + 20 < 2 ^ (d + 20) := Nat.lt_two_pow_self
    change d ≤ 2 ^ (d + 20)
    omega
  exact (Nat.lt_two_pow_self (n := d)).le.trans
    (Nat.pow_le_pow_right (by decide) h)

/-- The unique first degree bin containing `d`. -/
noncomputable def rank (d : ℕ) : ℕ := Nat.find (exists_degreeBound d)

lemma le_degreeBound_rank (d : ℕ) : d ≤ degreeBound (rank d) :=
  Nat.find_spec (exists_degreeBound d)

lemma rank_le_iff (d j : ℕ) : rank d ≤ j ↔ d ≤ degreeBound j := by
  constructor
  · intro h
    exact (le_degreeBound_rank d).trans (degreeBound_monotone h)
  · exact Nat.find_min' (exists_degreeBound d)

lemma rank_eq_zero_iff (d : ℕ) : rank d = 0 ↔ d ≤ degreeBound 0 := by
  rw [← Nat.le_zero, rank_le_iff]

lemma previous_bound_lt {d : ℕ} (h : 0 < rank d) : degreeBound (rank d - 1) < d := by
  have hn := Nat.find_min (exists_degreeBound d) (show rank d - 1 < rank d by omega)
  exact Nat.lt_of_not_ge hn

lemma rank_eq_succ_bounds {d j : ℕ} (h : rank d = j + 1) :
    degreeBound j < d ∧ d ≤ degreeBound (j + 1) := by
  have hp : 0 < rank d := by omega
  have hl := previous_bound_lt hp
  have hu := le_degreeBound_rank d
  simpa only [h, Nat.add_sub_cancel] using And.intro hl hu

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- All vertices in one original-degree bin. -/
noncomputable def vertices (d : V → ℕ) (j : ℕ) : Finset V :=
  Finset.univ.filter (fun v => rank (d v) = j)

/-- Exactly the finitely many nonempty bins. -/
noncomputable def indices (d : V → ℕ) : Finset ℕ :=
  Finset.univ.image (fun v => rank (d v))

/-- The positive nonempty bins; bin zero is handled by singleton edges. -/
noncomputable def positiveIndices (d : V → ℕ) : Finset ℕ :=
  (indices d).filter (fun j => 0 < j)

omit [DecidableEq V] in
@[simp] lemma mem_vertices (d : V → ℕ) (j : ℕ) (v : V) :
    v ∈ vertices d j ↔ rank (d v) = j := by simp [vertices]

omit [DecidableEq V] in
@[simp] lemma mem_indices (d : V → ℕ) (j : ℕ) :
    j ∈ indices d ↔ ∃ v, rank (d v) = j := by simp [indices]

omit [DecidableEq V] in
@[simp] lemma mem_positiveIndices (d : V → ℕ) (j : ℕ) :
    j ∈ positiveIndices d ↔ j ∈ indices d ∧ 0 < j := by simp [positiveIndices]

omit [DecidableEq V] in
lemma vertices_disjoint (d : V → ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (vertices d i) (vertices d j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact hij ((mem_vertices d i v).mp hi |>.symm.trans ((mem_vertices d j v).mp hj))

omit [DecidableEq V] in
lemma vertices_upper (d : V → ℕ) {j : ℕ} {v : V} (hv : v ∈ vertices d j) :
    d v ≤ degreeBound j := by
  simpa only [(mem_vertices d j v).mp hv] using le_degreeBound_rank (d v)

omit [DecidableEq V] in
lemma vertices_lower (d : V → ℕ) {j : ℕ} {v : V}
    (hj : 0 < j) (hv : v ∈ vertices d j) : degreeBound (j - 1) < d v := by
  have he := (mem_vertices d j v).mp hv
  have hp : 0 < rank (d v) := by omega
  simpa only [he] using previous_bound_lt hp

lemma biUnion_indices_vertices (d : V → ℕ) :
    (indices d).biUnion (vertices d) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, mem_vertices, Finset.mem_univ, iff_true]
  exact ⟨rank (d v), (mem_indices d _).mpr ⟨v, rfl⟩, rfl⟩

lemma sum_card_vertices (d : V → ℕ) :
    ∑ j ∈ indices d, (vertices d j).card = Fintype.card V := by
  have hd : ((indices d : Finset ℕ) : Set ℕ).PairwiseDisjoint (vertices d) := by
    intro i _ j _ hij
    exact vertices_disjoint d hij
  rw [← Finset.card_biUnion hd, biUnion_indices_vertices]
  exact Finset.card_univ

omit [DecidableEq V] in
lemma sum_card_vertices_le (d : V → ℕ) (I : Finset ℕ) :
    ∑ j ∈ I, (vertices d j).card ≤ Fintype.card V := by
  unfold vertices
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- The original vertex support for comparable edges with lower bin `j`. -/
noncomputable def window (d : V → ℕ) (j : ℕ) : Finset V :=
  Finset.univ.filter (fun v => j ≤ rank (d v) ∧ rank (d v) < j + 6)

omit [DecidableEq V] in
@[simp] lemma mem_window (d : V → ℕ) (j : ℕ) (v : V) :
    v ∈ window d j ↔ j ≤ rank (d v) ∧ rank (d v) < j + 6 := by simp [window]

lemma window_index_count_le (r : ℕ) (I : Finset ℕ) :
    (I.filter (fun j => j ≤ r ∧ r < j + 6)).card ≤ 6 := by
  have hs : I.filter (fun j => j ≤ r ∧ r < j + 6) ⊆ Finset.Icc (r - 5) r := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by omega, h.1⟩
  have h := Finset.card_le_card hs
  rw [Nat.card_Icc] at h
  omega

omit [DecidableEq V] in
lemma sum_card_windows_le (d : V → ℕ) (I : Finset ℕ) :
    ∑ j ∈ I, (window d j).card ≤ 6 * Fintype.card V := by
  unfold window
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ v, ∑ j ∈ I, if j ≤ rank (d v) ∧ rank (d v) < j + 6 then 1 else 0) ≤
        ∑ _v : V, 6 := by
      apply Finset.sum_le_sum
      intro v _
      rw [← Finset.card_filter]
      exact window_index_count_le _ _
    _ = 6 * Fintype.card V := by simp [Nat.mul_comm]

end OwnedDegreeBins
