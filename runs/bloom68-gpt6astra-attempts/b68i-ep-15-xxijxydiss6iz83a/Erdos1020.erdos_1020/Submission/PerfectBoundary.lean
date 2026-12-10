import Submission.Bounds

/-!
# The perfect-matching boundary of the matching problem

At `n = r * k`, average the standard partition into `k` blocks of size `r`
over all vertex permutations. A matching-free family contains at most `k - 1`
blocks of each partition. Permutation transitivity on `r`-sets makes the
edge-incidence count constant, so double counting gives
`k * E.ncard ≤ (k - 1) * (r * k).choose r`.

The incidence count is cancelled without computing any factorials. This is
only the perfect-boundary case, not the general matching conjecture. No
result from `Submission.Spec` is imported or used.
-/

namespace Erdos1020Aux

/- ## Permuted block partitions -/

/-- Block `i` in the standard product partition, after permuting the vertices. -/
def perfectBlock {r k : ℕ} (σ : Equiv.Perm (Fin (r * k))) (i : Fin k) :
    Finset (Fin (r * k)) :=
  Finset.univ.image (fun j : Fin r => σ (finProdFinEquiv (j, i)))

@[simp] theorem perfectBlock_card {r k : ℕ} (σ : Equiv.Perm (Fin (r * k)))
    (i : Fin k) : (perfectBlock σ i).card = r := by
  have hinj : Function.Injective (fun j : Fin r => σ (finProdFinEquiv (j, i))) := by
    intro a b h
    exact congrArg Prod.fst (finProdFinEquiv.injective (σ.injective h))
  simpa only [perfectBlock, Finset.card_univ, Fintype.card_fin] using
    Finset.card_image_of_injective Finset.univ hinj

/-- Distinct blocks in each permuted partition are disjoint. -/
theorem perfectBlock_disjoint {r k : ℕ} (σ : Equiv.Perm (Fin (r * k)))
    {i j : Fin k} (hij : i ≠ j) : Disjoint (perfectBlock σ i) (perfectBlock σ j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
  exact hij (congrArg Prod.snd (finProdFinEquiv.injective (σ.injective (ha.trans hb.symm))))

/-- Positive-sized disjoint blocks are distinct. -/
theorem perfectBlock_injective {r k : ℕ} (hr : 0 < r)
    (σ : Equiv.Perm (Fin (r * k))) : Function.Injective (perfectBlock σ) := by
  intro i j h
  by_contra hij
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (perfectBlock σ i).card by simpa using hr)
  exact Finset.disjoint_left.mp (perfectBlock_disjoint σ hij) hx (h ▸ hx)

/-- Left multiplication of permutations acts on every block by the same image. -/
theorem perfectBlock_mul {r k : ℕ} (σ π : Equiv.Perm (Fin (r * k))) (i : Fin k) :
    perfectBlock (σ * π) i = (perfectBlock π i).image σ := by
  simp only [perfectBlock, Finset.image_image, Equiv.Perm.mul_apply, Function.comp_def]

open scoped Classical in
/-- A matching-free family contains fewer than `k` blocks of each partition. -/
theorem perfectBlock_hits_lt {r k : ℕ} (hr : 0 < r) {E : Set (Set (Fin (r * k)))}
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id)
    (σ : Equiv.Perm (Fin (r * k))) :
    (Finset.univ.filter (fun i : Fin k => (perfectBlock σ i : Set (Fin (r * k))) ∈ E)).card
      < k := by
  classical
  let f : Fin k → Set (Fin (r * k)) := fun i => (perfectBlock σ i : Set (Fin (r * k)))
  have hf : Function.Injective f := by
    intro i j h
    exact perfectBlock_injective hr σ (Finset.coe_injective h)
  let S : Finset (Fin k) := Finset.univ.filter (fun i => f i ∈ E)
  let M : Finset (Set (Fin (r * k))) := S.image f
  have hME : (M : Set (Set (Fin (r * k)))) ⊆ E := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hi).2
  have hd : (M : Set (Set (Fin (r * k)))).PairwiseDisjoint id := by
    intro e he e' he' hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he'
    exact Finset.disjoint_coe.mpr (perfectBlock_disjoint σ (fun h => hne (congrArg f h)))
  have hlt := (no_matching_iff E).mp hm _ hME hd
  simpa only [Set.ncard_coe_finset, M, Finset.card_image_of_injective _ hf] using hlt

/- ## Regular incidences and double counting -/

/-- All permutation/block-index pairs whose block is the prescribed edge. -/
noncomputable def perfectBlockIncidences {r k : ℕ} (e : Finset (Fin (r * k))) :
    Finset (Equiv.Perm (Fin (r * k)) × Fin k) := by
  classical
  exact Finset.univ.filter (fun p => perfectBlock p.1 p.2 = e)

/-- Equal-sized edges have the same number of incidences, by left multiplication
with a permutation taking one edge to the other. -/
theorem perfectBlockIncidences_card_eq {r k : ℕ} {e f : Finset (Fin (r * k))}
    (hef : e.card = f.card) :
    (perfectBlockIncidences e).card = (perfectBlockIncidences f).card := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq e f hef
  have hσ' : e.image σ = f := by simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using hσ
  apply Finset.card_equiv ((Equiv.mulLeft σ).prodCongr (Equiv.refl (Fin k)))
  intro p
  simp only [perfectBlockIncidences, Finset.mem_filter, Finset.mem_univ, true_and]
  change perfectBlock p.1 p.2 = e ↔ perfectBlock (σ * p.1) p.2 = f
  rw [perfectBlock_mul, ← hσ']
  exact (Finset.image_inj σ.injective).symm

/-- Count incidences first by edge, then by permutation and block index. -/
theorem perfectBlock_incidence_sum {r k : ℕ} (F : Finset (Finset (Fin (r * k)))) :
    (∑ e ∈ F, (perfectBlockIncidences e).card) =
      ∑ σ : Equiv.Perm (Fin (r * k)),
        (Finset.univ.filter (fun i : Fin k => perfectBlock σ i ∈ F)).card := by
  classical
  unfold perfectBlockIncidences
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

/-- The averaging inequality for the perfect boundary. No factorial formula
for the common incidence multiplicity is needed. -/
theorem family_perfect_boundary_averaging {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {E : Set (Set (Fin (r * k)))} (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    k * E.ncard ≤ (k - 1) * (r * k).choose r := by
  classical
  let U := (Finset.univ : Finset (Fin (r * k))).powersetCard r
  let F := familyFinset E
  let e₀ := perfectBlock (1 : Equiv.Perm (Fin (r * k))) ⟨0, hk⟩
  let c := (perfectBlockIncidences e₀).card
  let P := Fintype.card (Equiv.Perm (Fin (r * k)))
  have hregular {e : Finset (Fin (r * k))} (he : e.card = r) :
      (perfectBlockIncidences e).card = c :=
    perfectBlockIncidences_card_eq (he.trans (perfectBlock_card _ _).symm)
  have hsum (A : Finset (Finset (Fin (r * k)))) (hA : ∀ e ∈ A, e.card = r) :
      A.card * c = ∑ e ∈ A, (perfectBlockIncidences e).card := by
    symm
    calc
      _ = ∑ _e ∈ A, c := Finset.sum_congr rfl (fun e he => hregular (hA e he))
      _ = A.card * c := by simp
  have hU : U.card = (r * k).choose r := by
    simp only [U, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hall (σ : Equiv.Perm (Fin (r * k))) (i : Fin k) : perfectBlock σ i ∈ U := by
    simp only [U, Finset.mem_powersetCard, Finset.subset_univ, perfectBlock_card, and_self]
  have htotal : (r * k).choose r * c = P * k := by
    calc
      _ = U.card * c := by rw [hU]
      _ = ∑ e ∈ U, (perfectBlockIncidences e).card :=
        hsum U (fun _ he => (Finset.mem_powersetCard.mp he).2)
      _ = ∑ σ : Equiv.Perm (Fin (r * k)),
          (Finset.univ.filter (fun i : Fin k => perfectBlock σ i ∈ U)).card :=
        perfectBlock_incidence_sum U
      _ = P * k := by
        simp only [hall, Finset.filter_true, Finset.card_univ, Fintype.card_fin,
          Finset.sum_const, nsmul_eq_mul, Nat.cast_id, P]
  have hbound : F.card * c ≤ P * (k - 1) := by
    calc
      _ = ∑ e ∈ F, (perfectBlockIncidences e).card := hsum F (familyFinset_sized hu)
      _ = ∑ σ : Equiv.Perm (Fin (r * k)),
          (Finset.univ.filter (fun i : Fin k => perfectBlock σ i ∈ F)).card :=
        perfectBlock_incidence_sum F
      _ ≤ ∑ _σ : Equiv.Perm (Fin (r * k)), (k - 1) := by
        apply Finset.sum_le_sum
        intro σ _
        have hlt : (Finset.univ.filter (fun i : Fin k => perfectBlock σ i ∈ F)).card < k := by
          simpa only [F, mem_familyFinset] using perfectBlock_hits_lt hr hm σ
        omega
      _ = P * (k - 1) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, P]
  have hPk : 0 < P * k := Nat.mul_pos Fintype.card_pos hk
  have hc : 0 < c := by
    by_contra h
    have hz : c = 0 := by omega
    rw [hz, Nat.mul_zero] at htotal
    omega
  apply Nat.le_of_mul_le_mul_right (c := c) ?_ hc
  calc
    (k * E.ncard) * c = k * (F.card * c) := by rw [familyFinset_card]; ac_rfl
    _ ≤ k * (P * (k - 1)) := Nat.mul_le_mul_left k hbound
    _ = (P * k) * (k - 1) := by ac_rfl
    _ = ((r * k).choose r * c) * (k - 1) := by rw [htotal]
    _ = ((k - 1) * (r * k).choose r) * c := by ac_rfl

/- ## The sharp upper bound -/

/-- The binomial identity needed to cancel `k` in the averaging bound. -/
theorem perfect_boundary_choose_identity {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    (k - 1) * (r * k).choose r = k * (r * k - 1).choose r := by
  have hp : 0 < r * k := Nat.mul_pos hr hk
  have hpred : r * k - 1 + 1 = r * k := by omega
  have h : (r * k - 1).choose r * (r * k) = (r * k).choose r * (r * (k - 1)) := by
    simpa only [hpred, Nat.mul_sub_left_distrib, Nat.mul_one] using
      Nat.choose_mul_succ_eq (r * k - 1) r
  apply Nat.eq_of_mul_eq_mul_left hr
  calc
    r * ((k - 1) * (r * k).choose r) = (r * k).choose r * (r * (k - 1)) := by ac_rfl
    _ = (r * k - 1).choose r * (r * k) := h.symm
    _ = r * (k * (r * k - 1).choose r) := by ac_rfl

/-- At `n = r * k`, any `r`-uniform family without a `k`-matching has at most
`(r * k - 1).choose r` edges, for all positive `r` and `k`. -/
theorem family_upper_bound_perfect_boundary {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {E : Set (Set (Fin (r * k)))} (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ (r * k - 1).choose r := by
  apply Nat.le_of_mul_le_mul_left (c := k) ?_ hk
  rw [← perfect_boundary_choose_identity hr hk]
  exact family_perfect_boundary_averaging hr hk hu hm

/- ## Attainment and the original maximum formula -/

/-- The perfect-boundary optimum is attained by the complete family on all but
one vertex. This equality holds for every positive `r` and `k`. -/
theorem sSup_attainableCounts_perfect_boundary {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    sSup (attainableCounts (r * k) r k) = (r * k - 1).choose r := by
  apply le_antisymm
  · apply csSup_le'
    rintro m ⟨E, hu, hm, hc⟩
    rw [← hc]
    exact family_upper_bound_perfect_boundary hr hk hu hm
  · exact le_csSup (attainableCounts_bddAbove (r * k) r k)
      (clique_count_mem_attainableCounts hr hk (Nat.sub_le _ _))

/-- The conjectured maximum formula at `n = r * k`, in the original parameter
range `r ≥ 3`, `k > 0`. -/
theorem sSup_attainableCounts_perfect_boundary_formula {r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) :
    sSup (attainableCounts (r * k) r k) = max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) := by
  apply le_antisymm
  · rw [sSup_attainableCounts_perfect_boundary (by omega) hk]
    exact le_max_left _ _
  · exact sSup_attainableCounts_lower_bound hr hk (Nat.sub_le _ _)

/-- The same perfect-boundary formula for the full-vertex-set hypergraph
supremum used in the original problem, without importing or defining `Erdos1020.f`. -/
theorem sSup_hypergraphCounts_perfect_boundary_formula {r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) :
    sSup {m : ℕ | ∃ H : Hypergraph (Fin (r * k)),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} = max ((r * k - 1).choose r)
        ((r * k).choose r - (r * k - k + 1).choose r) := by
  have hset : {m : ℕ | ∃ H : Hypergraph (Fin (r * k)),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} = attainableCounts (r * k) r k := by
    ext m
    exact (mem_attainableCounts_iff_hypergraph (r * k) r k m).symm
  rw [hset]
  exact sSup_attainableCounts_perfect_boundary_formula hr hk

end Erdos1020Aux
