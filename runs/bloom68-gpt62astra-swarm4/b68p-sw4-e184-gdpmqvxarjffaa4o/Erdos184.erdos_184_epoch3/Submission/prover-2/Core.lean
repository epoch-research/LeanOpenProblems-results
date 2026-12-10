import FormalConjecturesUtil

/-!
# Finite graph core pruning

Prune vertices of current degree less than a threshold. Each step charges exactly its
current degree to the lost edges. The sum of *original* degrees over all peeled vertices
is bounded by the degree sum of the lost-edge graph, hence by twice its edge count.

`peeled_log_le` gives an explicit linear bound for the logarithmic cost at the given
exponents. `exists_weighted_pruned_core` combines this with pruning on a local graph;
`degreeWeightPrefix_charge` and `degreeWeightPrefix_le_total` bound repeated charges.
-/

open SimpleGraph

namespace Erdos184

section Core

variable {W : Type*}

/-- The induced graph on `U`, viewed on the original vertex type by adding isolates. -/
def coreSpanning (J : SimpleGraph W) (U : Finset W) : SimpleGraph W :=
  (J.induce (U : Set W)).spanningCoe

theorem coreSpanning_adj {J : SimpleGraph W} {U : Finset W} {v w : W} :
    (coreSpanning J U).Adj v w ↔ J.Adj v w ∧ v ∈ U ∧ w ∈ U := by
  constructor
  · rintro ⟨_, x, y, h, rfl, rfl⟩
    exact ⟨h, x.property, y.property⟩
  · rintro ⟨h, hv, hw⟩
    exact ⟨h.ne, ⟨v, hv⟩, ⟨w, hw⟩, h, rfl, rfl⟩

theorem coreSpanning_le (J : SimpleGraph W) (U : Finset W) : coreSpanning J U ≤ J :=
  J.spanningCoe_induce_le _

open scoped Classical in
/-- One pruning step deletes exactly the edges currently incident to the peeled vertex. -/
theorem coreSpanning_erase (J : SimpleGraph W) (U : Finset W) (v : W) :
    coreSpanning J (U.erase v) = (coreSpanning J U).deleteIncidenceSet v := by
  ext x y
  simp only [coreSpanning_adj, Finset.mem_erase, deleteIncidenceSet_adj]
  tauto

variable [Fintype W]

@[simp] theorem coreSpanning_univ (J : SimpleGraph W) : coreSpanning J Finset.univ = J := by
  ext x y
  simp [coreSpanning_adj]

open scoped Classical in
/-- Count neighbors of a subtype vertex by filtering the original finite set. -/
theorem degree_induce_finset_eq_card_filter (J : SimpleGraph W) (U : Finset W) (v : U) :
    (J.induce (U : Set W)).degree v = (U.filter (J.Adj v)).card := by
  classical
  have h := congrArg Finset.card (map_neighborFinset_induce (G := J) (s := (U : Set W)) v)
  rw [Finset.card_map, Finset.toFinset_coe] at h
  have hf : J.neighborFinset v ∩ U = U.filter (J.Adj v) := by
    ext w
    simp [and_comm]
  rw [hf] at h
  simpa only [degree, neighborFinset, ← Set.ncard_eq_toFinset_card'] using h

open scoped Classical in
/-- Inside `U`, passing from the subtype graph to its extension by isolates preserves degree. -/
theorem coreSpanning_degree (J : SimpleGraph W) (U : Finset W) (v : U) :
    (coreSpanning J U).degree v = (J.induce (U : Set W)).degree v := by
  classical
  rw [degree_induce_finset_eq_card_filter]
  apply congrArg Finset.card
  ext w
  simp [coreSpanning_adj, v.property, and_comm]

omit [Fintype W] in
/-- A local degree transfer: only adjacency at the particular vertex needs to agree. -/
theorem degree_eq_of_adj_iff {G H : SimpleGraph W} (v : W)
    [Fintype (G.neighborSet v)] [Fintype (H.neighborSet v)]
    (h : ∀ w, G.Adj v w ↔ H.Adj v w) : G.degree v = H.degree v := by
  apply congrArg Finset.card
  ext w
  simpa using h w

open scoped Classical in
/-- Degree transfer for a graph on a subtype which retains exactly the original neighbors of `v`. -/
theorem degree_transfer_subtype (G : SimpleGraph W) (U : Finset W) (J : SimpleGraph (U : Set W))
    (v : U) [Fintype (J.neighborSet v)] [Fintype (G.neighborSet (v : W))]
    (hU : ∀ w, G.Adj v w → w ∈ U) (hJ : ∀ w : U, J.Adj v w ↔ G.Adj v w) :
    J.degree v = G.degree v := by
  calc
    J.degree v = (G.induce (U : Set W)).degree v :=
      degree_eq_of_adj_iff (G := J) (H := G.induce (U : Set W)) v hJ
    _ = G.degree v := by
      simpa only [degree, neighborFinset, ← Set.ncard_eq_toFinset_card'] using
        degree_induce_of_neighborSet_subset (G := G) (s := (U : Set W)) (v := v)
          (fun w hw ↦ hU w hw)

open scoped Classical in
/-- The one-vertex edge charge, as an exact count with no truncated subtraction. -/
theorem card_coreSpanning_erase_add_degree (J : SimpleGraph W) (S : Finset W) (v : S) :
    (coreSpanning J (S.erase (v : W))).edgeFinset.card + (J.induce (S : Set W)).degree v =
      (coreSpanning J S).edgeFinset.card := by
  classical
  have he := (coreSpanning J S).card_edgeFinset_deleteIncidenceSet (v : W)
  have hd := (coreSpanning J S).degree_le_card_edgeFinset (v : W)
  simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at he hd ⊢
  rw [coreSpanning_erase, he, ← coreSpanning_degree, Nat.sub_add_cancel hd]

open scoped Classical in
/-- The recursive pruning invariant, starting from any active set `S`. -/
theorem exists_core_within (J : SimpleGraph W) (t : ℕ) (S : Finset W) :
    ∃ U ⊆ S, (∀ v : (U : Set W), t ≤ (J.induce (U : Set W)).degree v) ∧
      (coreSpanning J S).edgeFinset.card ≤
        (coreSpanning J U).edgeFinset.card + t * (S.card - U.card) := by
  classical
  induction S using Finset.eraseInduction with
  | _ S ih =>
    by_cases good : ∀ v : (S : Set W), t ≤ (J.induce (S : Set W)).degree v
    · exact ⟨S, Finset.Subset.rfl, good, by simp⟩
    push Not at good
    obtain ⟨v, hv⟩ := good
    obtain ⟨U, hU, hcore, he⟩ := ih (v : W) v.property
    refine ⟨U, hU.trans (Finset.erase_subset ..), hcore, ?_⟩
    have hdrop := card_coreSpanning_erase_add_degree J S v
    have hdiff : S.card - U.card = ((S.erase (v : W)).card - U.card) + 1 := by
      have := Finset.card_erase_add_one v.property
      have := Finset.card_le_card hU
      omega
    rw [hdiff, Nat.mul_add, Nat.mul_one]
    omega

open scoped Classical in
/-- Degrees on the peeled side are still the original degrees in the graph of all removed edges. -/
theorem degree_sdiff_coreSpanning_of_notMem (J : SimpleGraph W) (U : Finset W) {v : W}
    (hv : v ∉ U) : (J \ coreSpanning J U).degree v = J.degree v := by
  apply degree_eq_of_adj_iff
  intro w
  simp [sdiff_adj, coreSpanning_adj, hv]

open scoped Classical in
/-- Each removed edge is counted at most twice when summing original degrees on peeled vertices. -/
theorem sum_degree_compl_le_twice_removed (J : SimpleGraph W) (U : Finset W) :
    ∑ v ∈ Uᶜ, J.degree v ≤ 2 * (J \ coreSpanning J U).edgeFinset.card := by
  classical
  calc
    _ = ∑ v ∈ Uᶜ, (J \ coreSpanning J U).degree v := Finset.sum_congr rfl fun v hv ↦
      (degree_sdiff_coreSpanning_of_notMem J U (Finset.mem_compl.mp hv)).symm
    _ ≤ ∑ v, (J \ coreSpanning J U).degree v := Finset.sum_le_univ_sum_of_nonneg (by simp)
    _ = 2 * (J \ coreSpanning J U).edgeFinset.card := by
      simpa only [edgeFinset, ← Set.ncard_eq_toFinset_card'] using
        (J \ coreSpanning J U).sum_degrees_eq_twice_card_edges

open scoped Classical in
/-- The induced `t`-core may be empty. All removed edges, including edges with both ends
peeled, are charged just once, with cost at most `t` per peeled vertex. -/
theorem exists_pruned_core_charged (J : SimpleGraph W) (t : ℕ) :
    ∃ U : Finset W, (∀ v : (U : Set W), t ≤ (J.induce (U : Set W)).degree v) ∧
      (J \ coreSpanning J U).edgeFinset.card ≤ t * Uᶜ.card ∧
      ∑ v ∈ Uᶜ, J.degree v ≤ 2 * (J \ coreSpanning J U).edgeFinset.card := by
  classical
  obtain ⟨U, -, hcore, he⟩ := exists_core_within J t Finset.univ
  refine ⟨U, hcore, ?_, sum_degree_compl_le_twice_removed J U⟩
  rw [edgeFinset_sdiff, Finset.card_sdiff_of_subset (edgeFinset_mono (coreSpanning_le J U)),
    Finset.card_compl]
  rw [coreSpanning_univ, Finset.card_univ] at he
  omega

open scoped Classical in
/-- Uniform core pruning: a minimum-degree condition on the survivors and an *original*-degree
bound on the peeled vertices. This includes the empty graph and threshold zero. -/
theorem exists_pruned_core (J : SimpleGraph W) (t : ℕ) :
    ∃ U : Finset W, (∀ v : (U : Set W), t ≤ (J.induce (U : Set W)).degree v) ∧
      ∑ v ∈ Uᶜ, J.degree v ≤ 2 * t * Fintype.card W := by
  classical
  obtain ⟨U, hd, he, hsum⟩ := exists_pruned_core_charged J t
  refine ⟨U, hd, hsum.trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 (he.trans (Nat.mul_le_mul_left t (Finset.card_le_univ _)))

/-- Instance-parametric form for clients with their own decision procedures. -/
theorem exists_pruned_core_decidable [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (t : ℕ) : ∃ U : Finset W, (∀ v : U, t ≤ (J.induce (U : Set W)).degree v) ∧
      ∑ v ∈ Uᶜ, J.degree v ≤ 2 * t * Fintype.card W := by
  obtain ⟨U, hd, hs⟩ := exists_pruned_core J t
  exact ⟨U, fun v ↦ by convert! hd v, by convert! hs⟩

open scoped Classical in
omit [Fintype W] in
/-- Specialize pruning to a local vertex set: the factor on the right is `T.card`, not
the size of the ambient type. -/
theorem exists_pruned_core_subtype (T : Finset W) (J : SimpleGraph (T : Set W)) (t : ℕ) :
    ∃ U : Finset (T : Set W), (∀ v : (U : Set T), t ≤ (J.induce (U : Set T)).degree v) ∧
      ∑ v ∈ Uᶜ, J.degree v ≤ 2 * t * T.card := by
  obtain ⟨U, hd, hs⟩ := exists_pruned_core J t
  refine ⟨U, hd, ?_⟩
  have hc : Fintype.card (T : Set W) = T.card := Fintype.card_coe T
  rw [hc] at hs
  convert! hs

open scoped Classical in
omit [Fintype W] in
/-- Translate the exceptional vertices of `A ⊆ T` back from the local type `T`. -/
theorem map_subtype_sdiff_core {A T : Finset W} (hA : A ⊆ T) (U : Finset T) :
    ((A.subtype (· ∈ T)) \ U).map (.subtype (· ∈ T)) = A \ U.map (.subtype (· ∈ T)) := by
  rw [Finset.map_sdiff, Finset.subtype_map_of_mem (fun _ hx ↦ hA hx)]

open scoped Classical in
omit [Fintype W] in
/-- Count peeled vertices of `A` either in the original type or in the local type. -/
theorem card_sdiff_core_subtype {A T : Finset W} (hA : A ⊆ T) (U : Finset T) :
    (A \ U.map (.subtype (· ∈ T))).card = ((A.subtype (· ∈ T)) \ U).card := by
  rw [← map_subtype_sdiff_core hA U, Finset.card_map]

end Core

section Numbers

/-- Rounded threshold for the graph on at most `3 * s` vertices. -/
noncomputable def coreThreshold (s : ℕ) : ℕ := ⌈(3 * (s : ℝ)) ^ (0.99 : ℝ)⌉₊

theorem rpow_le_coreThreshold (s : ℕ) : (3 * (s : ℝ)) ^ (0.99 : ℝ) ≤ coreThreshold s :=
  Nat.le_ceil _

theorem coreThreshold_le_rpow_add_one (s : ℕ) :
    (coreThreshold s : ℝ) ≤ (3 * (s : ℝ)) ^ (0.99 : ℝ) + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

/-- The rounded core threshold gives the dense regime's inequality entirely in naturals. -/
theorem pow99_le_pow100_of_coreThreshold {n s d : ℕ} (hn : n ≤ 3 * s)
    (hd : coreThreshold s ≤ d) : n ^ 99 ≤ d ^ 100 := by
  have h : (n : ℝ) ^ (0.99 : ℝ) ≤ d :=
    (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num)).trans
      ((rpow_le_coreThreshold s).trans (by exact_mod_cast hd))
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) h 100
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)] at hp
  norm_num at hp
  exact_mod_cast hp

/-- The sum of the bounds for low- and high-original-degree peeled vertices. -/
noncomputable def peeledSizeBound (s : ℝ) : ℝ :=
  s ^ (0.995 * 1.001 : ℝ) + 6 * s * ((3 * s) ^ (0.99 : ℝ) + 1) / s ^ (0.995 : ℝ)

/-- Both summands save a power: `0.995 * 1.001 ≤ 0.996`, and `1 + 0.99 - 0.995 = 0.995`. -/
theorem peeledSizeBound_le_rpow {s : ℝ} (hs : 1 ≤ s) :
    peeledSizeBound s ≤ 25 * s ^ (0.996 : ℝ) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h3 : (3 : ℝ) ^ (0.99 : ℝ) ≤ 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0.99 : ℝ) ≤ 1)
  have hh : (3 * s) ^ (0.99 : ℝ) + 1 ≤ 4 * s ^ (0.99 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hs0.le]
    linarith [mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hs0.le (0.99 : ℝ)),
      Real.one_le_rpow hs (by norm_num : (0 : ℝ) ≤ 0.99)]
  have hpow : s ^ (0.995 : ℝ) * s ^ (0.995 : ℝ) = s * s ^ (0.99 : ℝ) := by
    rw [← Real.rpow_add hs0, show (0.995 + 0.995 : ℝ) = 1 + 0.99 by norm_num,
      Real.rpow_add hs0, Real.rpow_one]
  have hterm : 6 * s * ((3 * s) ^ (0.99 : ℝ) + 1) / s ^ (0.995 : ℝ) ≤
      24 * s ^ (0.995 : ℝ) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hs0 _)).mpr
    calc 6 * s * ((3 * s) ^ (0.99 : ℝ) + 1) ≤ 6 * s * (4 * s ^ (0.99 : ℝ)) := by gcongr
         _ = _ := by rw [mul_assoc 24, hpow]; ring
  calc
    peeledSizeBound s ≤ s ^ (0.996 : ℝ) + 24 * s ^ (0.996 : ℝ) :=
      add_le_add (Real.rpow_le_rpow_of_exponent_le hs (by norm_num))
        (hterm.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)) (by norm_num)))
    _ = _ := by ring

/-- A uniform base-two logarithm bound, valid also at `n = 0`. -/
theorem natLog_two_le_small_rpow (n : ℕ) : (Nat.log 2 n : ℝ) ≤ 500 * (n : ℝ) ^ (0.004 : ℝ) := by
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num) using 1
    norm_num
  calc
    (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
      simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb n 2
    _ ≤ _ := by
      apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
      have h := Real.log_natCast_le_rpow_div n (by norm_num : (0 : ℝ) < 0.004)
      have hm := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 500 * (n : ℝ) ^ (0.004 : ℝ))
      exact h.trans ((by ring : (n : ℝ) ^ (0.004 : ℝ) / 0.004 =
        500 * (n : ℝ) ^ (0.004 : ℝ) * (1 / 2)).le.trans hm)

/-- The requested uniform estimate, with an explicit absolute constant, even when `s` is real.
It does not need the additional assumption that the peeled cardinality is at most `s`. -/
theorem peeled_log_le_real {s : ℝ} {k : ℕ} (hs : 1 ≤ s) (hk : (k : ℝ) ≤ peeledSizeBound s) :
    (k : ℝ) * (1 + (Nat.log 2 k : ℝ)) ≤ 312525 * s := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hsmall := hk.trans (peeledSizeBound_le_rpow hs)
  have hlin : (k : ℝ) ≤ 25 * s := by
    refine hsmall.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs
      (by norm_num : (0.996 : ℝ) ≤ 1)
  have hpow : (k : ℝ) ^ (0.004 : ℝ) ≤ 25 * s ^ (0.004 : ℝ) := by
    calc
      _ ≤ (25 * s) ^ (0.004 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg k) hlin (by norm_num)
      _ = (25 : ℝ) ^ (0.004 : ℝ) * s ^ (0.004 : ℝ) := Real.mul_rpow (by norm_num) hs0.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs0.le _)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 25) (by norm_num : (0.004 : ℝ) ≤ 1)
  have hlog : 1 + (Nat.log 2 k : ℝ) ≤ 12501 * s ^ (0.004 : ℝ) := by
    linarith [natLog_two_le_small_rpow k, Real.one_le_rpow hs (by norm_num : (0 : ℝ) ≤ 0.004)]
  calc
    _ ≤ (25 * s ^ (0.996 : ℝ)) * (12501 * s ^ (0.004 : ℝ)) :=
      mul_le_mul hsmall hlog (by positivity) (by positivity)
    _ = 312525 * (s ^ (0.996 : ℝ) * s ^ (0.004 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hs0]; norm_num

/-- Natural-number form suitable for a logarithmic graph cost bound. -/
theorem peeled_log_le {s k : ℕ} (hs : 1 ≤ s) (hk : (k : ℝ) ≤ peeledSizeBound s) :
    k * (1 + Nat.log 2 k) ≤ 312525 * s := by
  exact_mod_cast peeled_log_le_real (by exact_mod_cast hs : (1 : ℝ) ≤ s) hk

open Filter in
/-- Consequently every sequence of such exceptional sizes has linear logarithmic cost. -/
theorem peeled_log_isBigO {k : ℕ → ℕ}
    (hk : ∀ᶠ s : ℕ in atTop, (k s : ℝ) ≤ peeledSizeBound s) :
    (fun s : ℕ ↦ (k s : ℝ) * (1 + (Nat.log 2 (k s) : ℝ))) =O[atTop] fun s : ℕ ↦ (s : ℝ) := by
  apply Asymptotics.IsBigO.of_bound 312525
  filter_upwards [eventually_ge_atTop 1, hk] with s hs h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact peeled_log_le_real (by exact_mod_cast hs) h

end Numbers

section Weights

/-- Vertex charge at original or current degree `d`; the value at an isolate is zero. -/
noncomputable def degreeWeight (d : ℕ) : ℝ := (d : ℝ) ^ (-(1.001 : ℝ))

@[simp] theorem degreeWeight_zero : degreeWeight 0 = 0 := by norm_num [degreeWeight]

theorem degreeWeight_nonneg (d : ℕ) : 0 ≤ degreeWeight d := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem summable_degreeWeight : Summable degreeWeight := Real.summable_nat_rpow.mpr (by norm_num)

/-- A common finite bound for all the charges at a vertex, independent of the graph. -/
noncomputable def totalDegreeWeight : ℝ := ∑' d, degreeWeight d

theorem totalDegreeWeight_nonneg : 0 ≤ totalDegreeWeight := tsum_nonneg degreeWeight_nonneg

theorem sum_degreeWeight_le_total (D : Finset ℕ) : ∑ d ∈ D, degreeWeight d ≤ totalDegreeWeight :=
  summable_degreeWeight.sum_le_tsum D (fun d _ ↦ degreeWeight_nonneg d)

/-- Potential at degree `d`, including the charge at `d` itself. -/
noncomputable def degreeWeightPrefix (d : ℕ) : ℝ := ∑ i ∈ Finset.range (d + 1), degreeWeight i

@[simp] theorem degreeWeightPrefix_zero : degreeWeightPrefix 0 = 0 := by simp [degreeWeightPrefix]

theorem degreeWeightPrefix_succ (d : ℕ) :
    degreeWeightPrefix (d + 1) = degreeWeightPrefix d + degreeWeight (d + 1) :=
  Finset.sum_range_succ ..

theorem degreeWeightPrefix_nonneg (d : ℕ) : 0 ≤ degreeWeightPrefix d :=
  Finset.sum_nonneg (fun i _ ↦ degreeWeight_nonneg i)

theorem degreeWeightPrefix_le_total (d : ℕ) : degreeWeightPrefix d ≤ totalDegreeWeight :=
  sum_degreeWeight_le_total _

theorem degreeWeightPrefix_mono : Monotone degreeWeightPrefix := by
  intro a b h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
    (fun i _ _ ↦ degreeWeight_nonneg i)

/-- A strict drop in degree pays for the charge at the old degree, even if the drop is by one. -/
theorem degreeWeightPrefix_charge {a b : ℕ} (h : a < b) :
    degreeWeightPrefix a + degreeWeight b ≤ degreeWeightPrefix b := by
  cases b with
  | zero => omega
  | succ b =>
    rw [degreeWeightPrefix_succ]
    exact add_le_add_left (degreeWeightPrefix_mono (by omega : a ≤ b)) _

end Weights

section WeightedPruning

variable {W : Type*}

open scoped Classical in
/-- If a set has weight at most one, then at most `D ^ 1.001` of its vertices can have
original degree below `D`. Positivity on that set is needed because isolates have weight zero. -/
theorem card_low_degree_le_rpow (P : Finset W) (d : W → ℕ) {D : ℝ} (hD : 0 < D)
    (hpos : ∀ v ∈ P, 0 < d v) (hw : ∑ v ∈ P, degreeWeight (d v) ≤ 1) :
    ((P.filter fun v ↦ (d v : ℝ) < D).card : ℝ) ≤ D ^ (1.001 : ℝ) := by
  classical
  let L := P.filter fun v ↦ (d v : ℝ) < D
  have hle : (L.card : ℝ) * D ^ (-(1.001 : ℝ)) ≤ 1 := by
    calc
      _ = ∑ _ ∈ L, D ^ (-(1.001 : ℝ)) := by simp
      _ ≤ ∑ v ∈ L, degreeWeight (d v) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        obtain ⟨hvP, hlt⟩ := Finset.mem_filter.mp hv
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpos v hvP) hlt.le (by norm_num)
      _ ≤ ∑ v ∈ P, degreeWeight (d v) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset ..) (fun v _ _ ↦ degreeWeight_nonneg (d v))
      _ ≤ 1 := hw
  rw [Real.rpow_neg hD.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hD _),
    one_mul] at hle
  exact hle

open scoped Classical in
/-- The number of high-degree peeled vertices is bounded by their original-degree budget. -/
theorem card_high_degree_le_div (P : Finset W) (d : W → ℕ) {D : ℝ} (hD : 0 < D) :
    ((P.filter fun v ↦ D ≤ (d v : ℝ)).card : ℝ) ≤ ((∑ v ∈ P, d v : ℕ) : ℝ) / D := by
  classical
  let H := P.filter fun v ↦ D ≤ (d v : ℝ)
  apply (le_div_iff₀ hD).mpr
  calc
    (H.card : ℝ) * D = ∑ _ ∈ H, D := by simp
    _ ≤ ∑ v ∈ H, (d v : ℝ) := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ P, (d v : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun v _ _ ↦ Nat.cast_nonneg _)
    _ = _ := by simp

/-- Derive the numerical size hypothesis from two charges on a finite exceptional set:
a weight budget for its low vertices and an original-degree budget for its high vertices. -/
theorem peeled_card_le_sizeBound (P : Finset W) (d : W → ℕ) {s : ℕ} (hs : 1 ≤ s)
    (hpos : ∀ v ∈ P, 0 < d v) (hw : ∑ v ∈ P, degreeWeight (d v) ≤ 1)
    (he : ∑ v ∈ P, d v ≤ 2 * coreThreshold s * (3 * s)) : (P.card : ℝ) ≤ peeledSizeBound s := by
  classical
  let D := (s : ℝ) ^ (0.995 : ℝ)
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hD : 0 < D := Real.rpow_pos_of_pos hs0 _
  have hlo := card_low_degree_le_rpow P d hD hpos hw
  have hhi := card_high_degree_le_div P d hD
  have hdeg : ((∑ v ∈ P, d v : ℕ) : ℝ) ≤ 6 * (s : ℝ) * ((3 * (s : ℝ)) ^ (0.99 : ℝ) + 1) := by
    calc
      _ ≤ ((2 * coreThreshold s * (3 * s) : ℕ) : ℝ) := by exact_mod_cast he
      _ = 6 * (s : ℝ) * (coreThreshold s : ℝ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (coreThreshold_le_rpow_add_one s) (by positivity)
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun v ↦ (d v : ℝ) < D)
  simp only [not_lt] at hsplit
  calc
    (P.card : ℝ) = ((P.filter fun v ↦ (d v : ℝ) < D).card : ℝ) +
        ((P.filter fun v ↦ D ≤ (d v : ℝ)).card : ℝ) := by exact_mod_cast hsplit.symm
    _ ≤ D ^ (1.001 : ℝ) + 6 * (s : ℝ) * ((3 * (s : ℝ)) ^ (0.99 : ℝ) + 1) / D :=
      add_le_add hlo (hhi.trans (div_le_div_of_nonneg_right hdeg hD.le))
    _ = peeledSizeBound s := by simp only [D, peeledSizeBound, ← Real.rpow_mul hs0.le]

open scoped Classical in
/-- Local bridge in one call: prune a graph on at most `3 * S.card` vertices around a
light set `S`. The induced core meets the polynomial dense hypothesis; the peeled part
of `S` has linear logarithmic cost. Neither set of survivors or exceptions need be nonempty. -/
theorem exists_weighted_pruned_core [Fintype W] (J : SimpleGraph W) (S : Finset W)
    (hW : Fintype.card W ≤ 3 * S.card) (hpos : ∀ v ∈ S, 0 < J.degree v)
    (hw : ∑ v ∈ S, degreeWeight (J.degree v) ≤ 1) :
    ∃ U : Finset W,
      (∀ v : (U : Set W), (Fintype.card (U : Set W)) ^ 99 ≤ ((J.induce (U : Set W)).degree v) ^ 100) ∧
      (S \ U).card * (Nat.log 2 (S \ U).card + 1) ≤ 312525 * S.card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, fun v ↦ (Finset.notMem_empty (v : W) v.property).elim, by simp⟩
  obtain ⟨U, hd, he⟩ := exists_pruned_core J (coreThreshold S.card)
  refine ⟨U, fun v ↦ pow99_le_pow100_of_coreThreshold ?_ (hd v), ?_⟩
  · have hc : Fintype.card (U : Set W) = U.card := Fintype.card_coe U
    rw [hc]
    exact (Finset.card_le_univ U).trans hW
  · have hsub : S \ U ⊆ Uᶜ := fun v hv ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
    have hsize := peeled_card_le_sizeBound (S \ U) (J.degree ·) hS.card_pos
      (fun v hv ↦ hpos v (Finset.mem_sdiff.mp hv).1)
      ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun v _ _ ↦ degreeWeight_nonneg (J.degree v))).trans hw)
      ((Finset.sum_le_sum_of_subset hsub).trans (he.trans (Nat.mul_le_mul_left _ hW)))
    simpa only [Nat.add_comm 1] using peeled_log_le hS.card_pos hsize

/-- Instance-parametric form of `exists_weighted_pruned_core`. -/
theorem exists_weighted_pruned_core_decidable [Fintype W] [DecidableEq W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (S : Finset W) (hW : Fintype.card W ≤ 3 * S.card)
    (hpos : ∀ v ∈ S, 0 < J.degree v) (hw : ∑ v ∈ S, degreeWeight (J.degree v) ≤ 1) :
    ∃ U : Finset W, (∀ v : U, (Fintype.card U) ^ 99 ≤ ((J.induce (U : Set W)).degree v) ^ 100) ∧
      (S \ U).card * (Nat.log 2 (S \ U).card + 1) ≤ 312525 * S.card := by
  obtain ⟨U, hd, hs⟩ := exists_weighted_pruned_core J S hW (fun v hv ↦ by convert! hpos v hv)
    (by simpa only [degree, neighborFinset, ← Set.ncard_eq_toFinset_card'] using hw)
  exact ⟨U, fun v ↦ by convert! hd v, by convert! hs⟩

/-- Repeated vertex charges with distinct degrees are uniformly bounded, in any order. -/
theorem sum_degreeWeight_of_injOn_le_total {ι : Type*} (I : Finset ι) (d : ι → ℕ)
    (hinj : Set.InjOn d (I : Set ι)) : ∑ i ∈ I, degreeWeight (d i) ≤ totalDegreeWeight := by
  rw [← Finset.sum_image hinj]
  exact sum_degreeWeight_le_total _

/-- Total initial prefix potential is at most a uniform charge per vertex. -/
theorem sum_degreeWeightPrefix_le [Fintype W] (J : SimpleGraph W) [∀ v, Fintype (J.neighborSet v)] :
    ∑ v, degreeWeightPrefix (J.degree v) ≤ (Fintype.card W : ℝ) * totalDegreeWeight := by
  simpa using Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ degreeWeightPrefix_le_total (J.degree v)

end WeightedPruning
end Erdos184
