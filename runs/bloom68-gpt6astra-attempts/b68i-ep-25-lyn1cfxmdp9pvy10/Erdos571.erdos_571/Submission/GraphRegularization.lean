import FormalConjecturesUtil

/-!
# Almost-regular induced subgraphs

A finitary version of Erdős--Simonovits/Jiang--Seiver regularization, sufficient
for transferring an upper bound from almost-regular graphs to arbitrary graphs.
The constants here are not the sharper constants in the published lemma.

The proof maximizes the number of ordered edges divided by `|S|^(1+ε/2)`.
Weighted sampling bounds the total degree of very high-degree vertices. After
removing these vertices, maximizing a linear edge-minus-vertex potential removes
low-degree vertices. The smaller exponent in the first maximization ensures
that the final order tends to infinity, even for an arbitrarily large fixed
input coefficient.

## Public API

* `exists_large_almost_regular_induced_subgraph` chooses `K` uniformly before
  the input coefficient `C`, the requested order `m₀`, and the finite host graph.
  The coefficient loss is the absolute constant `1/4`.
* `exists_almost_regular_induced_subgraph_with_coefficient` instead takes an
  arbitrary desired output coefficient, with input coefficient four times as large.
* `regularization_preserves_bipartite` covers the extracted induced graph and
  all its subgraphs.
* `GraphRegularization.regularization_finite` gives a finite size condition:
  choose an integer `r ≥ 1` with `4 * 3^(1+ε/2) ≤ r^(ε/2)` and put `K = 8*r`.
  It suffices that `n > 0` and `r² + 4*m₀² + 1 ≤ 2*C*n^(ε/2)`.

The comparison in the corpus is the almost-regular lemma in arXiv:1908.02385,
lines 163--165, citing Jiang--Seiver (also cited as Proposition 2.7 in
arXiv:1807.05008). The present argument is self-contained and does not assume
that lemma; it proves the sufficient variant above with different constants.
-/

namespace Erdos571Proof

open scoped BigOperators

namespace GraphRegularization

variable {V : Type*}

/-- The adjacency matrix, regarded as a nonnegative real weight. -/
noncomputable def weight (G : SimpleGraph V) (v w : V) : ℝ := by
  classical
  exact if G.Adj v w then 1 else 0

/-- Degree into a finite vertex set, as a real number. -/
noncomputable def degreeOn (G : SimpleGraph V) (s : Finset V) (v : V) : ℝ :=
  ∑ w ∈ s, weight G v w

/-- Number of ordered edges with both ends in a finite vertex set. -/
noncomputable def mass (G : SimpleGraph V) (s : Finset V) : ℝ :=
  ∑ v ∈ s, degreeOn G s v

lemma weight_nonneg (G : SimpleGraph V) (v w : V) : 0 ≤ weight G v w := by
  classical
  simp only [weight]
  split_ifs <;> norm_num

lemma weight_le_one (G : SimpleGraph V) (v w : V) : weight G v w ≤ 1 := by
  classical
  simp only [weight]
  split_ifs <;> norm_num

lemma weight_symm (G : SimpleGraph V) (v w : V) : weight G v w = weight G w v := by
  classical
  simp only [weight, G.adj_comm]

@[simp] lemma weight_self (G : SimpleGraph V) (v : V) : weight G v v = 0 := by
  classical
  simp [weight]

lemma degreeOn_nonneg (G : SimpleGraph V) (s : Finset V) (v : V) :
    0 ≤ degreeOn G s v :=
  Finset.sum_nonneg fun _ _ => weight_nonneg _ _ _

lemma degreeOn_le_card (G : SimpleGraph V) (s : Finset V) (v : V) :
    degreeOn G s v ≤ s.card := by
  calc
    degreeOn G s v ≤ ∑ _w ∈ s, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => weight_le_one _ _ _
    _ = s.card := by simp

lemma degreeOn_mono (G : SimpleGraph V) {s t : Finset V} (hst : s ⊆ t) (v : V) :
    degreeOn G s v ≤ degreeOn G t v :=
  Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => weight_nonneg _ _ _)

lemma mass_nonneg (G : SimpleGraph V) (s : Finset V) : 0 ≤ mass G s :=
  Finset.sum_nonneg fun _ _ => degreeOn_nonneg _ _ _

@[simp] lemma mass_empty (G : SimpleGraph V) : mass G ∅ = 0 := by
  simp [mass]

lemma mass_le_sq (G : SimpleGraph V) (s : Finset V) :
    mass G s ≤ (s.card : ℝ) ^ 2 := by
  calc
    mass G s ≤ ∑ _v ∈ s, (s.card : ℝ) :=
      Finset.sum_le_sum fun _ _ => degreeOn_le_card _ _ _
    _ = (s.card : ℝ) ^ 2 := by simp [pow_two]

lemma mass_mono (G : SimpleGraph V) {s t : Finset V} (hst : s ⊆ t) :
    mass G s ≤ mass G t := by
  calc
    mass G s ≤ ∑ v ∈ s, degreeOn G t v :=
      Finset.sum_le_sum fun _ _ => degreeOn_mono G hst _
    _ ≤ mass G t := Finset.sum_le_sum_of_subset_of_nonneg hst
      (fun _ _ _ => degreeOn_nonneg _ _ _)

lemma mass_erase (G : SimpleGraph V) [DecidableEq V] (s : Finset V) {v : V}
    (hv : v ∈ s) : mass G (s.erase v) = mass G s - 2 * degreeOn G s v := by
  have hd (u : V) : degreeOn G (s.erase v) u + weight G u v = degreeOn G s u :=
    Finset.sum_erase_add _ _ hv
  have hc : (∑ u ∈ s.erase v, weight G u v) = degreeOn G s v := by
    simp_rw [weight_symm G _ v]
    simpa only [degreeOn, weight_self, add_zero] using hd v
  have hm : mass G s = mass G (s.erase v) + 2 * degreeOn G s v := by
    calc
      mass G s = (∑ u ∈ s.erase v, degreeOn G s u) + degreeOn G s v :=
        (Finset.sum_erase_add _ _ hv).symm
      _ = (∑ u ∈ s.erase v, (degreeOn G (s.erase v) u + weight G u v)) +
          degreeOn G s v := by simp_rw [hd]
      _ = mass G (s.erase v) + 2 * degreeOn G s v := by
        rw [Finset.sum_add_distrib, hc]
        unfold mass
        ring
  linarith

lemma mass_sdiff_lower (G : SimpleGraph V) [DecidableEq V] {s a : Finset V}
    (ha : a ⊆ s) : mass G s - 2 * (∑ v ∈ a, degreeOn G s v) ≤ mass G (s \ a) := by
  have hd (v : V) : degreeOn G (s \ a) v + degreeOn G a v = degreeOn G s v :=
    Finset.sum_sdiff ha
  have hc : (∑ v ∈ s \ a, degreeOn G a v) ≤ ∑ v ∈ a, degreeOn G s v := by
    unfold degreeOn
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v _hv
    simp_rw [weight_symm G _ v]
    exact degreeOn_mono G Finset.sdiff_subset v
  have hm : mass G s = mass G (s \ a) +
      (∑ v ∈ s \ a, degreeOn G a v) + ∑ v ∈ a, degreeOn G s v := by
    calc
      mass G s = (∑ v ∈ s \ a, degreeOn G s v) + ∑ v ∈ a, degreeOn G s v :=
        (Finset.sum_sdiff ha).symm
      _ = _ := by simp_rw [← hd]; rw [Finset.sum_add_distrib]; rfl
  linarith

lemma cross_le_mass_union (G : SimpleGraph V) [DecidableEq V] (a b : Finset V) :
    (∑ v ∈ a, degreeOn G b v) ≤ mass G (a ∪ b) := by
  calc
    (∑ v ∈ a, degreeOn G b v) ≤ ∑ v ∈ a, degreeOn G (a ∪ b) v :=
      Finset.sum_le_sum fun _ _ => degreeOn_mono G Finset.subset_union_right _
    _ ≤ mass G (a ∪ b) := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun _ _ _ => degreeOn_nonneg _ _ _)

/-- Sampling a fixed number of vertices preserves at least its proportional
share of any real weight. No nonnegativity assumption is necessary. -/
lemma exists_subset_sum_ge (s : Finset V) (w : V → ℝ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧
      (k : ℝ) * (∑ v ∈ s, w v) ≤ (s.card : ℝ) * ∑ v ∈ t, w v := by
  classical
  by_cases hk0 : k = 0
  · subst k
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (s.powersetCard k)
    (fun t => ∑ v ∈ t, w v) (Finset.powersetCard_nonempty.mpr hk)
  have hsum : (∑ t ∈ s.powersetCard k, ∑ v ∈ t, w v) =
      ((s.card - 1).choose (k - 1) : ℝ) * ∑ v ∈ s, w v := by
    calc
      (∑ t ∈ s.powersetCard k, ∑ v ∈ t, w v) =
          ∑ t ∈ s.powersetCard k, ∑ v ∈ s, if v ∈ t then w v else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun hv => ⟨(Finset.mem_powersetCard.mp ht).1 hv, hv⟩, And.right⟩
      _ = ∑ v ∈ s, ∑ t ∈ s.powersetCard k, if v ∈ t then w v else 0 :=
        Finset.sum_comm
      _ = ∑ v ∈ s, ((s.card - 1).choose (k - 1) : ℝ) * w v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast (by
          simpa only [Finset.singleton_subset_iff, Finset.card_singleton] using
            Finset.card_filter_powersetCard_subset {v} s k
              (Finset.singleton_subset_iff.mpr hv) (by simpa using hk1))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hb := Finset.sum_le_card_nsmul (s.powersetCard k)
    (fun t => ∑ v ∈ t, w v) (∑ v ∈ t, w v) hmax
  rw [hsum] at hb
  simp only [Finset.card_powersetCard, nsmul_eq_mul] at hb
  have hchoose : (s.card : ℝ) * ((s.card - 1).choose (k - 1) : ℝ) =
      (s.card.choose k : ℝ) * k := by
    exact_mod_cast (by simpa using (Nat.choose_mul (n := s.card) hk1).symm)
  have hp : (0 : ℝ) < (s.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  refine ⟨t, (Finset.mem_powersetCard.mp ht).1, (Finset.mem_powersetCard.mp ht).2, ?_⟩
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    (s.card.choose k : ℝ) * ((k : ℝ) * ∑ v ∈ s, w v) =
        (s.card : ℝ) * (((s.card - 1).choose (k - 1) : ℝ) * ∑ v ∈ s, w v) := by
      rw [← mul_assoc, ← hchoose, mul_assoc]
    _ ≤ (s.card : ℝ) * ((s.card.choose k : ℝ) * ∑ v ∈ t, w v) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = _ := by ring

lemma degreeOn_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) :
    degreeOn G s v = ((s.filter (G.Adj v)).card : ℝ) := by
  classical
  rw [← Finset.sum_boole (R := ℝ) (G.Adj v) s]
  apply Finset.sum_congr rfl
  intro w _hw
  by_cases h : G.Adj v w <;> simp [weight, h]

lemma degreeOn_eq_degree_induce [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (v : s) :
    degreeOn G s v = ((G.induce (s : Set V)).degree v : ℝ) := by
  classical
  have hc := congrArg Finset.card (G.map_neighborFinset_induce (s := (s : Set V)) v)
  simp only [Finset.card_map, Finset.toFinset_coe] at hc
  have hf : s.filter (G.Adj v) = G.neighborFinset v ∩ s := by
    ext w
    simp [and_comm]
  rw [degreeOn_eq_card, hf, ← hc, SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  congr!

lemma mass_eq_twice_edges_induce [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) :
    mass G s = 2 * ((G.induce (s : Set V)).edgeFinset.card : ℝ) := by
  classical
  calc
    mass G s = ∑ v : s, degreeOn G s v := (Finset.sum_coe_sort _ _).symm
    _ = ∑ v : s, ((G.induce (s : Set V)).degree v : ℝ) := by
      apply Finset.sum_congr rfl
      intro v _hv
      exact degreeOn_eq_degree_induce G s v
    _ = _ := by
      exact_mod_cast (G.induce (s : Set V)).sum_degrees_eq_twice_card_edges

lemma mass_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    mass G Finset.univ = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  have hd (v : V) : degreeOn G Finset.univ v = (G.degree v : ℝ) := by
    have hf : (Finset.univ : Finset V).filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp
    rw [degreeOn_eq_card, hf, SimpleGraph.card_neighborFinset_eq_degree]
  simp_rw [mass, hd]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Low-degree pruning, proved by maximizing a linear potential. -/
lemma exists_min_degree_subset (G : SimpleGraph V) (s : Finset V) {d : ℝ} (hd : 0 ≤ d) :
    ∃ t ⊆ s, mass G s - 2 * d * s.card ≤ mass G t ∧
      ∀ v ∈ t, d ≤ degreeOn G t v := by
  classical
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image s.powerset
    (fun t => mass G t - 2 * d * t.card) (Finset.powerset_nonempty s)
  refine ⟨t, Finset.mem_powerset.mp ht, ?_, ?_⟩
  · have hb := hmax s (Finset.mem_powerset.mpr (Finset.Subset.refl s))
    have hn : 0 ≤ 2 * d * (t.card : ℝ) := by positivity
    linarith
  · intro v hv
    have he := hmax (t.erase v)
      (Finset.mem_powerset.mpr (Finset.erase_subset _ _ |>.trans (Finset.mem_powerset.mp ht)))
    rw [mass_erase G t hv, Finset.card_erase_of_mem hv,
      Nat.cast_sub (Finset.card_pos.mpr ⟨v, hv⟩), Nat.cast_one] at he
    linarith

lemma compression_arithmetic {a n E r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hE : 0 ≤ E) (hpow : 4 * (3 : ℝ) ^ (1 + a) ≤ r ^ a) :
    r * (E / n ^ (1 + a)) * (3 * n / r) ^ (1 + a) ≤ E / 4 := by
  have hnp : n ^ (1 + a) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  have hrp : 0 < r ^ a := Real.rpow_pos_of_pos hr _
  calc
    r * (E / n ^ (1 + a)) * (3 * n / r) ^ (1 + a) =
        E * (3 : ℝ) ^ (1 + a) / r ^ a := by
      rw [Real.div_rpow (by positivity) hr.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hn.le,
        Real.rpow_add hr, Real.rpow_one]
      field_simp
    _ ≤ E / 4 := by
      apply (div_le_iff₀ hrp).mpr
      nlinarith [mul_le_mul_of_nonneg_left hpow hE]

/-- At a maximizer of power density, vertices whose degree is much larger than
average carry at most a quarter of the total degree. -/
lemma high_degree_mass_le (G : SimpleGraph V) (s : Finset V) {a : ℝ} (ha : 0 ≤ a)
    {r : ℕ} (hr : 1 ≤ r) (hsize : r ≤ s.card)
    (hpow : 4 * (3 : ℝ) ^ (1 + a) ≤ (r : ℝ) ^ a)
    (hE : 0 < mass G s)
    (hmax : ∀ t ⊆ s, mass G t ≤
      mass G s / (s.card : ℝ) ^ (1 + a) * (t.card : ℝ) ^ (1 + a)) :
    ∑ v ∈ s.filter (fun v => (r : ℝ) * mass G s / s.card < degreeOn G s v),
      degreeOn G s v ≤ mass G s / 4 := by
  classical
  let A := s.filter (fun v => (r : ℝ) * mass G s / s.card < degreeOn G s v)
  let W := ∑ v ∈ A, degreeOn G s v
  have hAs : A ⊆ s := Finset.filter_subset _ _
  have hn : (0 : ℝ) < s.card := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < r) hsize)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => degreeOn_nonneg _ _ _
  have hWE : W ≤ mass G s := Finset.sum_le_sum_of_subset_of_nonneg hAs
    (fun _ _ _ => degreeOn_nonneg _ _ _)
  have hAc : (A.card : ℝ) ≤ (s.card : ℝ) / r := by
    have hb : (A.card : ℝ) * ((r : ℝ) * mass G s / s.card) ≤ W := by
      calc
        _ = ∑ _v ∈ A, ((r : ℝ) * mass G s / s.card) := by simp
        _ ≤ W := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.le
    have hb' : (A.card : ℝ) * (r : ℝ) * mass G s ≤ mass G s * s.card := by
      apply (div_le_iff₀ hn).mp
      calc
        (A.card : ℝ) * (r : ℝ) * mass G s / s.card =
            (A.card : ℝ) * ((r : ℝ) * mass G s / s.card) := by ring
        _ ≤ mass G s := hb.trans hWE
    apply (le_div_iff₀ hr').mpr
    exact (mul_le_mul_iff_left₀ hE).mp (by nlinarith only [hb'])
  let k : ℕ := ⌈(s.card : ℝ) / r⌉₊
  have hk : k ≤ s.card := Nat.ceil_le.mpr
    (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hr))
  have hklo : (s.card : ℝ) / r ≤ (k : ℝ) := Nat.le_ceil _
  have hkhi : (k : ℝ) ≤ 2 * ((s.card : ℝ) / r) := by
    have hnr : (1 : ℝ) ≤ (s.card : ℝ) / r :=
      (one_le_div hr').mpr (by exact_mod_cast hsize)
    have hh := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (s.card : ℝ) / r by positivity)
    dsimp [k]
    linarith
  obtain ⟨B, hBs, hBk, hB⟩ := exists_subset_sum_ge s (degreeOn G A) hk
  have hsym : (∑ v ∈ s, degreeOn G A v) = W := by
    unfold degreeOn
    rw [Finset.sum_comm]
    simp_rw [weight_symm G _]
    rfl
  rw [hsym] at hB
  have hc : (∑ v ∈ B, degreeOn G A v) ≤ mass G (A ∪ B) := by
    rw [Finset.union_comm]
    exact cross_le_mass_union G B A
  have hsmall : ((A ∪ B).card : ℝ) ≤ 3 * s.card / r := by
    have hb : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + B.card := by
      exact_mod_cast Finset.card_union_le A B
    rw [hBk] at hb
    calc
      ((A ∪ B).card : ℝ) ≤ (s.card : ℝ) / r + 2 * ((s.card : ℝ) / r) :=
        hb.trans (add_le_add hAc hkhi)
      _ = _ := by ring
  have hscaled : W ≤ (r : ℝ) * mass G (A ∪ B) := by
    have havg : (s.card : ℝ) / r * W ≤ (s.card : ℝ) * mass G (A ∪ B) :=
      (mul_le_mul_of_nonneg_right hklo hW).trans
        (hB.trans (mul_le_mul_of_nonneg_left hc hn.le))
    have havg' : (s.card : ℝ) * W ≤ ((s.card : ℝ) * mass G (A ∪ B)) * r := by
      apply (div_le_iff₀ hr').mp
      simpa only [div_mul_eq_mul_div] using havg
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith
  have hq : 0 ≤ mass G s / (s.card : ℝ) ^ (1 + a) := by positivity
  have hm : (r : ℝ) * mass G (A ∪ B) ≤ mass G s / 4 := by
    calc
      (r : ℝ) * mass G (A ∪ B) ≤
          (r : ℝ) * (mass G s / (s.card : ℝ) ^ (1 + a) *
            ((A ∪ B).card : ℝ) ^ (1 + a)) :=
        mul_le_mul_of_nonneg_left (hmax _ (Finset.union_subset hAs hBs)) hr'.le
      _ ≤ (r : ℝ) * (mass G s / (s.card : ℝ) ^ (1 + a)) *
          (3 * s.card / r) ^ (1 + a) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hsmall (by linarith))
          (mul_nonneg hr'.le hq)
      _ ≤ mass G s / 4 := compression_arithmetic hn hr' hE.le hpow
  exact hscaled.trans hm

/-- The two pruning steps at a power-density maximizer. -/
lemma regularize_maximizer (G : SimpleGraph V) (s : Finset V) {a : ℝ} (ha : 0 ≤ a)
    {r : ℕ} (hr : 1 ≤ r) (hsize : r ≤ s.card)
    (hpow : 4 * (3 : ℝ) ^ (1 + a) ≤ (r : ℝ) ^ a)
    (hE : 0 < mass G s)
    (hmax : ∀ t ⊆ s, mass G t ≤
      mass G s / (s.card : ℝ) ^ (1 + a) * (t.card : ℝ) ^ (1 + a)) :
    ∃ t ⊆ s, mass G s / 4 ≤ mass G t ∧
      ∀ v ∈ t, mass G s / (8 * s.card) ≤ degreeOn G t v ∧
        degreeOn G t v ≤ (r : ℝ) * mass G s / s.card := by
  classical
  let A := s.filter (fun v => (r : ℝ) * mass G s / s.card < degreeOn G s v)
  let L := s \ A
  have hAs : A ⊆ s := Finset.filter_subset _ _
  have hLs : L ⊆ s := Finset.sdiff_subset
  have hn : (0 : ℝ) < s.card := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < r) hsize)
  have htail := high_degree_mass_le G s ha hr hsize hpow hE hmax
  have hL : mass G s / 2 ≤ mass G L := by
    have hh := mass_sdiff_lower G hAs
    dsimp [L]
    dsimp [A] at hh
    linarith
  let d := mass G s / (8 * s.card)
  have hd : 0 ≤ d := by positivity
  obtain ⟨t, htL, htmass, htdegree⟩ := exists_min_degree_subset G L hd
  have hdc : 2 * d * (s.card : ℝ) = mass G s / 4 := by
    dsimp [d]
    field_simp
    ring
  have hlc : (L.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card hLs
  refine ⟨t, htL.trans hLs, ?_, ?_⟩
  · have hb : 2 * d * (L.card : ℝ) ≤ mass G s / 4 := by
      rw [← hdc]
      exact mul_le_mul_of_nonneg_left hlc (by positivity)
    linarith
  · intro v hv
    refine ⟨htdegree v hv, (degreeOn_mono G (htL.trans hLs) v).trans ?_⟩
    have hnot : v ∉ A := (Finset.mem_sdiff.mp (htL hv)).2
    have hvs : v ∈ s := htL.trans hLs hv
    exact le_of_not_gt (fun h => hnot (Finset.mem_filter.mpr ⟨hvs, h⟩))

/-- Converts the two real degree estimates to the usual natural-number
maximum/minimum-degree comparison. -/
lemma almost_regular_of_degreeOn_bounds [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : Finset V) (ht : t.Nonempty) {d : ℝ} {K : ℕ}
    (hdegree : ∀ v ∈ t, d ≤ degreeOn G t v ∧ degreeOn G t v ≤ (K : ℝ) * d) :
    (G.induce (t : Set V)).maxDegree ≤ K * (G.induce (t : Set V)).minDegree := by
  classical
  let : Nonempty t := ht.to_subtype
  obtain ⟨v, hv⟩ := (G.induce (t : Set V)).exists_minimal_degree_vertex
  obtain ⟨w, hw⟩ := (G.induce (t : Set V)).exists_maximal_degree_vertex
  have hlo : d ≤ ((G.induce (t : Set V)).minDegree : ℝ) := by
    rw [hv]
    exact (hdegree v v.property).1.trans_eq (degreeOn_eq_degree_induce G t v)
  have hhi : ((G.induce (t : Set V)).maxDegree : ℝ) ≤ (K : ℝ) * d := by
    rw [hw, ← degreeOn_eq_degree_induce G t w]
    exact (hdegree w w.property).2
  have hh := hhi.trans (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg K))
  exact_mod_cast hh

/-- A completely finite sufficient size condition. The parameter `r` depends
only on `ε`, through the displayed power inequality. -/
lemma regularization_finite [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) {r m₀ : ℕ} (hr : 1 ≤ r)
    (hpow : 4 * (3 : ℝ) ^ (1 + ε / 2) ≤ (r : ℝ) ^ (ε / 2))
    (hn : 0 < Fintype.card V)
    (hlarge : (r : ℝ) ^ 2 + 4 * (m₀ : ℝ) ^ 2 + 1 ≤
      2 * C * (Fintype.card V : ℝ) ^ (ε / 2))
    (hedges : C * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (G.edgeFinset.card : ℝ)) :
    ∃ t : Finset V, t.Nonempty ∧ m₀ ≤ t.card ∧
      C / 4 * (t.card : ℝ) ^ (1 + ε) ≤
        ((G.induce (t : Set V)).edgeFinset.card : ℝ) ∧
      (G.induce (t : Set V)).maxDegree ≤ (8 * r) * (G.induce (t : Set V)).minDegree := by
  classical
  let a := ε / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hnp : 0 < (Fintype.card V : ℝ) ^ (1 + a) := Real.rpow_pos_of_pos hn' _
  let q := fun s : Finset V => mass G s / (s.card : ℝ) ^ (1 + a)
  obtain ⟨s, _hs, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V).powerset q
    (Finset.powerset_nonempty _)
  have hqbase : 2 * C * (Fintype.card V : ℝ) ^ a ≤ q Finset.univ := by
    dsimp [q]
    rw [mass_univ G]
    apply (le_div_iff₀ hnp).mpr
    have heq : (Fintype.card V : ℝ) ^ a * (Fintype.card V : ℝ) ^ (1 + a) =
        (Fintype.card V : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_add hn']
      congr 1
      dsimp [a]
      ring
    nlinarith [hedges]
  have hqs : 2 * C * (Fintype.card V : ℝ) ^ a ≤ q s :=
    hqbase.trans (hmax _ (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
  have hqlarge : (r : ℝ) ^ 2 + 4 * (m₀ : ℝ) ^ 2 + 1 ≤ q s := hlarge.trans hqs
  have hqpos : 0 < q s := by nlinarith [sq_nonneg (r : ℝ), sq_nonneg (m₀ : ℝ)]
  have hs : s.Nonempty := by
    by_contra h
    have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst s
    simp [q] at hqpos
  have hsn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsp : 0 < (s.card : ℝ) ^ (1 + a) := Real.rpow_pos_of_pos hsn _
  have hsp1 : 1 ≤ (s.card : ℝ) ^ (1 + a) :=
    Real.one_le_rpow (by exact_mod_cast hs.card_pos) (by linarith)
  have hqE : q s ≤ mass G s := div_le_self (mass_nonneg G s) hsp1
  have hE : 0 < mass G s := hqpos.trans_le hqE
  have hrs : r ≤ s.card := by
    have hh := hqE.trans (mass_le_sq G s)
    have hh' : (r : ℝ) ≤ s.card := by nlinarith [sq_nonneg (m₀ : ℝ), Nat.cast_nonneg (α := ℝ) r]
    exact_mod_cast hh'
  have hm : ∀ u ⊆ s, mass G u ≤
      mass G s / (s.card : ℝ) ^ (1 + a) * (u.card : ℝ) ^ (1 + a) := by
    intro u _hu
    by_cases hu : u.Nonempty
    · have hup : 0 < (u.card : ℝ) ^ (1 + a) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hu.card_pos) _
      exact (div_le_iff₀ hup).mp (hmax _ (Finset.mem_powerset.mpr (Finset.subset_univ _)))
    · have he : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      subst u
      simp only [mass_empty, Finset.card_empty, Nat.cast_zero]
      positivity
  obtain ⟨t, hts, htmass, htdeg⟩ := regularize_maximizer G s ha.le hr hrs hpow hE hm
  have htpos : 0 < mass G t := lt_of_lt_of_le (by positivity : 0 < mass G s / 4) htmass
  have ht : t.Nonempty := by
    by_contra h
    have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at htpos
  have htlarge : m₀ ≤ t.card := by
    have hh := mass_le_sq G t
    have hh' : (m₀ : ℝ) ≤ t.card := by nlinarith [Nat.cast_nonneg (α := ℝ) m₀, sq_nonneg (r : ℝ)]
    exact_mod_cast hh'
  have hsnle : (s.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ s
  have hsdense : 2 * C * (s.card : ℝ) ^ (1 + ε) ≤ mass G s := by
    have hsc : 2 * C * (s.card : ℝ) ^ a ≤ q s :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsn.le hsnle ha.le)
        (by positivity)).trans hqs
    have hh := (le_div_iff₀ hsp).mp hsc
    have heq : (s.card : ℝ) ^ a * (s.card : ℝ) ^ (1 + a) =
        (s.card : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_add hsn]
      congr 1
      dsimp [a]
      ring
    nlinarith
  refine ⟨t, ht, htlarge, ?_, ?_⟩
  · have htsr : (t.card : ℝ) ^ (1 + ε) ≤ (s.card : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_card hts)
        (by linarith)
    have hmt := mass_eq_twice_edges_induce G t
    nlinarith [mul_le_mul_of_nonneg_left htsr hC.le]
  · apply almost_regular_of_degreeOn_bounds G t ht (d := mass G s / (8 * s.card))
    intro v hv
    refine ⟨(htdeg v hv).1, ?_⟩
    calc
      degreeOn G t v ≤ (r : ℝ) * mass G s / s.card := (htdeg v hv).2
      _ = ((8 * r : ℕ) : ℝ) * (mass G s / (8 * s.card)) := by
        push_cast
        ring

lemma eventually_const_mul_rpow_ge {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (B : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, B ≤ C * (n : ℝ) ^ a := by
  have hp : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp
    ((hp.const_mul_atTop hC).eventually (Filter.eventually_ge_atTop B))

end GraphRegularization

universe u

/-- **Almost-regular extraction with large coefficient and large order.**

For every positive `ε`, there is a positive integer `K`, independent of `C` and
`m₀`, such that sufficiently large graphs with at least `C * n^(1+ε)` edges
contain an **induced** `K`-almost-regular graph on `m ≥ m₀` vertices with at least
`(C/4) * m^(1+ε)` edges. In particular this applies throughout `0 < ε < 1`.

The threshold `N` depends only on `ε`, `C`, and `m₀`, and is uniform over all
finite vertex types. The extracted vertex set is nonempty even if `m₀ = 0`.
No bipartiteness hypothesis or bipartite half-cut is needed.
-/
theorem exists_large_almost_regular_induced_subgraph (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧
      ∀ C : ℝ, 0 < C → ∀ m₀ : ℕ, ∃ N : ℕ, 0 < N ∧
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          N ≤ Fintype.card V →
          C * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (G.edgeFinset.card : ℝ) →
          ∃ s : Finset V, s.Nonempty ∧ m₀ ≤ s.card ∧
            C / 4 * (s.card : ℝ) ^ (1 + ε) ≤
              ((G.induce (s : Set V)).edgeFinset.card : ℝ) ∧
            (G.induce (s : Set V)).maxDegree ≤ K * (G.induce (s : Set V)).minDegree := by
  have ha : 0 < ε / 2 := by positivity
  obtain ⟨r₀, hr₀⟩ := GraphRegularization.eventually_const_mul_rpow_ge ha
    (show (0 : ℝ) < 1 by norm_num) (4 * (3 : ℝ) ^ (1 + ε / 2))
  let r := max 1 r₀
  have hr : 1 ≤ r := le_max_left _ _
  have hpow : 4 * (3 : ℝ) ^ (1 + ε / 2) ≤ (r : ℝ) ^ (ε / 2) := by
    simpa only [one_mul] using hr₀ r (le_max_right _ _)
  refine ⟨8 * r, by omega, ?_⟩
  intro C hC m₀
  obtain ⟨N₀, hN₀⟩ := GraphRegularization.eventually_const_mul_rpow_ge ha
    (show 0 < 2 * C by positivity) ((r : ℝ) ^ 2 + 4 * (m₀ : ℝ) ^ 2 + 1)
  refine ⟨max 1 N₀, by omega, ?_⟩
  intro V instV G instG hn he
  exact GraphRegularization.regularization_finite G hε hC hr hpow
    (by omega) (hN₀ _ (by omega)) he

/-- A convenient coefficient-target form: the desired output coefficient `c`
may be arbitrarily large, while `K` remains fixed. One may take `C = 4*c`.
-/
theorem exists_almost_regular_induced_subgraph_with_coefficient (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧
      ∀ c : ℝ, 0 < c → ∀ m₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          N ≤ Fintype.card V →
          C * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (G.edgeFinset.card : ℝ) →
          ∃ s : Finset V, s.Nonempty ∧ m₀ ≤ s.card ∧
            c * (s.card : ℝ) ^ (1 + ε) ≤
              ((G.induce (s : Set V)).edgeFinset.card : ℝ) ∧
            (G.induce (s : Set V)).maxDegree ≤ K * (G.induce (s : Set V)).minDegree := by
  obtain ⟨K, hK, hreg⟩ := exists_large_almost_regular_induced_subgraph.{u} ε hε
  refine ⟨K, hK, ?_⟩
  intro c hc m₀
  obtain ⟨N, hN, h⟩ := hreg (4 * c) (by positivity) m₀
  refine ⟨4 * c, by positivity, N, hN, ?_⟩
  intro V instV G instG hn he
  simpa only [mul_div_cancel_left₀ c (by norm_num : (4 : ℝ) ≠ 0)] using h G hn he

/-- Bipartiteness is preserved by the induced extraction, and indeed by any
further subgraph of the induced graph. -/
theorem regularization_preserves_bipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) (s : Finset V) {H : SimpleGraph s}
    (hH : H ≤ G.induce (s : Set V)) : H.IsBipartite := by
  apply SimpleGraph.Colorable.of_hom (G' := G) _ hG
  exact { toFun := Subtype.val, map_rel' := fun h => hH h }

end Erdos571Proof
