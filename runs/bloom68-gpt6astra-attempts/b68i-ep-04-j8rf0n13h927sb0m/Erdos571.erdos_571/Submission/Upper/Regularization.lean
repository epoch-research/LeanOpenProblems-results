import Submission.Basic

/-!
# Almost-regular reduction for polynomial extremal bounds

This file proves the hereditary-property form of the Erdős--Simonovits / Jiang--Seiver
regularization argument.  Only the transfer of a uniform edge bound is needed, not a
quantitative lower bound on the order of the regularized graph.

The proof uses strong induction on the number of vertices.  A small set of high-degree
vertices is covered, together with the rest of the graph, by smaller induced graphs.
The induction hypothesis bounds the edges incident with this set.  Maximizing
`2 e(S) - 2 d |S|` then produces a minimum-degree core of the remaining graph.
All constants in the degree ratio are chosen before the forbidden graph and its bound.
-/

open Finset SimpleGraph

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof

/-- The usual (real-valued) almost-regular degree condition, including the empty graph. -/
def AlmostRegular {V : Type*} [Fintype V] (K : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)

namespace Regularization

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of ordered adjacent pairs with first vertex in `s` and second in `t`. -/
def mass (s t : Finset V) : ℝ :=
  ∑ v ∈ s, ∑ w ∈ t, G.adjMatrix ℝ v w

/-- The degree of a vertex into a specified finite set. -/
def row (s : Finset V) (v : V) : ℝ := ∑ w ∈ s, G.adjMatrix ℝ v w

lemma adj_nonneg (v w : V) : 0 ≤ G.adjMatrix ℝ v w := by
  simp only [adjMatrix_apply]; split_ifs <;> norm_num

lemma row_nonneg (s : Finset V) (v : V) : 0 ≤ row G s v :=
  sum_nonneg fun w _ ↦ adj_nonneg G v w

lemma mass_nonneg (s t : Finset V) : 0 ≤ mass G s t :=
  sum_nonneg fun v _ ↦ row_nonneg G t v

lemma mass_symm (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass
  rw [sum_comm]
  congr 1
  ext w
  apply sum_congr rfl
  intro v _
  simp [adj_comm]

lemma row_mono {s t : Finset V} (h : s ⊆ t) (v : V) : row G s v ≤ row G t v :=
  sum_le_sum_of_subset_of_nonneg h fun w _ _ ↦ adj_nonneg G v w

lemma mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := by
  exact (sum_le_sum fun v _ ↦ row_mono G ht v).trans
    (sum_le_sum_of_subset_of_nonneg hs fun v _ _ ↦ row_nonneg G t' v)

lemma mass_le_card_mul (s t : Finset V) : mass G s t ≤ (s.card : ℝ) * t.card := by
  calc
    mass G s t ≤ ∑ _v ∈ s, ∑ _w ∈ t, (1 : ℝ) := by
      apply sum_le_sum
      intro v _
      apply sum_le_sum
      intro w _
      simp only [adjMatrix_apply]; split_ifs <;> norm_num
    _ = _ := by simp

variable [DecidableEq V]

lemma mass_sdiff_left {s a : Finset V} (ha : a ⊆ s) (t : Finset V) :
    mass G (s \ a) t + mass G a t = mass G s t := by
  exact sum_sdiff ha

/-- Removing a vertex set loses at most twice the sum of its degrees. -/
lemma mass_delete_le (s a : Finset V) (ha : a ⊆ s) :
    mass G s s ≤ mass G (s \ a) (s \ a) + 2 * mass G a s := by
  have h₁ := mass_sdiff_left G ha s
  have h₂ := mass_sdiff_left G ha (s \ a)
  rw [mass_symm G s (s \ a), mass_symm G a (s \ a)] at h₂
  have h₃ := mass_mono G (sdiff_subset : s \ a ⊆ s) (Subset.refl a)
  rw [mass_symm G s a] at h₃
  linarith

lemma row_erase (s : Finset V) (v : V) : row G (s.erase v) v = row G s v := by
  by_cases hv : v ∈ s
  · have h := sum_erase_add s (fun w ↦ G.adjMatrix ℝ v w) hv
    simpa [row] using h
  · rw [erase_eq_of_notMem hv]

lemma mass_erase (s : Finset V) {v : V} (hv : v ∈ s) :
    mass G (s.erase v) (s.erase v) + 2 * row G s v = mass G s s := by
  have h₁ := sum_erase_add s (fun w ↦ row G s w) hv
  have h₂ := sum_erase_add s (fun w ↦ row G (s.erase v) w) hv
  change mass G (s.erase v) s + row G s v = mass G s s at h₁
  change mass G (s.erase v) (s.erase v) + row G (s.erase v) v =
    mass G s (s.erase v) at h₂
  rw [mass_symm G s (s.erase v), row_erase] at h₂
  linarith

/-- The finite minimum-degree core argument, without a recursive deletion procedure. -/
lemma exists_core (s : Finset V) (d : ℝ) (hd : 0 ≤ d) :
    ∃ t ⊆ s, mass G s s - 2 * d * s.card ≤ mass G t t ∧
      ∀ v ∈ t, d ≤ row G t v := by
  obtain ⟨t, ht, hmax⟩ := s.powerset.exists_max_image
    (fun t ↦ mass G t t - 2 * d * t.card)
    ⟨∅, mem_powerset.mpr (empty_subset s)⟩
  have hts : t ⊆ s := mem_powerset.mp ht
  refine ⟨t, hts, ?_, ?_⟩
  · have h := hmax s (mem_powerset.mpr (Subset.refl s))
    have : 0 ≤ 2 * d * (t.card : ℝ) := by positivity
    linarith
  · intro v hv
    have h := hmax (t.erase v) (mem_powerset.mpr ((erase_subset _ _).trans hts))
    have he := mass_erase G t hv
    have hc : ((t.erase v).card : ℝ) + 1 = t.card := by
      exact_mod_cast card_erase_add_one hv
    nlinarith

omit [DecidableEq V] in
lemma row_eq_degree_induce [Fintype V] (s : Finset V) (v : s) :
    row G s v = ((G.induce (s : Set V)).degree v : ℝ) := by
  calc
    row G s v = ∑ w : s, if G.Adj v w then (1 : ℝ) else 0 := by
      symm
      exact sum_finset_coe (fun w : V ↦ if G.Adj v w then (1 : ℝ) else 0) s
    _ = _ := by
      simp [degree, neighborFinset_eq_filter, sum_boole]
      rfl

omit [DecidableEq V] in
lemma mass_eq_twice_edges_induce [Fintype V] (s : Finset V) :
    mass G s s = 2 * ((G.induce (s : Set V)).edgeFinset.card : ℝ) := by
  calc
    mass G s s = ∑ v : s, row G s v := (sum_finset_coe _ _).symm
    _ = ∑ v : s, ((G.induce (s : Set V)).degree v : ℝ) := by
      apply sum_congr rfl
      intro v _
      exact row_eq_degree_induce G s v
    _ = _ := by
      exact_mod_cast (G.induce (s : Set V)).sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
lemma mass_univ_eq_twice_edges [Fintype V] :
    mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  have hr : ∀ v, row G univ v = (G.degree v : ℝ) := by
    intro v
    simp [row, degree, neighborFinset_eq_filter, sum_boole]
  calc
    mass G univ univ = ∑ v, (G.degree v : ℝ) := by
      apply sum_congr rfl
      intro v _
      exact hr v
    _ = _ := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- A finite set of size at most `q*k` is covered by `q` sets of size at most `k`. -/
lemma exists_small_cover (s : Finset V) (q k : ℕ) (h : s.card ≤ q * k) :
    ∃ B : Fin q → Finset V, (∀ i, B i ⊆ s ∧ (B i).card ≤ k) ∧
      ∀ v ∈ s, ∃ i, v ∈ B i := by
  classical
  obtain ⟨f⟩ : Nonempty (s ↪ Fin q × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let T (i : Fin q) : Finset s := univ.filter fun v ↦ (f v).1 = i
  let B (i : Fin q) : Finset V := (T i).image Subtype.val
  refine ⟨B, ?_, ?_⟩
  · intro i
    constructor
    · intro v hv
      obtain ⟨w, _, rfl⟩ := mem_image.mp hv
      exact w.property
    · have ht : (T i).card ≤ k := by
        have hh : (T i).card ≤ (univ : Finset (Fin k)).card := by
          apply card_le_card_of_injOn (fun v ↦ (f v).2)
          · intro _ _; exact mem_univ _
          · intro v hv w hw he
            apply f.injective
            apply Prod.ext
            · exact (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
            · exact he
        simpa using hh
      exact card_image_le.trans ht
  · intro v hv
    refine ⟨(f ⟨v, hv⟩).1, mem_image.mpr ⟨⟨v, hv⟩, ?_, rfl⟩⟩
    simp [T]

/-- A cover bounds all ordered edges leaving `a` by induced edge counts on `a ∪ B i`. -/
lemma mass_le_cover {q : ℕ} (s a : Finset V) (B : Fin q → Finset V)
    (hB : ∀ v ∈ s, ∃ i, v ∈ B i) :
    mass G a s ≤ ∑ i, mass G (a ∪ B i) (a ∪ B i) := by
  have hrow (v : V) : row G s v ≤ ∑ i, row G (B i) v := by
    calc
      row G s v ≤ ∑ w ∈ s, ∑ i, if w ∈ B i then G.adjMatrix ℝ v w else 0 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨i, hi⟩ := hB w hw
        calc
          G.adjMatrix ℝ v w = (if w ∈ B i then G.adjMatrix ℝ v w else 0) := by rw [if_pos hi]
          _ ≤ ∑ j : Fin q, if w ∈ B j then G.adjMatrix ℝ v w else 0 := by
            apply single_le_sum (fun j _ ↦ ?_) (mem_univ i)
            split_ifs <;> first | exact adj_nonneg G v w | exact le_refl 0
      _ = ∑ i, ∑ w ∈ s.filter (· ∈ B i), G.adjMatrix ℝ v w := by
        rw [sum_comm]
        simp only [sum_filter]
      _ ≤ ∑ i, row G (B i) v := by
        apply sum_le_sum
        intro i _
        exact row_mono G (fun w hw ↦ (mem_filter.mp hw).2) v
  calc
    mass G a s ≤ ∑ v ∈ a, ∑ i, row G (B i) v := sum_le_sum fun v _ ↦ hrow v
    _ = ∑ i, mass G a (B i) := by rw [sum_comm]; rfl
    _ ≤ _ := sum_le_sum fun i _ ↦ mass_mono G subset_union_left subset_union_right

omit [DecidableEq V] in
/-- Uniform pointwise degree bounds imply the max/min definition of almost regularity. -/
lemma almostRegular_induce_of_bounds [Fintype V] (s : Finset V) (d K : ℝ)
    (hK : 0 ≤ K) (hlo : ∀ v ∈ s, d ≤ row G s v)
    (hhi : ∀ v ∈ s, row G s v ≤ K * d) :
    AlmostRegular K (G.induce (s : Set V)) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [AlmostRegular]
  · let : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    obtain ⟨x, hx⟩ := (G.induce (s : Set V)).exists_maximal_degree_vertex
    obtain ⟨y, hy⟩ := (G.induce (s : Set V)).exists_minimal_degree_vertex
    change ((G.induce (s : Set V)).maxDegree : ℝ) ≤
      K * ((G.induce (s : Set V)).minDegree : ℝ)
    rw [hx, hy]
    have h₁ := hhi x x.property
    have h₂ := hlo y y.property
    rw [row_eq_degree_induce G s x] at h₁
    rw [row_eq_degree_induce G s y] at h₂
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hK)

omit [DecidableEq V] in
/-- Markov's inequality for the sum of the degrees (in division-free form). -/
lemma high_card_bound (s : Finset V) (q : ℝ) (hE : 0 < mass G s s) :
    q * ((s.filter fun v ↦ q * mass G s s < s.card * row G s v).card : ℝ) ≤
      s.card := by
  let A := s.filter fun v ↦ q * mass G s s < s.card * row G s v
  have hsum : (A.card : ℝ) * (q * mass G s s) ≤
      (s.card : ℝ) * mass G A s := by
    calc
      (A.card : ℝ) * (q * mass G s s) = ∑ _v ∈ A, q * mass G s s := by simp
      _ ≤ ∑ v ∈ A, (s.card : ℝ) * row G s v := by
        apply sum_le_sum
        intro v hv
        exact (mem_filter.mp hv).2.le
      _ = _ := by rw [← mul_sum]; rfl
  have hm : mass G A s ≤ mass G s s :=
    mass_mono G (filter_subset _ _) (Subset.refl s)
  have hc : (q * (A.card : ℝ)) * mass G s s ≤ (s.card : ℝ) * mass G s s := by
    calc
      _ = (A.card : ℝ) * (q * mass G s s) := by ring
      _ ≤ (s.card : ℝ) * mass G A s := hsum
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  exact (mul_le_mul_iff_left₀ hE).mp (by simpa [mul_comm] using hc)

omit [DecidableEq V] in
/-- A large integer depending only on the positive exponent. -/
lemma exists_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 8 ≤ q ∧ 64 ≤ (q : ℝ) ^ ε := by
  obtain ⟨q, hq⟩ := exists_nat_gt (max (8 : ℝ) (64 ^ (1 / ε)))
  have hq8 : (8 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have hb : (64 : ℝ) ^ (1 / ε) ≤ q := (le_max_right _ _).trans hq.le
  refine ⟨q, by exact_mod_cast hq8.le, ?_⟩
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (64 : ℝ) ^ (1 / ε)) hb hε.le
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64), one_div_mul_cancel hε.ne',
    Real.rpow_one] at h
  exact h

omit [DecidableEq V] in
/-- The numerical gain which pays for the cover by smaller induced graphs. -/
lemma scale_gain {ε : ℝ} (hε1 : ε < 1) {q : ℕ}
    (hq : 8 ≤ q) (hpow : 64 ≤ (q : ℝ) ^ ε) {n : ℝ} (hn : 0 ≤ n) :
    (q : ℝ) * (4 * n / q) ^ (1 + ε) ≤ n ^ (1 + ε) / 4 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqpow : (0 : ℝ) < (q : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hq0 _
  have hfour : (4 : ℝ) ^ (1 + ε) ≤ 16 := by
    calc
      (4 : ℝ) ^ (1 + ε) ≤ (4 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 16 := by norm_num
  have hqp : (q : ℝ) ^ (1 + ε) = (q : ℝ) * (q : ℝ) ^ ε := by
    rw [Real.rpow_add hq0, Real.rpow_one]
  rw [Real.div_rpow (by positivity) hq0.le, Real.mul_rpow (by norm_num) hn]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_iff₀ hqpow).2
  rw [hqp]
  have hn' := Real.rpow_nonneg hn (1 + ε)
  have haux : 4 * (4 : ℝ) ^ (1 + ε) ≤ (q : ℝ) ^ ε := by linarith
  calc
    (q : ℝ) * ((4 : ℝ) ^ (1 + ε) * n ^ (1 + ε)) * 4 =
        (4 * (4 : ℝ) ^ (1 + ε)) * ((q : ℝ) * n ^ (1 + ε)) := by ring
    _ ≤ (q : ℝ) ^ ε * ((q : ℝ) * n ^ (1 + ε)) :=
      mul_le_mul_of_nonneg_right haux (mul_nonneg hq0.le hn')
    _ = _ := by ring

/-- The induction form of regularization.  The hypothesis is required only on induced
subgraphs of this one graph; in particular it applies to every hereditary property. -/
lemma mass_bound_of_almostRegular [Fintype V] {ε C D : ℝ} {q : ℕ}
    (hε : 0 < ε) (hε1 : ε < 1) (hq : 8 ≤ q) (hpow : 64 ≤ (q : ℝ) ^ ε)
    (hC : 0 < C) (hDq : (q : ℝ) * q ≤ D) (hDC : 4 * C ≤ D)
    (hreg : ∀ t : Finset V, AlmostRegular (8 * (q : ℝ)) (G.induce (t : Set V)) →
      mass G t t ≤ 2 * C * (t.card : ℝ) ^ (1 + ε)) (s : Finset V) :
    mass G s s ≤ 2 * D * (s.card : ℝ) ^ (1 + ε) := by
  have ha : 0 < 1 + ε := by linarith
  have hD : 0 < D := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hs0 : s = ∅
  · subst s
    simp [mass, Real.zero_rpow ha.ne']
  have hn1 : (1 : ℝ) ≤ s.card := by
    exact_mod_cast (show 1 ≤ s.card from card_pos.mpr (nonempty_iff_ne_empty.mpr hs0))
  have hn0 : (0 : ℝ) < s.card := by linarith
  have hnp := Real.one_le_rpow hn1 ha.le
  by_cases hsmall : s.card ≤ q
  · have hnq : (s.card : ℝ) ≤ q := by exact_mod_cast hsmall
    calc
      mass G s s ≤ (s.card : ℝ) * s.card := mass_le_card_mul G s s
      _ ≤ (q : ℝ) * q := mul_le_mul hnq hnq (Nat.cast_nonneg _) hq0.le
      _ ≤ D := hDq
      _ ≤ _ := by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hnp)]
  by_contra hbound
  let E := mass G s s
  have hlarge : 2 * D * (s.card : ℝ) ^ (1 + ε) < E := lt_of_not_ge hbound
  have hE : 0 < E := lt_of_le_of_lt (by positivity) hlarge
  let A := s.filter fun v ↦ (q : ℝ) * E < s.card * row G s v
  have hAs : A ⊆ s := filter_subset _ _
  have hAc : (q : ℝ) * (A.card : ℝ) ≤ s.card := high_card_bound G s q hE
  have hAc' : (A.card : ℝ) ≤ (s.card : ℝ) / q :=
    (le_div_iff₀ hq0).mpr (by simpa [mul_comm] using hAc)
  obtain ⟨B, hB, hcover⟩ := exists_small_cover s q (s.card / q + 1)
    (Nat.lt_mul_div_succ s.card (by omega : 0 < q)).le
  have hk : ((s.card / q + 1 : ℕ) : ℝ) ≤ 2 * (s.card : ℝ) / q := by
    have hdiv : ((s.card / q : ℕ) : ℝ) ≤ (s.card : ℝ) / q := Nat.cast_div_le
    have hnq : (q : ℝ) ≤ s.card := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hsmall))
    have hfrac : (1 : ℝ) ≤ (s.card : ℝ) / q :=
      (le_div_iff₀ hq0).mpr (by simpa using hnq)
    push_cast
    rw [mul_div_assoc]
    linarith
  have hfrac : 4 * (s.card : ℝ) / q < s.card := by
    apply (div_lt_iff₀ hq0).mpr
    have hq8 : (8 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hu (i : Fin q) : ((A ∪ B i).card : ℝ) ≤ 4 * (s.card : ℝ) / q := by
    have hBi : ((B i).card : ℝ) ≤ ((s.card / q + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hB i).2
    have hcard : ((A ∪ B i).card : ℝ) ≤ (A.card : ℝ) + (B i).card := by
      exact_mod_cast card_union_le A (B i)
    have hnonneg : 0 ≤ (s.card : ℝ) / q := by positivity
    rw [mul_div_assoc] at hk ⊢
    linarith
  have hi (i : Fin q) : mass G (A ∪ B i) (A ∪ B i) ≤
      2 * D * (4 * (s.card : ℝ) / q) ^ (1 + ε) := by
    have hlt : (A ∪ B i).card < s.card := by exact_mod_cast (hu i).trans_lt hfrac
    have hsub : A ∪ B i ⊂ s := by
      refine ⟨union_subset hAs (hB i).1, ?_⟩
      intro hrev
      exact not_le_of_gt hlt (card_le_card hrev)
    exact (ih _ hsub).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hu i) ha.le) (by positivity))
  have hAloss : mass G A s ≤ E / 4 := by
    calc
      mass G A s ≤ ∑ i, mass G (A ∪ B i) (A ∪ B i) := mass_le_cover G s A B hcover
      _ ≤ ∑ _i : Fin q, 2 * D * (4 * (s.card : ℝ) / q) ^ (1 + ε) :=
        sum_le_sum fun i _ ↦ hi i
      _ = (2 * D) * ((q : ℝ) * (4 * (s.card : ℝ) / q) ^ (1 + ε)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ (2 * D) * ((s.card : ℝ) ^ (1 + ε) / 4) :=
        mul_le_mul_of_nonneg_left (scale_gain hε1 hq hpow hn0.le) (by positivity)
      _ ≤ E / 4 := by linarith
  have hremain : E / 2 ≤ mass G (s \ A) (s \ A) := by
    have hdel := mass_delete_le G s A hAs
    change E ≤ _ at hdel
    linarith
  let d : ℝ := E / (s.card : ℝ) / 8
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨t, hts, hretain, hlo⟩ := exists_core G (s \ A) d hd
  have htss : t ⊆ s := hts.trans sdiff_subset
  have hcost : 2 * d * (s.card : ℝ) = E / 4 := by
    dsimp [d]
    field_simp
    norm_num
  have hcost' : 2 * d * ((s \ A).card : ℝ) ≤ E / 4 := by
    rw [← hcost]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset))
      (by positivity)
  have hret : E / 4 ≤ mass G t t := by linarith
  have hhi : ∀ v ∈ t, row G t v ≤ (8 * (q : ℝ)) * d := by
    intro v hv
    have hvlow := mem_sdiff.mp (hts hv)
    have hnothigh : ¬ (q : ℝ) * E < s.card * row G s v := by
      intro hh
      exact hvlow.2 (mem_filter.mpr ⟨hvlow.1, hh⟩)
    have hdeg : row G s v ≤ (q : ℝ) * E / s.card :=
      (le_div_iff₀ hn0).mpr (by simpa [mul_comm] using le_of_not_gt hnothigh)
    calc
      row G t v ≤ row G s v := row_mono G htss v
      _ ≤ (q : ℝ) * E / s.card := hdeg
      _ = (8 * (q : ℝ)) * d := by dsimp [d]; ring
  have har : AlmostRegular (8 * (q : ℝ)) (G.induce (t : Set V)) :=
    almostRegular_induce_of_bounds G t d _ (by positivity) hlo hhi
  have hfinal : mass G t t ≤ 2 * C * (s.card : ℝ) ^ (1 + ε) :=
    (hreg t har).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card htss)) ha.le)
      (by positivity))
  have hp := Real.rpow_nonneg (Nat.cast_nonneg s.card) (1 + ε)
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hDC)]

omit [DecidableEq V] in
/-- Transport a bound stated on `Fin n` to an arbitrary finite vertex type. -/
lemma bound_of_fin {W : Type*} (H : SimpleGraph W) {K C a : ℝ}
    (hreg : ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      H.Free F → AlmostRegular K F →
        (F.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ a)
    [Fintype V] (hfree : H.Free G) (har : AlmostRegular K G) :
    (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ a := by
  classical
  let e := Fintype.equivFin V
  let F := G.map e
  let i : G ≃g F := SimpleGraph.Iso.map e G
  have hf : H.Free F := (free_congr_right i).mp hfree
  have ha : AlmostRegular K F := by
    unfold AlmostRegular at har ⊢
    rw [← i.maxDegree_eq, ← i.minDegree_eq]
    exact har
  have hb := hreg (Fintype.card V) F hf ha
  rwa [← i.card_edgeFinset_eq] at hb

/-- Quantitative hereditary transfer with a chosen scale.  Unlike the classical
extraction lemma, this conclusion requires no lower bound on the retained order. -/
theorem upperBound_of_scale {W : Type*} (H : SimpleGraph W) {ε C : ℝ} {q : ℕ}
    (hε : 0 < ε) (hε1 : ε < 1) (hq : 8 ≤ q) (hpow : 64 ≤ (q : ℝ) ^ ε)
    (hC : 0 < C)
    (hreg : ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      H.Free F → AlmostRegular (8 * (q : ℝ)) F →
        (F.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (1 + ε)) :
    ∀ n : ℕ, (extremalNumber n H : ℝ) ≤
      max ((q : ℝ) * q) (4 * C) * (n : ℝ) ^ (1 + ε) := by
  classical
  let D : ℝ := max ((q : ℝ) * q) (4 * C)
  have hDq : (q : ℝ) * q ≤ D := le_max_left _ _
  have hDC : 4 * C ≤ D := le_max_right _ _
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hDC
  intro n
  have hh : (extremalNumber (Fintype.card (Fin n)) H : ℝ) ≤
      D * (n : ℝ) ^ (1 + ε) := by
    apply (extremalNumber_le_iff_of_nonneg (V := Fin n) H (by positivity)).mpr
    intro F _ hf
    have hsub (t : Finset (Fin n))
        (ht : AlmostRegular (8 * (q : ℝ)) (F.induce (t : Set (Fin n)))) :
        mass F t t ≤ 2 * C * (t.card : ℝ) ^ (1 + ε) := by
      have hft : H.Free (F.induce (t : Set (Fin n))) := by
        intro hc
        exact hf (hc.trans (Copy.induce F (t : Set (Fin n))).isContained)
      have hb := bound_of_fin (F.induce (t : Set (Fin n))) H hreg hft ht
      have hb' : ((F.induce (t : Set (Fin n))).edgeFinset.card : ℝ) ≤
          C * (t.card : ℝ) ^ (1 + ε) := by simpa using hb
      rw [mass_eq_twice_edges_induce]
      linarith
    have hm := mass_bound_of_almostRegular F hε hε1 hq hpow hC hDq hDC hsub univ
    rw [mass_univ_eq_twice_edges] at hm
    simp only [card_univ, Fintype.card_fin] at hm
    linarith
  simpa only [Fintype.card_fin] using hh

end Regularization

universe u

/-- **Almost-regular reduction.** The constant `K` depends only on `ε`, and works
simultaneously for every forbidden graph `H` and every uniform edge-bound constant `C`.
The hypothesis need only be checked on hosts with vertex type `Fin n`.

No finiteness assumption on `H` is needed; in particular this applies to every finite
forbidden graph. -/
theorem exists_almostRegular_reduction {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {W : Type u} (H : SimpleGraph W) {C : ℝ}, 0 < C →
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.Free G → AlmostRegular K G →
          (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (1 + ε)) →
      UpperBound H (1 + ε) := by
  obtain ⟨q, hq, hpow⟩ := Regularization.exists_scale hε
  refine ⟨8 * (q : ℝ), by positivity, ?_⟩
  intro W H C hC hreg
  refine ⟨max ((q : ℝ) * q) (4 * C), ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  · exact Regularization.upperBound_of_scale H hε hε1 hq hpow hC hreg

/-- The same reduction with the degree condition written out, and with the existence
of the uniform edge-bound constant as a single hypothesis. -/
theorem almostRegular_reduction {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {W : Type u} (H : SimpleGraph W),
      (∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          H.Free G → (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ) →
            (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (1 + ε)) →
      UpperBound H (1 + ε) := by
  obtain ⟨K, hK, htransfer⟩ := exists_almostRegular_reduction hε hε1
  refine ⟨K, hK, ?_⟩
  intro W H hh
  obtain ⟨C, hC, hbound⟩ := hh
  exact htransfer H hC hbound

/-- Edge-set-cardinality version of `almostRegular_reduction`, for compatibility
with bounds formulated using `Set.ncard`. -/
theorem almostRegular_reduction_ncard {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {W : Type u} (H : SimpleGraph W),
      (∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          H.Free G → (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ) →
            (G.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ (1 + ε)) →
      UpperBound H (1 + ε) := by
  obtain ⟨K, hK, htransfer⟩ := almostRegular_reduction hε hε1
  refine ⟨K, hK, ?_⟩
  intro W H hh
  obtain ⟨C, hC, hbound⟩ := hh
  apply htransfer H
  refine ⟨C, hC, ?_⟩
  intro n G _ hf hr
  have hb := hbound n G hf hr
  simpa only [← G.coe_edgeFinset, Set.ncard_coe_finset] using hb

end Erdos571Proof
