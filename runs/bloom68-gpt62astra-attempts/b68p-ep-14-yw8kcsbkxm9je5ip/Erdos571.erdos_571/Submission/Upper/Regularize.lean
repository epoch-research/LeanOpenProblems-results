import FormalConjecturesUtil

/-!
# Power-law almost regularization

In a smallest set exceeding the power-law edge threshold, a small set of high-degree
vertices cannot carry many edges: partition the ambient set and apply minimality to the
union of each part with the high-degree set. After deleting these vertices, maximize
ordered edge count minus a linear vertex penalty to obtain a minimum-degree core.
-/

open Finset Filter SimpleGraph

namespace Erdos571

namespace Regularize

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered edges between two (possibly overlapping) sets. -/
private def mass (s t : Finset V) : ℝ := (G.interedges s t).card

private abbrev deg (t : Finset V) (v : V) := (t.filter (G.Adj v)).card

private lemma mass_sum (s t : Finset V) : mass G s t = ∑ v ∈ s, (deg G t v : ℝ) := by
  simp only [mass, SimpleGraph.interedges_def, card_filter, sum_product, deg, Nat.cast_sum]

private lemma mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := by
  unfold mass
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

private lemma mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  have := G.symm
  unfold mass SimpleGraph.interedges
  exact_mod_cast Rel.card_interedges_comm (r := G.Adj) s t

private lemma mass_split [DecidableEq V] {s b : Finset V} (hb : b ⊆ s) (t : Finset V) :
    mass G s t = mass G (s \ b) t + mass G b t := by
  simp only [mass_sum, sum_sdiff hb]

/-- Removing `b` loses at most twice the sum of its degrees. -/
private lemma mass_remove [DecidableEq V] {s b : Finset V} (hb : b ⊆ s) :
    mass G s s ≤ mass G (s \ b) (s \ b) + 2 * mass G b s := by
  calc
    _ = mass G (s \ b) s + mass G b s := mass_split G hb _
    _ = mass G (s \ b) (s \ b) + mass G b (s \ b) + mass G b s := by
      rw [mass_comm G (s \ b) s, mass_split G hb (s \ b)]
    _ ≤ _ := by linarith only [mass_mono G (Subset.rfl : b ⊆ b) (sdiff_subset : s \ b ⊆ s)]

private lemma mass_univ [Fintype V] : mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  unfold mass
  rw [G.interedges_def, univ_product_univ]
  exact_mod_cast G.two_mul_card_edgeFinset.symm

private lemma degree_induce (t : Finset V) (v : t) :
    (G.induce (t : Set V)).degree v = deg G t v := by
  unfold deg
  rw [← card_neighborSet_eq_degree, ← Fintype.card_coe]
  exact Fintype.card_congr ⟨fun w ↦ ⟨w.1.1, mem_filter.mpr ⟨w.1.2, w.2⟩⟩,
    fun w ↦ ⟨⟨w.1, (mem_filter.mp w.2).1⟩, (mem_filter.mp w.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The usual low-degree pruning, expressed by maximizing a potential on subsets. -/
private lemma core {g : Finset V} {q : ℝ} (h : q * g.card < mass G g g) :
    ∃ t ⊆ g, t.Nonempty ∧ ∀ v ∈ t, q ≤ 2 * (deg G t v : ℝ) := by
  classical
  let f (t : Finset V) := mass G t t - q * t.card
  obtain ⟨t, ht, hm⟩ := g.powerset.exists_max_image f g.powerset_nonempty
  have hp : 0 < f t := (sub_pos.mpr h).trans_le (hm g (mem_powerset.mpr Subset.rfl))
  refine ⟨t, mem_powerset.mp ht, ?_, ?_⟩
  · rcases t.eq_empty_or_nonempty with rfl | hne
    · simp [f, mass_sum] at hp
    · exact hne
  · intro v hv
    have he := hm (t.erase v) (mem_powerset.mpr ((erase_subset v t).trans (mem_powerset.mp ht)))
    have hr := mass_remove G (singleton_subset_iff.mpr hv)
    rw [sdiff_singleton_eq_erase, mass_sum G {v} t, sum_singleton] at hr
    have hc : ((t.erase v).card : ℝ) + 1 = t.card := by exact_mod_cast card_erase_add_one hv
    dsimp only [f] at he
    rw [← hc, mul_add, mul_one] at he
    linarith only [he, hr]

/-- Cover all edges out of a small set by `3*k` graphs, each on at most `#s/k` vertices. -/
private lemma small_mass {k : ℕ} (hk : 0 < k) {s b : Finset V}
    (hb : 3 * k * b.card ≤ s.card)
    (hsmall : ∀ t : Finset V, k * t.card ≤ s.card → 12 * (k : ℝ) * mass G t t ≤ mass G s s) :
    4 * mass G b s ≤ mass G s s := by
  classical
  rcases b.eq_empty_or_nonempty with rfl | hne
  · simp [mass, G.interedges_empty_left]
  have hn : 3 * k ≤ s.card := (Nat.le_mul_of_pos_right _ hne.card_pos).trans hb
  obtain ⟨P, hP, hparts⟩ := Finpartition.exists_equipartition_card_eq s (by positivity) hn
  have per (p : Finset V) (hp : p ∈ P.parts) : 12 * (k : ℝ) * mass G b p ≤ mass G s s := by
    have hpc := hP.card_part_le_average_add_one hp
    rw [hparts] at hpc
    have hc : k * (b ∪ p).card ≤ s.card := by
      nlinarith only [Nat.mul_le_mul_left (3 * k) (card_union_le b p),
        Nat.mul_le_mul_right (3 * k) hpc, Nat.div_mul_le_self s.card (3 * k), hb, hn]
    exact (mul_le_mul_of_nonneg_left (mass_mono G subset_union_left subset_union_right)
      (by positivity)).trans (hsmall _ hc)
  have hs := sum_le_sum per
  have hsum : mass G b s = ∑ p ∈ P.parts, mass G b p := by
    unfold mass SimpleGraph.interedges
    exact_mod_cast Rel.card_interedges_finpartition_right G.Adj b P
  rw [← mul_sum, ← hsum, sum_const, nsmul_eq_mul, hparts, Nat.cast_mul, Nat.cast_ofNat] at hs
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 3 * k by positivity)).mp
  linarith only [hs]

/-- Delete vertices above `3*k` times the average degree `a`, then prune at the low end. -/
private lemma bounded_core {k : ℕ} (hk : 0 < k) {s : Finset V} (hn : s.Nonempty)
    {a : ℝ} (ha : 0 < a) (he : mass G s s = a * s.card)
    (hsmall : ∀ t : Finset V, k * t.card ≤ s.card → 12 * (k : ℝ) * mass G t t ≤ mass G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t,
      a / 8 ≤ (deg G t v : ℝ) ∧ (deg G t v : ℝ) ≤ 3 * k * a := by
  classical
  let b := s.filter fun v ↦ 3 * (k : ℝ) * a < deg G s v
  have hbs : b ⊆ s := filter_subset ..
  have hb : 3 * k * b.card ≤ s.card := by
    have hsum : (b.card : ℝ) * (3 * k * a) ≤ mass G s s := calc
      _ = ∑ _v ∈ b, 3 * (k : ℝ) * a := by simp
      _ ≤ mass G b s := by
        rw [mass_sum]; exact sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
      _ ≤ _ := mass_mono G hbs Subset.rfl
    have : 3 * (k : ℝ) * b.card ≤ s.card := (mul_le_mul_iff_left₀ ha).mp (by
      linarith only [hsum, he])
    exact_mod_cast this
  have hbmass := small_mass G hk hb hsmall
  let g := s \ b
  have hgs : g ⊆ s := sdiff_subset
  have hcut := mass_remove G hbs
  have hgcard : (g.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hgs
  have hpos : 0 < mass G s s := he ▸ mul_pos ha (by exact_mod_cast hn.card_pos)
  have hg : a / 4 * g.card < mass G g g := by
    linarith only [mul_le_mul_of_nonneg_left hgcard ha.le, he, hpos, hcut, hbmass]
  obtain ⟨t, ht, htne, hlo⟩ := core G hg
  refine ⟨t, ht.trans hgs, htne, fun v hv ↦ ⟨by linarith only [hlo v hv], ?_⟩⟩
  calc
    (deg G t v : ℝ) ≤ deg G s v := by
      exact_mod_cast card_le_card (filter_subset_filter (G.Adj v) (ht.trans hgs))
    _ ≤ _ := le_of_not_gt fun h ↦ (mem_sdiff.mp (ht hv)).2 (mem_filter.mpr ⟨hgs (ht hv), h⟩)

/-- In a smallest set above threshold, every `k`-fold smaller set carries little mass. -/
private lemma first_dense [Fintype V] {p A : ℝ} (hp : 0 < p) (hA : 0 ≤ A)
    {k : ℕ} (hk : 1 < k) (hscale : 12 * (k : ℝ) ≤ (k : ℝ) ^ p)
    (h : A * (Fintype.card V : ℝ) ^ p < mass G univ univ) :
    ∃ s : Finset V, s.Nonempty ∧ A * (s.card : ℝ) ^ p < mass G s s ∧
      ∀ t : Finset V, k * t.card ≤ s.card → 12 * (k : ℝ) * mass G t t ≤ mass G s s := by
  classical
  let f (t : Finset V) := A * (t.card : ℝ) ^ p
  let bad := univ.filter fun t ↦ f t < mass G t t
  have hu : univ ∈ bad := (mem_filter_univ _).mpr (by simpa [f] using h)
  obtain ⟨s, hs, hm⟩ := bad.exists_min_image card ⟨_, hu⟩
  have hs' : f s < mass G s s := (mem_filter.mp hs).2
  have hn : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [f, mass_sum, Real.zero_rpow hp.ne'] at hs'
    · exact hne
  refine ⟨s, hn, hs', fun t hkt ↦ ?_⟩
  have hlt : t.card < s.card := by
    rcases Nat.eq_zero_or_pos t.card with ht | ht
    · simpa [ht] using hn.card_pos
    · exact (lt_mul_of_one_lt_left ht hk).trans_le hkt
  have ht : mass G t t ≤ f t := le_of_not_gt fun hh ↦ hlt.not_ge (hm t ((mem_filter_univ _).mpr hh))
  calc
    _ ≤ (k : ℝ) ^ p * f t := mul_le_mul hscale ht (Nat.cast_nonneg _) (by positivity)
    _ = A * ((k : ℝ) * t.card) ^ p := by
      rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [f]; ring
    _ ≤ f s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkt) hp.le) hA
    _ ≤ _ := hs'.le

/-- Quantitative finite form: more than `4*C*n^(1+x)` edges suffice. The almost
regular host is an *induced* subgraph and the degree scale is its actual minimum degree. -/
theorem exists_induced [Fintype V] {x C : ℝ} (hx : 0 < x) (hC : 0 < C)
    {k : ℕ} (hk : 1 < k) (hkx : 12 ≤ (k : ℝ) ^ x)
    (h : 4 * C * (Fintype.card V : ℝ) ^ (1 + x) < G.edgeFinset.card) :
    ∃ t : Finset V, t.Nonempty ∧ C * (t.card : ℝ) ^ x < (G.induce (t : Set V)).minDegree ∧
      (G.induce (t : Set V)).maxDegree ≤ 24 * k * (G.induce (t : Set V)).minDegree := by
  classical
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hscale : 12 * (k : ℝ) ≤ (k : ℝ) ^ (1 + x) := by
    rw [Real.rpow_add hkpos, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hkx hkpos.le
  obtain ⟨s, hs, hdense, hsmall⟩ := first_dense G (p := 1 + x) (A := 8 * C)
    (by linarith) (by positivity) hk hscale (by rw [mass_univ]; linarith only [h])
  let a := mass G s s / s.card
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have he : mass G s s = a * s.card := (div_mul_cancel₀ _ hn.ne').symm
  have ha : 8 * C * (s.card : ℝ) ^ x < a := by
    rw [Real.rpow_add hn, Real.rpow_one, he] at hdense
    apply (mul_lt_mul_iff_left₀ hn).mp
    linarith only [hdense]
  have hapos : 0 < a := (mul_pos (by positivity : 0 < 8 * C) (Real.rpow_pos_of_pos hn x)).trans ha
  obtain ⟨t, ht, htne, hdeg⟩ := bounded_core G (by omega : 0 < k) hs hapos he hsmall
  let J := G.induce (t : Set V)
  have : Nonempty t := htne.to_subtype
  have hJ (v : t) : a / 8 ≤ (J.degree v : ℝ) ∧ (J.degree v : ℝ) ≤ 3 * k * a := by
    simpa only [J, degree_induce] using hdeg v v.2
  obtain ⟨v, hv⟩ := J.exists_minimal_degree_vertex
  have hlo : a / 8 ≤ (J.minDegree : ℝ) := hv ▸ (hJ v).1
  refine ⟨t, htne, ?_, J.maxDegree_le_of_forall_degree_le _ fun w ↦ ?_⟩
  · have hp := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) t.card)
      (by exact_mod_cast card_le_card ht : (t.card : ℝ) ≤ s.card) hx.le
    exact (mul_le_mul_of_nonneg_left hp hC.le).trans_lt (by linarith only [ha, hlo])
  · have : (J.degree w : ℝ) ≤ 24 * (k : ℝ) * J.minDegree := by
      linarith only [(hJ w).2, mul_le_mul_of_nonneg_left hlo (show 0 ≤ 24 * (k : ℝ) by positivity)]
    exact_mod_cast this

/-- A uniform natural almost-regularity factor, depending only on the exponent increment. -/
noncomputable def factor (x : ℝ) : ℕ := 24 * (⌈(12 : ℝ) ^ x⁻¹⌉₊ + 2)

theorem factor_pos (x : ℝ) : 0 < factor x := by unfold factor; positivity

/-- Failure of the sparse Turán upper bound supplies nonempty `H`-free almost-regular
hosts, for **any** requested power-law coefficient `C` and degree floor `D`. -/
theorem of_not_isBigO {W : Type*} (H : SimpleGraph W) {x : ℝ} (hx : 0 < x)
    (hbad : ¬ Asymptotics.IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + x))) (C : ℝ) (D : ℕ) :
    ∃ (m d : ℕ) (F : SimpleGraph (Fin m)) (_ : DecidableRel F.Adj),
      0 < m ∧ H.Free F ∧ 0 < d ∧ D ≤ d ∧ C * (m : ℝ) ^ x ≤ d ∧
        d ≤ F.minDegree ∧ F.maxDegree ≤ factor x * d := by
  classical
  let B := max C ((D : ℝ) + 1)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : (0 : ℝ) < D + 1) (le_max_right ..)
  have hex : ∃ n : ℕ, 4 * B * (n : ℝ) ^ (1 + x) < extremalNumber n H := by
    by_contra! hall
    apply hbad <| Asymptotics.IsBigO.of_bound (4 * B) ?_
    refine Eventually.of_forall fun n ↦ ?_
    simpa only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      using hall n
  obtain ⟨n, hn⟩ := hex
  obtain ⟨G, _, hf, he⟩ := (lt_extremalNumber_iff_of_nonneg (V := Fin n) H
    (show 0 ≤ 4 * B * (n : ℝ) ^ (1 + x) by positivity)).mp
    (by simpa only [Fintype.card_fin] using hn)
  let k := ⌈(12 : ℝ) ^ x⁻¹⌉₊ + 2
  have hk : 1 < k := by dsimp [k]; omega
  have hkx : 12 ≤ (k : ℝ) ^ x := calc
    (12 : ℝ) = ((12 : ℝ) ^ x⁻¹) ^ x := (Real.rpow_inv_rpow (by norm_num) hx.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      ((Nat.le_ceil _).trans (by dsimp [k]; push_cast; linarith)) hx.le
  obtain ⟨t, ht, hmin, hmax⟩ := exists_induced G hx hB hk hkx
    (by simpa only [Fintype.card_fin] using he)
  let J := G.induce (t : Set (Fin n))
  let F := J.map t.equivFin.toEmbedding
  let e : J ≃g F := Iso.map t.equivFin J
  have hfree : H.Free F := fun hc ↦
    hf (hc.trans <| e.symm.isContained.trans (Copy.induce G _).isContained)
  have hd : (D : ℝ) < (J.minDegree : ℝ) := calc
    _ < B := (lt_add_one _).trans_le (le_max_right ..)
    _ ≤ B * (t.card : ℝ) ^ x := le_mul_of_one_le_right hB.le
      (Real.one_le_rpow (by exact_mod_cast ht.card_pos) hx.le)
    _ < _ := hmin
  have hd' : D < J.minDegree := by exact_mod_cast hd
  refine ⟨t.card, J.minDegree, F, inferInstance, ht.card_pos, hfree,
    (Nat.zero_le D).trans_lt hd', hd'.le, ?_, e.minDegree_eq.le, e.maxDegree_eq.ge.trans hmax⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left ..)
    (Real.rpow_nonneg (Nat.cast_nonneg _) x)).trans hmin.le

/-- Diagonal sequence form: the coefficients grow as `i`, and the degree scales tend to infinity. -/
theorem sequence_of_not_isBigO {W : Type*} (H : SimpleGraph W) {x : ℝ} (hx : 0 < x)
    (hbad : ¬ Asymptotics.IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + x))) :
    ∃ (m d : ℕ → ℕ) (F : ∀ i, SimpleGraph (Fin (m i))) (_ : ∀ i, DecidableRel (F i).Adj),
      Tendsto d atTop atTop ∧ ∀ i, 0 < m i ∧ H.Free (F i) ∧ 0 < d i ∧
        (i : ℝ) * (m i : ℝ) ^ x ≤ d i ∧ d i ≤ (F i).minDegree ∧ (F i).maxDegree ≤ factor x * d i := by
  choose m d F inst h using fun i : ℕ ↦ of_not_isBigO H hx hbad i i
  exact ⟨m, d, F, inst, tendsto_atTop_mono (fun i ↦ (h i).2.2.2.1) tendsto_id,
    fun i ↦ ⟨(h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2.2⟩⟩

/-- To prove a sparse Turán upper, it suffices to embed `H` in the almost-regular hosts. -/
theorem isBigO_of_embedding {W : Type*} (H : SimpleGraph W) {x : ℝ} (hx : 0 < x)
    {C : ℝ} {D : ℕ} (embed : ∀ (m d : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj],
      0 < m → 0 < d → D ≤ d → C * (m : ℝ) ^ x ≤ d → d ≤ F.minDegree →
      F.maxDegree ≤ factor x * d → H ⊑ F) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + x)) := by
  by_contra hbad
  obtain ⟨m, d, F, _, hm, hf, hd, hD, hC, hlo, hhi⟩ := of_not_isBigO H hx hbad C D
  exact hf (embed m d F hm hd hD hC hlo hhi)

end Regularize

end Erdos571
