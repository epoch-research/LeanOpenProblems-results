import Submission.Framework

/-! # Regularizing a dense finite graph

We maximize the number of ordered edges in an induced subgraph divided by the
`(1 + β)`-power of its order. An equipartition of a maximizer bounds the edges
incident to its high-degree vertices. On the remaining vertices we maximize an
edge surplus to enforce a minimum degree. All vertex restrictions are induced,
so placements in the final graph respect the original coloring.
-/

namespace E571
open Finset

section Counts
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of ordered edges from `s` to `t`, allowing `s` and `t` to overlap. -/
private def arcCount (s t : Finset V) : ℝ := (G.interedges s t).card

private def degOn (s : Finset V) (x : V) : ℕ := (s.filter (G.Adj x)).card

private theorem arcCount_sum (s t : Finset V) :
    arcCount G s t = ∑ x ∈ s, (degOn G t x : ℝ) := by
  simp only [arcCount, SimpleGraph.interedges_def, degOn, card_filter, sum_product, Nat.cast_sum]

private theorem arcCount_comm (s t : Finset V) : arcCount G s t = arcCount G t s := by
  have := G.symm
  exact congrArg (fun n : ℕ => (n : ℝ)) (Rel.card_interedges_comm (r := G.Adj) s t)

private theorem arcCount_mono {s t s' t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    arcCount G s t ≤ arcCount G s' t' := by
  unfold arcCount
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

private theorem arcCount_empty (t : Finset V) : arcCount G ∅ t = 0 := by
  simp [arcCount]

private theorem arcCount_univ [Fintype V] :
    arcCount G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  rw [arcCount_sum]
  simp only [degOn, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Removing `b` loses at most two orientations for each edge counted from `b`. -/
private theorem arcCount_delete [DecidableEq V] (s b : Finset V) :
    arcCount G s s ≤ arcCount G (s \ b) (s \ b) + 2 * arcCount G b s := by
  have hsub : G.interedges s s ⊆ (G.interedges (s \ b) (s \ b) ∪ G.interedges b s) ∪
      G.interedges s b := by
    intro p hp
    rw [G.mem_interedges_iff] at hp
    simp only [mem_union, G.mem_interedges_iff, mem_sdiff]
    by_cases hx : p.1 ∈ b <;> by_cases hy : p.2 ∈ b <;> tauto
  have hn := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hr : arcCount G s s ≤ arcCount G (s \ b) (s \ b) + arcCount G b s + arcCount G s b := by
    unfold arcCount
    exact_mod_cast hn
  rw [arcCount_comm G s b] at hr
  linarith only [hr]

/-- A positive edge surplus yields a nonempty set whose local degrees are all at least `a`. -/
private theorem core_of_surplus [DecidableEq V] (s : Finset V) (a : ℝ)
    (hs : 2 * a * s.card < arcCount G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ x ∈ t, a ≤ (degOn G t x : ℝ) := by
  let F (t : Finset V) : ℝ := arcCount G t t - 2 * a * t.card
  obtain ⟨t, ht, hm⟩ := s.powerset.exists_max_image F ⟨s, mem_powerset.mpr Subset.rfl⟩
  have hts := mem_powerset.mp ht
  refine ⟨t, hts, ?_, ?_⟩
  · have hp : 0 < F t := (sub_pos.mpr hs).trans_le (hm s (mem_powerset.mpr Subset.rfl))
    by_contra! he
    simp [he, F, arcCount_empty] at hp
  · intro x hx
    have hc := hm (t \ {x}) (mem_powerset.mpr (sdiff_subset.trans hts))
    have hd := arcCount_delete G t {x}
    rw [arcCount_sum G {x} t, sum_singleton] at hd
    have hn := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hx)
    have he : ((t \ {x}).card : ℝ) + 1 = t.card := by simpa using congrArg (fun n : ℕ => (n : ℝ)) hn
    dsimp only [F] at hc
    rw [← he, mul_add, mul_one] at hc
    linarith only [hc, hd]

private theorem degree_induce_eq_degOn [Fintype V] [DecidableEq V] (s : Finset V) (x : s) :
    (G.induce (s : Set V)).degree x = degOn G s x := by
  have h : ((G.induce (s : Set V)).neighborFinset x).map (Function.Embedding.subtype (· ∈ s)) =
      s.filter (G.Adj x) := by
    ext y
    simp only [mem_map, Function.Embedding.subtype_apply, SimpleGraph.mem_neighborFinset, mem_filter,
      SimpleGraph.induce_adj]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, ha⟩
      exact ⟨⟨y, hy⟩, ha, rfl⟩
  simpa only [card_map, SimpleGraph.card_neighborFinset_eq_degree, degOn] using congrArg Finset.card h

end Counts

/-- With `h` parts, sets of size `3m/h` contribute at most a quarter of the
maximizer's ordered edges in total. -/
private theorem chunk_scale {β m h : ℝ} (h1 : β < 1) (hm : 0 ≤ m) (hh : 0 < h)
    (hlarge : 36 ≤ h ^ β) :
    h * (3 * m / h) ^ (1 + β) ≤ m ^ (1 + β) / 4 := by
  have h3 : (3 : ℝ) ^ (1 + β) ≤ 9 := calc
    _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 9 := by norm_num
  have hpow := Real.rpow_pos_of_pos hh β
  have hf : (3 : ℝ) ^ (1 + β) / h ^ β ≤ 1 / 4 := (div_le_iff₀ hpow).mpr (by linarith)
  calc
    h * (3 * m / h) ^ (1 + β) = m ^ (1 + β) * (3 ^ (1 + β) / h ^ β) := by
      rw [Real.div_rpow (by positivity) hh.le, Real.mul_rpow (by norm_num) hm, Real.rpow_add hh,
        Real.rpow_one]
      field_simp
    _ ≤ m ^ (1 + β) * (1 / 4) := mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hm _)
    _ = _ := by ring

section Density
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Partition the vertices of `s` (not the edges) into `h` near-equal parts.
All edges from `b` into any one part `p` are controlled by the induced graph on `b ∪ p`. -/
private theorem small_set_incidence [DecidableEq V] {β ρ : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hρ : 0 ≤ ρ) (bound : ∀ t : Finset V, arcCount G t t ≤ ρ * (t.card : ℝ) ^ (1 + β))
    {h : ℕ} (hh : 0 < h) (hlarge : 36 ≤ (h : ℝ) ^ β) (s b : Finset V)
    (hb : b.card * h ≤ s.card) :
    arcCount G b s ≤ ρ * (s.card : ℝ) ^ (1 + β) / 4 := by
  rcases b.eq_empty_or_nonempty with rfl | hne
  · rw [arcCount_empty]
    positivity
  have hhs : h ≤ s.card := (Nat.le_mul_of_pos_left h hne.card_pos).trans hb
  obtain ⟨P, hP, hPc⟩ := Finpartition.exists_equipartition_card_eq s hh.ne' hhs
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hbR : (b.card : ℝ) ≤ s.card / (h : ℝ) := (le_div_iff₀ hhR).mpr (by exact_mod_cast hb)
  have hav : 1 ≤ s.card / (h : ℝ) := (one_le_div hhR).mpr (by exact_mod_cast hhs)
  have hpart (p : Finset V) (hp : p ∈ P.parts) :
      arcCount G b p ≤ ρ * (3 * s.card / (h : ℝ)) ^ (1 + β) := by
    have hpN : p.card ≤ s.card / h + 1 := by simpa only [hPc] using hP.card_part_le_average_add_one hp
    have hpR : (p.card : ℝ) ≤ ((s.card / h : ℕ) : ℝ) + 1 := by exact_mod_cast hpN
    have hdiv : ((s.card / h : ℕ) : ℝ) ≤ s.card / (h : ℝ) := Nat.cast_div_le
    have hu : ((b ∪ p).card : ℝ) ≤ 3 * s.card / (h : ℝ) := by
      have hu' : ((b ∪ p).card : ℝ) ≤ (b.card : ℝ) + p.card := by exact_mod_cast card_union_le b p
      rw [mul_div_assoc]
      linarith only [hu', hpR, hbR, hav, hdiv]
    calc
      arcCount G b p ≤ arcCount G (b ∪ p) (b ∪ p) := arcCount_mono G subset_union_left subset_union_right
      _ ≤ ρ * ((b ∪ p).card : ℝ) ^ (1 + β) := bound _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hu (by linarith)) hρ
  calc
    arcCount G b s = ∑ p ∈ P.parts, arcCount G b p := by
      unfold arcCount SimpleGraph.interedges
      exact_mod_cast Rel.card_interedges_finpartition_right G.Adj b P
    _ ≤ ∑ _p ∈ P.parts, ρ * (3 * s.card / (h : ℝ)) ^ (1 + β) := sum_le_sum hpart
    _ = ρ * (h * (3 * s.card / (h : ℝ)) ^ (1 + β)) := by rw [sum_const, nsmul_eq_mul, hPc]; ring
    _ ≤ ρ * ((s.card : ℝ) ^ (1 + β) / 4) :=
      mul_le_mul_of_nonneg_left (chunk_scale h1 (Nat.cast_nonneg _) hhR hlarge) hρ
    _ = _ := by ring

/-- Choose an induced subgraph maximizing the normalized ordered edge count. -/
private theorem density_witness [Fintype V] {β C : ℝ} (hC : 0 < C)
    (hdense : C * (Fintype.card V : ℝ) ^ (1 + β) < G.edgeFinset.card) :
    ∃ (s : Finset V) (ρ : ℝ), s.Nonempty ∧ C < ρ ∧
      arcCount G s s = ρ * (s.card : ℝ) ^ (1 + β) ∧
      ∀ t : Finset V, arcCount G t t ≤ ρ * (t.card : ℝ) ^ (1 + β) := by
  classical
  let r (t : Finset V) := arcCount G t t / (t.card : ℝ) ^ (1 + β)
  have hu : C * ((univ : Finset V).card : ℝ) ^ (1 + β) < arcCount G univ univ := by
    rw [arcCount_univ, card_univ]
    linarith only [hdense, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
  have hnu : (univ : Finset V).Nonempty := by
    by_contra! he
    rw [he, arcCount_empty] at hu
    exact (not_lt_of_ge (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))) hu
  have hu' : C < r univ := (lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnu.card_pos) _)).mpr hu
  obtain ⟨s, _, hmax⟩ := (univ : Finset (Finset V)).exists_max_image r ⟨∅, mem_univ _⟩
  have hρ := hu'.trans_le (hmax univ (mem_univ _))
  have hρpos := hC.trans hρ
  have hs : s.Nonempty := by
    by_contra! he
    simp [he, r, arcCount_empty] at hρpos
  refine ⟨s, r s, hs, hρ, (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs.card_pos) _).ne').symm, ?_⟩
  intro t
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rw [arcCount_empty]
    exact mul_nonneg hρpos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht.card_pos) _)).mp (hmax t (mem_univ _))

end Density

/-- A graph with more than `C n^(1+β)` edges contains a nonempty induced subgraph
on `m` vertices with all degrees in `[d, K*d]` and `d ≥ (C/8) m^β`.
The degree ratio `K` depends only on `β`, not on the density constant or the graph. -/
theorem exists_regular_induced {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ C : ℝ, 0 < C → ∀ {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      C * (Fintype.card V : ℝ) ^ (1 + β) < G.edgeFinset.card →
      ∃ s : Finset V, s.Nonempty ∧ ∃ d : ℕ, C / 8 * (s.card : ℝ) ^ β ≤ d ∧
        ∀ x : s, d ≤ (G.induce (s : Set V)).degree x ∧ (G.induce (s : Set V)).degree x ≤ K * d := by
  classical
  obtain ⟨h, hh⟩ := exists_nat_gt ((36 : ℝ) ^ β⁻¹)
  have hhpos : 0 < h := Nat.cast_pos.mp ((Real.rpow_pos_of_pos (by norm_num) _).trans hh)
  have hlarge : 36 ≤ (h : ℝ) ^ β := ((Real.rpow_inv_lt_iff_of_pos (by norm_num) (Nat.cast_nonneg _) h0).mp hh).le
  refine ⟨8 * h, by positivity, ?_⟩
  intro C hC V _ G _ hdense
  obtain ⟨s, ρ, hs, hCρ, hmass, hbound⟩ := density_witness G hC hdense
  have hρ := hC.trans hCρ
  have hm : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  -- `q` is the average degree on the density maximizer.
  let q := ρ * (s.card : ℝ) ^ β
  have hq : 0 < q := mul_pos hρ (Real.rpow_pos_of_pos hm _)
  have hsum : arcCount G s s = q * s.card := by
    rw [hmass, Real.rpow_add hm, Real.rpow_one]
    dsimp [q]
    ring
  let b := s.filter (fun x => (h : ℝ) * q < degOn G s x)
  have hbsub : b ⊆ s := filter_subset ..
  have hbsize : b.card * h ≤ s.card := by
    have hsumB : ((b.card : ℝ) * h) * q ≤ (s.card : ℝ) * q := calc
      _ = ∑ _x ∈ b, (h : ℝ) * q := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ b, (degOn G s x : ℝ) := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
      _ = arcCount G b s := (arcCount_sum G b s).symm
      _ ≤ arcCount G s s := arcCount_mono G hbsub Subset.rfl
      _ = (s.card : ℝ) * q := hsum.trans (mul_comm ..)
    exact_mod_cast le_of_mul_le_mul_right hsumB hq
  have hbad := small_set_incidence G h0 h1 hρ.le hbound hhpos hlarge s b hbsize
  rw [← hmass] at hbad
  have hrem : arcCount G s s / 2 ≤ arcCount G (s \ b) (s \ b) := by
    linarith only [arcCount_delete G s b, hbad]
  have hsurplus : 2 * (q / 8) * (s \ b).card < arcCount G (s \ b) (s \ b) := calc
    _ ≤ 2 * (q / 8) * s.card := by
      apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset))
      positivity
    _ < arcCount G s s / 2 := by rw [hsum]; linarith only [mul_pos hq hm]
    _ ≤ _ := hrem
  obtain ⟨t, ht, htne, htmin⟩ := core_of_surplus G (s \ b) (q / 8) hsurplus
  have hts : t ⊆ s := ht.trans sdiff_subset
  refine ⟨t, htne, ⌈q / 8⌉₊, ?_, ?_⟩
  · have hpow : (t.card : ℝ) ^ β ≤ (s.card : ℝ) ^ β :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hts)) h0.le
    calc
      C / 8 * (t.card : ℝ) ^ β ≤ ρ / 8 * (s.card : ℝ) ^ β := by gcongr
      _ = q / 8 := by dsimp [q]; ring
      _ ≤ _ := Nat.le_ceil _
  · intro x
    rw [degree_induce_eq_degOn]
    refine ⟨Nat.ceil_le.mpr (htmin x x.property), ?_⟩
    have hx := mem_sdiff.mp (ht x.property)
    have hi : (degOn G s x : ℝ) ≤ (h : ℝ) * q := le_of_not_gt fun H => hx.2 (mem_filter.mpr ⟨hx.1, H⟩)
    have htdeg : degOn G t x ≤ degOn G s x := card_le_card (filter_subset_filter _ hts)
    have hi' : (degOn G t x : ℝ) ≤ (8 * (h : ℝ)) * (⌈q / 8⌉₊ : ℝ) := calc
      _ ≤ (h : ℝ) * q := (Nat.cast_le.mpr htdeg).trans hi
      _ = (8 * (h : ℝ)) * (q / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    exact_mod_cast hi'

/-- The restriction of a proper coloring to any induced subgraph is proper. -/
theorem Proper.induce {V : Type} {G : SimpleGraph V} {c : V → Bool} (hc : Proper G c) (s : Set V) :
    Proper (G.induce s) (fun x => c (x : V)) := by
  intro x y hxy
  exact hc (SimpleGraph.induce_adj.mp hxy)

/-- Compose the placement embedding with the subtype inclusion, keeping the same color flip. -/
theorem Placed.of_induce {V : Type} {H : Diagram} {G : SimpleGraph V} {c : V → Bool} {s : Set V}
    (hp : Placed H (G.induce s) (fun x => c (x : V))) : Placed H G c := by
  obtain ⟨f, he, flip, hc⟩ := hp
  exact ⟨f.trans (.subtype (· ∈ s)), fun e => SimpleGraph.induce_adj.mp (he e), flip, hc⟩

/-- An upper bound for nonempty almost-regular hosts implies the unrestricted upper bound. -/
theorem upper_of_regular (H : Diagram) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hreg : ∀ K : ℕ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (c : V → Bool), Proper G c → 0 < Fintype.card V → ∀ d : ℕ,
      C * (Fintype.card V : ℝ) ^ β ≤ d → (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K * d) → Placed H G c) :
    Upper H β := by
  obtain ⟨K, hK, hkeep⟩ := exists_regular_induced h0 h1
  obtain ⟨C, hC, hforces⟩ := hreg K hK
  refine ⟨8 * C, by positivity, ?_⟩
  intro V _ G _ c hc hdense
  obtain ⟨s, hs, d, hd, hdeg⟩ := hkeep (8 * C) (by positivity) G hdense
  have hcard : Fintype.card (s : Set V) = s.card := Fintype.card_coe _
  rw [show 8 * C / 8 = C by ring] at hd
  apply Placed.of_induce (s := (s : Set V))
  exact hforces (G.induce (s : Set V)) _ (hc.induce _) (hcard ▸ hs.card_pos) d (hcard ▸ hd) hdeg

end E571
