import Submission.Interfaces

/-!
# Regularizing an extremal graph

We use the Erdős–Simonovits almost-regular subgraph argument. Maximize the number of
ordered edges per `m^(1+y)` over induced subgraphs. At a maximizer, a small set of vertices
cannot account for many edges: equipartition the other endpoint and use the maximizing
property on the union of the small set with each part. This bounds the cost of throwing
away the vertices of large degree, without random sampling.
-/

open Finset SimpleGraph
namespace Erdos571.Work

namespace Regularize

variable {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Number of ordered edges with endpoints in `s`, `t`, respectively. -/
private abbrev mass (s t : Finset W) : ℝ := (G.interedges s t).card

private abbrev degIn (t : Finset W) (v : W) : ℕ := (t.filter (G.Adj v)).card

private theorem mass_eq_sum (s t : Finset W) :
    mass G s t = ∑ v ∈ s, (degIn G t v : ℝ) := by
  have h : (G.interedges s t).card = ∑ v ∈ s, degIn G t v := by
    simp only [interedges_def, degIn, card_filter, sum_product]
  exact_mod_cast h

private theorem mass_comm (s t : Finset W) : mass G s t = mass G t s := by
  have := G.symm
  exact_mod_cast Rel.card_interedges_comm (r := G.Adj) s t

private theorem mass_mono {s s' t t' : Finset W} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := by
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

/-- Deleting `b` loses at most twice the mass with first endpoint in `b`. -/
private theorem mass_delete [DecidableEq W] {s b : Finset W} (hb : b ⊆ s) :
    mass G s s ≤ mass G (s \ b) (s \ b) + 2 * mass G b s := by
  have split (t : Finset W) : mass G (s \ b) t + mass G b t = mass G s t := by
    simp only [mass_eq_sum]; exact sum_sdiff hb
  have h₁ := split s
  have h₂ := split (s \ b)
  rw [mass_comm G s (s \ b)] at h₂
  linarith [mass_mono G (Subset.rfl : b ⊆ b) (sdiff_subset : s \ b ⊆ s)]

private noncomputable def density (y : ℝ) (s : Finset W) : ℝ :=
  mass G s s / (s.card : ℝ) ^ (1 + y)

private theorem density_mul (y : ℝ) (s : Finset W) :
    density G y s * (s.card : ℝ) ^ (1+y) = mass G s s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [density, mass]
  · exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hs.card_pos) _).ne'

private theorem density_le_card {y : ℝ} (hy : 0 ≤ y) (s : Finset W) :
    density G y s ≤ s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [density, mass]
  have h₁ : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have h₂ : (s.card : ℝ) ≤ (s.card : ℝ) ^ (1+y) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁ (show (1:ℝ) ≤ 1+y by linarith)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < s.card) _)).2
  calc
    mass G s s ≤ (s.card : ℝ) * s.card := by exact_mod_cast G.card_interedges_le_mul s s
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- At a density-maximizing induced subgraph, the same power bound holds for *every* set. -/
private theorem exists_densest [Fintype W] (y : ℝ) :
    ∃ M : Finset W, ∀ s : Finset W, mass G s s ≤ density G y M * (s.card : ℝ) ^ (1+y) := by
  classical
  obtain ⟨M, _, hm⟩ := exists_max_image (univ : Finset (Finset W)) (density G y) univ_nonempty
  refine ⟨M, fun s => ?_⟩
  rw [← density_mul G y s]
  exact mul_le_mul_of_nonneg_right (hm s (mem_univ _)) (by positivity)

/-- Fix the partition size using only the exponent, before asking for an almost-regular
bound. The factor of three allows for rounding the part sizes and adjoining the small set. -/
private theorem exists_scale {y : ℝ} (hy : 0 < y) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℝ, 0 < m →
      (k : ℝ) * (3 * m / k) ^ (1+y) ≤ m ^ (1+y) / 4 := by
  open Filter in
    have ht : Tendsto (fun k : ℕ => (k : ℝ)^y) atTop atTop :=
      (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
    obtain ⟨k, hpow, hk⟩ := ((ht.eventually_ge_atTop (4 * (3:ℝ) ^ (1+y))).and
      (eventually_gt_atTop (0:ℕ))).exists
    refine ⟨k, hk, fun m hm => ?_⟩
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hky := Real.rpow_pos_of_pos hk' y
    change 4 * (3:ℝ) ^ (1+y) ≤ (k:ℝ)^y at hpow
    rw [Real.div_rpow (by positivity) hk'.le, Real.mul_rpow (by norm_num) hm.le,
      Real.rpow_add hk' 1 y, Real.rpow_one]
    calc
      _ = (3:ℝ) ^ (1+y) * m ^ (1+y) / (k:ℝ)^y := by field_simp
      _ ≤ _ := by
        apply (div_le_iff₀ hky).2
        nlinarith [mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hm.le (1+y))]

/-- Bound the ordered edges incident to a small set `b` by grouping the second endpoint
into an equipartition of `s` and bounding the edge count on `b ∪ part`. -/
private theorem small_set_mass {s b : Finset W} {A z : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hz : 0 ≤ z) (hk : 0 < k) (hks : k ≤ s.card)
    (hb : (b.card : ℝ) ≤ s.card / (k:ℝ))
    (hbound : ∀ u : Finset W, mass G u u ≤ A * (u.card : ℝ)^z) :
    mass G b s ≤ (k:ℝ) * (A * (3 * s.card / (k:ℝ))^z) := by
  classical
  obtain ⟨P, hP, hcard⟩ := Finpartition.exists_equipartition_card_eq s hk.ne' hks
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hone : 1 ≤ s.card / (k:ℝ) := (one_le_div hk').mpr (by exact_mod_cast hks)
  calc
    mass G b s = ∑ u ∈ P.parts, mass G b u := by
      exact_mod_cast Rel.card_interedges_finpartition_right G.Adj b P
    _ ≤ ∑ _u ∈ P.parts, A * (3 * s.card / (k:ℝ))^z := by
      apply sum_le_sum
      intro u hu
      have hc := hP.card_part_le_average_add_one hu
      rw [hcard] at hc
      have hc' : (u.card : ℝ) ≤ (↑(s.card / k) : ℝ) + 1 := by exact_mod_cast hc
      have huc : ((b ∪ u).card : ℝ) ≤ 3 * s.card / (k:ℝ) := by
        have hbu : ((b ∪ u).card : ℝ) ≤ b.card + u.card := by exact_mod_cast card_union_le b u
        rw [mul_div_assoc]
        linarith [Nat.cast_div_le (α := ℝ) (m := s.card) (n := k)]
      exact (mass_mono G subset_union_left subset_union_right).trans <|
        (hbound (b ∪ u)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) huc hz) hA)
    _ = _ := by simp [hcard]

/-- Removing vertices of degree larger than `k * D` preserves half the ordered edges. -/
private theorem discard_high {M : Finset W} {k : ℕ} {D : ℝ} (hk : 0 < k) (hD : 0 < D)
    (havg : mass G M M = M.card * D)
    (hsmall : ∀ b : Finset W, (b.card : ℝ) ≤ M.card / (k:ℝ) → mass G b M ≤ mass G M M / 4) :
    ∃ L ⊆ M, mass G M M / 2 ≤ mass G L L ∧ ∀ v ∈ L, (degIn G M v : ℝ) ≤ k * D := by
  classical
  let B := M.filter (fun v => (k : ℝ) * D < degIn G M v)
  have hBM : B ⊆ M := filter_subset _ _
  have hcard : (B.card : ℝ) ≤ M.card / (k:ℝ) := by
    have hsum : (B.card : ℝ) * ((k:ℝ) * D) ≤ mass G M M := calc
      _ = ∑ _v ∈ B, (k:ℝ) * D := by simp
      _ ≤ ∑ v ∈ B, (degIn G M v : ℝ) := sum_le_sum fun v hv => ((mem_filter.mp hv).2).le
      _ = mass G B M := (mass_eq_sum G B M).symm
      _ ≤ _ := mass_mono G hBM Subset.rfl
    rw [havg, ← mul_assoc] at hsum
    exact (le_div_iff₀ (by exact_mod_cast hk : (0:ℝ) < k)).2 (le_of_mul_le_mul_right hsum hD)
  refine ⟨M \ B, sdiff_subset, ?_, ?_⟩
  · linarith [mass_delete G hBM, hsmall B hcard]
  · intro v hv
    obtain ⟨hvM, hvB⟩ := mem_sdiff.mp hv
    exact le_of_not_gt fun h => hvB (mem_filter.mpr ⟨hvM, h⟩)

/-- The usual low-degree pruning, in variational form. Maximize the surplus of ordered
edges over a linear vertex cost. Removing one vertex from a maximizer cannot improve it. -/
private theorem prune_low (L : Finset W) {a : ℝ} (h : a * L.card < mass G L L) :
    ∃ Q ⊆ L, Q.Nonempty ∧ ∀ v ∈ Q, a / 2 ≤ (degIn G Q v : ℝ) := by
  classical
  let f (s : Finset W) := mass G s s - a * s.card
  obtain ⟨Q, hQL, hmax⟩ := exists_max_image L.powerset f L.powerset_nonempty
  have hQL' := mem_powerset.mp hQL
  have hpos : 0 < f Q := (sub_pos.mpr h).trans_le (hmax L (mem_powerset.mpr Subset.rfl))
  refine ⟨Q, hQL', ?_, ?_⟩
  · apply nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [f, mass] at hpos
  · intro v hv
    have he := hmax (Q.erase v) (mem_powerset.mpr ((erase_subset v Q).trans hQL'))
    have hd := mass_delete G (singleton_subset_iff.mpr hv)
    rw [sdiff_singleton_eq_erase, mass_eq_sum G {v} Q, sum_singleton] at hd
    have hc : ((Q.erase v).card : ℝ) + 1 = Q.card := by exact_mod_cast card_erase_add_one hv
    dsimp only [f] at he
    rw [← hc] at he
    linarith

/-- The surviving induced subgraph has minimum degree at least `D/8` and degrees within
a factor `8*k` of that threshold (rounded up to a natural number). -/
private theorem almost_regular_set {M : Finset W} {k : ℕ} {D : ℝ} (hk : 0 < k) (hD : 0 < D)
    (hM : 0 < M.card) (havg : mass G M M = M.card * D)
    (hsmall : ∀ b : Finset W, (b.card : ℝ) ≤ M.card / (k:ℝ) → mass G b M ≤ mass G M M / 4) :
    ∃ Q ⊆ M, Q.Nonempty ∧ ∃ d : ℕ, D / 8 ≤ (d:ℝ) ∧
      (∀ v ∈ Q, d ≤ degIn G Q v) ∧ (∀ v ∈ Q, degIn G Q v ≤ 8*k*d) := by
  obtain ⟨L, hLM, hmass, hmax⟩ := discard_high G hk hD havg hsmall
  have hcost : D / 4 * L.card < mass G L L := by
    have hcard : (L.card : ℝ) ≤ M.card := by exact_mod_cast card_le_card hLM
    rw [havg] at hmass
    nlinarith [mul_le_mul_of_nonneg_right hcard hD.le,
      mul_pos (by exact_mod_cast hM : (0:ℝ) < M.card) hD]
  obtain ⟨Q, hQL, hQ, hmin⟩ := prune_low G L hcost
  have hQM := hQL.trans hLM
  let d := ⌈D / 8⌉₊
  have hd : D / 8 ≤ (d:ℝ) := Nat.le_ceil _
  refine ⟨Q, hQM, hQ, d, hd, ?_, ?_⟩
  · intro v hv
    apply Nat.ceil_le.mpr
    linarith [hmin v hv]
  · intro v hv
    have hmono : degIn G Q v ≤ degIn G M v := card_le_card (filter_subset_filter _ hQM)
    have hu : (degIn G Q v : ℝ) ≤ k * D := (Nat.cast_le.mpr hmono).trans (hmax v (hQL hv))
    have : (degIn G Q v : ℝ) ≤ 8 * (k:ℝ) * d := by
      linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) k)]
    exact_mod_cast this

private theorem degree_induce_eq [Fintype W] [DecidableEq W] (s : Finset W) (v : s) :
    (G.induce (s : Set W)).degree v = degIn G s v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  apply card_bij (fun (w : s) _ => (w : W))
  · intro w hw
    exact mem_filter.mpr ⟨w.property, (mem_filter.mp hw).2⟩
  · intro w _ w' _ he
    exact Subtype.ext he
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    exact ⟨⟨w, hwS⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩

private theorem mass_univ [Fintype W] :
    mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  have hd (v : W) : degIn G univ v = G.degree v := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  simp only [mass_eq_sum, hd]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

end Regularize

open Regularize in
/-- An almost-regular upper bound at positive exponent gives an upper bound on every host. -/
theorem regularization : RegularizationLaw := by
  classical
  intro V H y hy _hy₁ hreg
  obtain ⟨k, hk, hscale⟩ := exists_scale hy
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨C, hC, hreg⟩ := hreg (8*k) (by positivity)
  let B := max (k:ℝ) (8*C)
  have hB : 0 < B := hk'.trans_le (le_max_left _ _)
  refine ⟨B, hB, fun n => ?_⟩
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G _ hfree
  obtain ⟨M, hbound⟩ := exists_densest G y
  let A := density G y M
  have hAB : A ≤ B := by
    by_cases hAk : A ≤ (k:ℝ)
    · exact hAk.trans (le_max_left _ _)
    have hkA : (k:ℝ) < A := lt_of_not_ge hAk
    have hA := hk'.trans hkA
    have hkm : k ≤ M.card := by exact_mod_cast hkA.le.trans (density_le_card G hy.le M)
    have hm := hk.trans_le hkm
    have hm' : (0:ℝ) < M.card := by exact_mod_cast hm
    let D := A * (M.card : ℝ)^y
    have hD : 0 < D := mul_pos hA (Real.rpow_pos_of_pos hm' y)
    have hmass : mass G M M = A * (M.card : ℝ) ^ (1+y) := (density_mul G y M).symm
    have havg : mass G M M = M.card * D := by
      rw [hmass, Real.rpow_add hm' 1 y, Real.rpow_one]; dsimp only [D]; ring
    have hsmall (b : Finset (Fin n)) (hb : (b.card : ℝ) ≤ M.card / (k:ℝ)) :
        mass G b M ≤ mass G M M / 4 := calc
      _ ≤ (k:ℝ) * (A * (3 * M.card / (k:ℝ))^(1+y)) :=
        small_set_mass G hA.le (by linarith) hk hkm hb hbound
      _ = A * ((k:ℝ) * (3 * M.card / (k:ℝ))^(1+y)) := by ring
      _ ≤ A * ((M.card : ℝ)^(1+y) / 4) := mul_le_mul_of_nonneg_left (hscale _ hm') hA.le
      _ = _ := by rw [hmass]; ring
    obtain ⟨Q, hQM, hQ, d, hd, hmin, hmax⟩ := almost_regular_set G hk hD hm havg hsmall
    have hfree' : H.Free (G.induce (Q : Set (Fin n))) :=
      fun h => hfree (h.trans ⟨Copy.induce G _⟩)
    have hreg' := hreg Q (G.induce (Q : Set (Fin n))) d (by simpa using hQ.card_pos) hfree'
      (fun v => by rw [degree_induce_eq]; exact hmin v v.property)
      (fun v => by rw [degree_induce_eq]; exact hmax v v.property)
    have hb : (d:ℝ) ≤ C * (Q.card:ℝ)^y := by simpa using hreg'
    have hpow : (Q.card:ℝ)^y ≤ (M.card:ℝ)^y :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hQM) hy.le
    apply le_trans ?_ (le_max_right _ _)
    apply le_of_mul_le_mul_right (a := (M.card:ℝ)^y) _ (Real.rpow_pos_of_pos hm' y)
    change D ≤ (8*C) * (M.card:ℝ)^y
    linarith [hb.trans (mul_le_mul_of_nonneg_left hpow hC.le)]
  have hfull := (hbound univ).trans (mul_le_mul_of_nonneg_right hAB (by positivity))
  rw [mass_univ, card_univ] at hfull
  linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]

end Erdos571.Work
