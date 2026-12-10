import Submission.Interfaces

/-!
# Regularizing a dense finite graph

Maximize the number of oriented edges divided by `|S|^(1+y)` over induced
vertex sets. In a maximizing set the vertices of unusually high degree have
small total incident edge mass: test them together with each part of an
equipartition. After their removal, pruning low degrees leaves a nonempty
almost regular induced graph, with the required degree-to-order ratio.
-/

namespace E571

open Finset

namespace RegularizeAux

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count edges from `s` to `t`, with orientation (and in `ℝ` for the estimates). -/
private def mass (s t : Finset V) : ℝ := (G.interedges s t).card

private def degIn (t : Finset V) (v : V) : ℕ := (t.filter (G.Adj v)).card

private theorem mass_sum (s t : Finset V) :
    mass G s t = ∑ v ∈ s, (degIn G t v : ℝ) := by
  unfold mass degIn
  rw [← Nat.cast_sum]
  congr 1
  simp only [SimpleGraph.interedges_def, card_filter, sum_product]

private theorem mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  have := G.symm
  exact congrArg Nat.cast (Rel.card_interedges_comm (r := G.Adj) s t)

private theorem mass_mono {s t u v : Finset V} (hs : s ⊆ u) (ht : t ⊆ v) :
    mass G s t ≤ mass G u v := by
  unfold mass
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

private theorem mass_le_mul (s t : Finset V) : mass G s t ≤ (s.card : ℝ) * t.card := by
  unfold mass
  exact_mod_cast G.card_interedges_le_mul s t

private theorem mass_univ [Fintype V] : mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  unfold mass
  rw [SimpleGraph.interedges_def, univ_product_univ]
  exact_mod_cast G.two_mul_card_edgeFinset.symm

/-- On deleting `z` one loses at most twice the mass going from `z` into `s`. -/
private theorem mass_delete [DecidableEq V] {s a z : Finset V} (ha : a ⊆ s)
    (hc : s ⊆ a ∪ z) : mass G s s ≤ mass G a a + 2 * mass G z s := by
  have cut (t : Finset V) : mass G s t ≤ mass G a t + mass G z t := by
    have hu : G.interedges (a ∪ z) t = G.interedges a t ∪ G.interedges z t := by
      ext e
      simp only [SimpleGraph.mem_interedges_iff, mem_union]
      tauto
    refine (mass_mono G hc (Subset.rfl : t ⊆ t)).trans ?_
    unfold mass
    rw [hu]
    exact_mod_cast card_union_le _ _
  have h₁ := cut s
  rw [mass_comm G a s] at h₁
  linarith [cut a, mass_mono G (Subset.rfl : z ⊆ z) ha]

/-- Maximal normalized edge mass. The normalization at the empty set is harmless. -/
private theorem maximizing_set [Fintype V] (y A : ℝ) (hA : 0 < A)
    (h : A * (Fintype.card V : ℝ) ^ (1+y) < G.edgeFinset.card) :
    ∃ (s : Finset V) (l : ℝ), s.Nonempty ∧ A < l ∧
      mass G s s = l * (s.card : ℝ) ^ (1+y) ∧
      ∀ t, mass G t t ≤ l * (t.card : ℝ) ^ (1+y) := by
  classical
  let q (s : Finset V) := mass G s s / (s.card : ℝ) ^ (1+y)
  have hq (s : Finset V) : mass G s s = q s * (s.card : ℝ) ^ (1+y) := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [q, mass]
    · exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hs.card_pos) _).ne').symm
  have hstart : A < q univ := by
    have h' : A * ((univ : Finset V).card : ℝ) ^ (1+y) < mass G univ univ := by
      rw [card_univ, mass_univ]
      linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
    exact lt_of_mul_lt_mul_right (h'.trans_eq (hq univ)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨s, _, hmax⟩ := univ.exists_max_image q univ_nonempty
  have hl := hstart.trans_le (hmax _ (mem_univ _))
  refine ⟨s, q s, ?_, hl, hq s, fun t ↦ (hq t).le.trans
    (mul_le_mul_of_nonneg_right (hmax t (mem_univ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [q, mass] at hl
    linarith
  · exact hs

/-- Numerical saving from testing a small exceptional set against `b` blocks. -/
private theorem block_saving {b m y l : ℝ} (hb : 0 < b) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hsave : 4 * (3 : ℝ) ^ (1+y) ≤ b ^ y) :
    b * (l * (3 * (m/b)) ^ (1+y)) ≤ l * m ^ (1+y) / 4 := by
  have hb' := Real.rpow_pos_of_pos hb y
  have hcoef : (3 : ℝ) ^ (1+y) / b ^ y ≤ 1/4 := (div_le_iff₀ hb').2 (by linarith)
  calc
    _ = l * m ^ (1+y) * ((3 : ℝ) ^ (1+y) / b ^ y) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (div_nonneg hm hb.le),
        Real.div_rpow hm hb.le, Real.rpow_add hb, Real.rpow_one]
      field_simp
    _ ≤ l * m ^ (1+y) * (1/4) := mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = _ := by ring

/-- A small vertex set cannot send much mass into a maximizing set `s`:
partition `s` into `b` parts and apply maximality to `z ∪ p` for each part `p`. -/
private theorem small_mass [DecidableEq V] {s z : Finset V} {b : ℕ} {y l : ℝ}
    (hy : 0 < y) (hb : 0 < b) (hbs : b ≤ s.card) (hl : 0 ≤ l)
    (hsave : 4 * (3 : ℝ) ^ (1+y) ≤ (b : ℝ) ^ y)
    (hz : (z.card : ℝ) ≤ (s.card : ℝ) / b)
    (hmax : ∀ t : Finset V, mass G t t ≤ l * (t.card : ℝ) ^ (1+y)) :
    mass G z s ≤ l * (s.card : ℝ) ^ (1+y) / 4 := by
  obtain ⟨P, heq, hP⟩ := Finpartition.exists_equipartition_card_eq s hb.ne' hbs
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hone : 1 ≤ (s.card : ℝ) / b := (one_le_div hb').2 (by exact_mod_cast hbs)
  have hpart (p) (hp : p ∈ P.parts) :
      mass G z p ≤ l * (3 * ((s.card : ℝ) / b)) ^ (1+y) := by
    have hcard := heq.card_part_le_average_add_one hp
    rw [hP] at hcard
    have hp' : (p.card : ℝ) ≤ (s.card : ℝ) / b + 1 := calc
      _ ≤ ((s.card / b : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      _ ≤ _ := by linarith [Nat.cast_div_le (α := ℝ) (m := s.card) (n := b)]
    have hu : ((z ∪ p).card : ℝ) ≤ 3 * ((s.card : ℝ) / b) := calc
      _ ≤ (z.card : ℝ) + p.card := by exact_mod_cast card_union_le z p
      _ ≤ _ := by linarith
    calc
      _ ≤ mass G (z ∪ p) (z ∪ p) := mass_mono G subset_union_left subset_union_right
      _ ≤ _ := (hmax _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hu (by linarith)) hl)
  calc
    _ = ∑ p ∈ P.parts, mass G z p := by
      unfold mass
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast (Rel.card_interedges_finpartition_right G.Adj z P)
    _ ≤ ∑ _p ∈ P.parts, l * (3 * ((s.card : ℝ) / b)) ^ (1+y) := sum_le_sum hpart
    _ = (b : ℝ) * (l * (3 * ((s.card : ℝ) / b)) ^ (1+y)) := by simp [hP]
    _ ≤ _ := block_saving hb' (by positivity) hl hsave

/-- The high-degree vertices occupy at most a `1/b` fraction by the degree sum.
The block estimate therefore shows that deleting them keeps half the mass. -/
private theorem remove_high {s : Finset V} {b : ℕ} {y l d : ℝ} (hy : 0 < y)
    (hb : 0 < b) (hbs : b ≤ s.card) (hl : 0 ≤ l) (hd : 0 < d)
    (hsave : 4 * (3 : ℝ) ^ (1+y) ≤ (b : ℝ) ^ y)
    (havg : mass G s s = d * s.card) (hdens : mass G s s = l * (s.card : ℝ) ^ (1+y))
    (hmax : ∀ t : Finset V, mass G t t ≤ l * (t.card : ℝ) ^ (1+y)) :
    ∃ a ⊆ s, mass G s s / 2 ≤ mass G a a ∧ ∀ v ∈ a, (degIn G s v : ℝ) ≤ b * d := by
  classical
  let z := s.filter (fun v ↦ (b : ℝ) * d < degIn G s v)
  have hz : z ⊆ s := filter_subset _ _
  have hmark : (z.card : ℝ) * ((b : ℝ) * d) ≤ mass G s s := calc
    _ = ∑ _v ∈ z, ((b : ℝ) * d) := by simp
    _ ≤ ∑ v ∈ z, (degIn G s v : ℝ) :=
      sum_le_sum (fun v hv ↦ (mem_filter.mp (show v ∈ z from hv)).2.le)
    _ = mass G z s := (mass_sum G z s).symm
    _ ≤ mass G s s := mass_mono G hz Subset.rfl
  have hsize : (z.card : ℝ) ≤ (s.card : ℝ) / b := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hb)).2
    apply le_of_mul_le_mul_right _ hd
    simpa only [mul_assoc, havg, mul_comm d (s.card : ℝ)] using hmark
  have hsmall := small_mass G hy hb hbs hl hsave hsize hmax
  have hcut := mass_delete G (a := s \ z) (z := z) sdiff_subset (sdiff_union_of_subset hz).ge
  refine ⟨s \ z, sdiff_subset, by linarith, ?_⟩
  intro v hv
  exact le_of_not_gt fun h ↦ (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)

/-- Low-degree pruning by maximizing the mass left over after charging `c`
per vertex. If deleting a vertex saved more than its incident mass, it
would increase this objective. -/
private theorem prune {s : Finset V} {c : ℝ} (h : c * s.card < mass G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t, c ≤ 2 * (degIn G t v : ℝ) := by
  classical
  let f (t : Finset V) := mass G t t - c * t.card
  obtain ⟨t, hts, hbest⟩ := s.powerset.exists_max_image f s.powerset_nonempty
  have hpos : 0 < f t := (sub_pos.mpr h).trans_le (hbest s (mem_powerset.mpr Subset.rfl))
  refine ⟨t, mem_powerset.mp hts, ?_, ?_⟩
  · rcases t.eq_empty_or_nonempty with rfl | ht
    · simp [f, mass] at hpos
    · exact ht
  · intro v hv
    have hdrop := hbest (t.erase v) (mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hts)))
    dsimp [f] at hdrop
    rw [cast_card_erase_of_mem hv] at hdrop
    have hc : t ⊆ t.erase v ∪ {v} := by
      rw [erase_eq, sdiff_union_of_subset (singleton_subset_iff.mpr hv)]
    have hcut := mass_delete G (erase_subset v t) hc
    rw [mass_sum G {v} t, sum_singleton] at hcut
    linarith

/-- In the induced core every degree is between `d/8` and `b*d`, where
`d = l * |s|^y` is the average degree on the original maximizing set. -/
private theorem regular_core {s : Finset V} {b : ℕ} {y l : ℝ} (hs : s.Nonempty) (hy : 0 < y)
    (hb : 0 < b) (hbl : (b : ℝ) < l) (hsave : 4 * (3 : ℝ) ^ (1+y) ≤ (b : ℝ) ^ y)
    (hdens : mass G s s = l * (s.card : ℝ) ^ (1+y))
    (hmax : ∀ t : Finset V, mass G t t ≤ l * (t.card : ℝ) ^ (1+y)) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v : t,
      l * (s.card : ℝ) ^ y ≤ 8 * (degIn G t v.val : ℝ) ∧
      (degIn G t v.val : ℝ) ≤ b * (l * (s.card : ℝ) ^ y) := by
  classical
  have hm : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hm₁ : 1 ≤ (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hl : 0 < l := (Nat.cast_pos.mpr hb).trans hbl
  let d := l * (s.card : ℝ) ^ y
  have hd : 0 < d := mul_pos hl (Real.rpow_pos_of_pos hm _)
  have havg : mass G s s = d * s.card := by
    rw [hdens, Real.rpow_add hm, Real.rpow_one]
    dsimp [d]
    ring
  have hlm : l ≤ s.card := by
    apply le_of_mul_le_mul_right _ hm
    calc
      l * (s.card : ℝ) ≤ l * (s.card : ℝ) ^ (1+y) := mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_one_le hm₁ (by linarith)) hl.le
      _ = mass G s s := hdens.symm
      _ ≤ _ := mass_le_mul G s s
  have hbs : b ≤ s.card := by exact_mod_cast hbl.le.trans hlm
  obtain ⟨a, has, hmass, hlo⟩ := remove_high G hy hb hbs hl.le hd hsave havg hdens hmax
  have hcharge : d/4 * a.card < mass G a a := calc
    _ ≤ d/4 * s.card := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card has) (by positivity)
    _ < (d * s.card) / 2 := by linarith [mul_pos hd hm]
    _ ≤ _ := by simpa only [havg] using hmass
  obtain ⟨t, hta, ht, hmin⟩ := prune G hcharge
  refine ⟨t, hta.trans has, ht, fun v ↦ ⟨?_, ?_⟩⟩
  · change d ≤ _
    linarith only [hmin v.val v.property]
  · calc
      _ ≤ (degIn G s v.val : ℝ) := by
        unfold degIn
        exact_mod_cast card_le_card (filter_subset_filter _ (hta.trans has))
      _ ≤ _ := hlo v.val (hta v.property)

private theorem induce_degree [Fintype V] [DecidableEq V] (t : Finset V) (v : t) :
    (G.induce (t : Set V)).degree v = degIn G t v.val := by
  unfold degIn
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_map (Function.Embedding.subtype (· ∈ (t : Set V)))]
  congr 1
  ext x
  simp [and_comm]

private theorem block_count {y : ℝ} (hy₀ : 0 < y) (hy₁ : y < 1) :
    ∃ b : ℕ, 0 < b ∧ 4 * (3 : ℝ) ^ (1+y) ≤ (b : ℝ) ^ y := by
  obtain ⟨b, h⟩ := exists_nat_gt ((36 : ℝ) ^ y⁻¹)
  have hb : 0 < (b : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).trans h
  refine ⟨b, by exact_mod_cast hb, ?_⟩
  calc
    _ ≤ 4 * (3 : ℝ) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
    _ = 36 := by norm_num
    _ ≤ _ := ((Real.rpow_inv_lt_iff_of_pos (by norm_num) hb.le hy₀).mp h).le

end RegularizeAux

open RegularizeAux

/-- Regular forcing at exponent `y` implies the unrestricted layout bound at the same exponent. -/
theorem layout_upper_of_regular_forces (H : Shape) (k : ℕ) (y : ℝ) (hy : 0 < y ∧ y < 1)
    (hreg : RegularForces H k y) : H.LayoutUpper k y := by
  classical
  obtain ⟨b, hb, hsave⟩ := block_count hy.1 hy.2
  obtain ⟨C, hC, force⟩ := hreg (8*b)
  let A : ℝ := (b : ℝ) + 8*C
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro V inst G dec h
  obtain ⟨s, l, hs, hl, hdens, hmax⟩ := maximizing_set G y A hA h
  have hbl : (b : ℝ) < l := by dsimp [A] at hl; linarith
  obtain ⟨t, hts, ht, hdeg⟩ := regular_core G hs hy.1 hb hbl hsave hdens hmax
  let I : SimpleGraph ↥t := G.induce (t : Set V)
  have : Nonempty ↥t := nonempty_coe_sort.mpr ht
  let d := l * (s.card : ℝ) ^ y
  have bounds (v : t) : d ≤ 8 * (I.degree v : ℝ) ∧ (I.degree v : ℝ) ≤ b * d := by
    have he : I.degree v = degIn G t v.val := induce_degree G t v
    rw [he]
    exact hdeg v
  obtain ⟨v, hv⟩ := I.exists_maximal_degree_vertex
  have ratio (w : t) : I.maxDegree ≤ (8*b) * I.degree w := by
    rw [hv]
    exact_mod_cast calc
      (I.degree v : ℝ) ≤ (b : ℝ) * d := (bounds v).2
      _ ≤ (b : ℝ) * (8 * (I.degree w : ℝ)) := mul_le_mul_of_nonneg_left (bounds w).1 hb'.le
      _ = (8 * (b : ℝ)) * I.degree w := by ring
  have hD : C * (Fintype.card ↥t : ℝ) ^ y < I.maxDegree := by
    rw [Fintype.card_coe, hv]
    have hC' : 8*C < l := by dsimp [A] at hl; linarith
    have h₁ : (8*C) * (s.card : ℝ) ^ y < d := mul_lt_mul_of_pos_right hC'
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs.card_pos) _)
    have h₂ : (t.card : ℝ) ^ y ≤ (s.card : ℝ) ^ y :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hts) hy.1.le
    linarith only [mul_le_mul_of_nonneg_left h₂ hC.le, h₁, (bounds v).1]
  obtain ⟨L⟩ := force ↥t I I.maxDegree I.degree_le_maxDegree ratio hD
  exact ⟨⟨L.f.trans (Function.Embedding.subtype _), L.cap_adj, L.path_adj⟩⟩

end E571
