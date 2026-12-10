import FormalConjecturesUtil

/-!
# Trimming a near-extremal linear graph

Use adjacency as incidence on two copies of the same vertex set. The ordered
pairs of *different* neighbors of different centers are disjoint. Their count
controls both the variance of the degrees about `√n` and the number of pairs
without a join. Isolating vertices above a prescribed degree threshold costs
little when this variance is small.
-/

namespace Cap713.OrderTrim

open Filter Finset SimpleGraph
open scoped Topology

noncomputable section

variable {n : ℕ}

private abbrev Linear (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b l m, G.Adj a l → G.Adj a m → G.Adj b l → G.Adj b m → a ≠ b → l = m

open scoped Classical in
private def missing (G : SimpleGraph (Fin n)) : ℕ :=
  #{p : Fin n × Fin n | ¬ ∃ l, G.Adj p.1 l ∧ G.Adj p.2 l}

open scoped Classical in
private abbrev mass (G : SimpleGraph (Fin n)) : ℝ := 2 * (#G.edgeFinset : ℝ)

open scoped Classical in
private lemma degree_sum (G : SimpleGraph (Fin n)) :
    ∑ v, (G.degree v : ℝ) = mass G := by
  unfold mass
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

open scoped Classical in
/-- Count ordered two-stars with distinct endpoints. The missing pairs here
include the diagonal: we only need the stars to be a subset of all joined pairs. -/
private lemma missing_add_second_le (G : SimpleGraph (Fin n)) (hlin : Linear G) :
    (missing G : ℝ) + ∑ v, (G.degree v : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + mass G := by
  let P (l : Fin n) := (G.neighborFinset l).offDiag
  let joined (p : Fin n × Fin n) := ∃ l, G.Adj p.1 l ∧ G.Adj p.2 l
  have ends {l : Fin n} {p : Fin n × Fin n} (hp : p ∈ P l) :
      G.Adj p.1 l ∧ G.Adj p.2 l ∧ p.1 ≠ p.2 := by
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hp
    exact ⟨((G.mem_neighborFinset _ _).mp hx).symm, ((G.mem_neighborFinset _ _).mp hy).symm, hxy⟩
  have disj : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint P := by
    intro l _ m _ hlm
    refine Finset.disjoint_left.mpr fun p hpl hpm ↦ ?_
    obtain ⟨hl₁, hl₂, hne⟩ := ends hpl
    obtain ⟨hm₁, hm₂, _⟩ := ends hpm
    exact hlm (hlin _ _ _ _ hl₁ hm₁ hl₂ hm₂ hne)
  have hsub : univ.biUnion P ⊆ univ.filter joined := by
    intro p hp
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨mem_univ _, l, (ends hl).1, (ends hl).2.1⟩
  have hstars : ∑ v, G.degree v ^ 2 = #(univ.biUnion P) + 2 * #G.edgeFinset := by
    rw [card_biUnion disj, ← G.sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    simp [P, sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hpartition : #(univ.filter joined) + missing G = n ^ 2 := by
    simpa only [missing, joined, card_univ, Fintype.card_prod, Fintype.card_fin, sq] using
      (card_filter_add_card_filter_not (s := univ) joined)
  have hcount := card_le_card hsub
  have h : missing G + ∑ v, G.degree v ^ 2 ≤ n ^ 2 + 2 * #G.edgeFinset := by omega
  unfold mass
  exact_mod_cast h

open scoped Classical in
private lemma variance_le (G : SimpleGraph (Fin n)) (hlin : Linear G) {q : ℝ}
    (hq : q ^ 2 = n) :
    ∑ v, ((G.degree v : ℝ) - q) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + mass G - 2 * q * mass G := by
  calc
    _ = ∑ v, ((G.degree v : ℝ) ^ 2 - (2 * q) * G.degree v + q ^ 2) :=
      sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ v, (G.degree v : ℝ) ^ 2) - 2 * q * mass G + (n : ℝ) * q ^ 2 := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, degree_sum]
      simp
    _ ≤ _ := by
      rw [hq]
      linarith only [missing_add_second_le G hlin, Nat.cast_nonneg (α := ℝ) (missing G)]

open scoped Classical in
/-- Cauchy--Schwarz in a form linear in the total degree, by taking the
supporting line to the square at `n * q`. -/
private lemma second_lower (G : SimpleGraph (Fin n)) (hn : 0 < n) (q : ℝ) :
    2 * q * mass G - (n : ℝ) * q ^ 2 ≤ ∑ v, (G.degree v : ℝ) ^ 2 := by
  have hCS := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v ↦ (G.degree v : ℝ))
  rw [degree_sum, card_univ, Fintype.card_fin] at hCS
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
  nlinarith only [hCS, sq_nonneg (mass G - n * q)]

open scoped Classical in
/-- Isolate a set of vertices on the original vertex type. Every removed edge
is charged to one or both endpoints in that set. -/
private lemma isolate (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    ∃ Y ≤ G, (∀ v ∈ s, Y.degree v = 0) ∧
      #G.edgeFinset ≤ #Y.edgeFinset + ∑ v ∈ s, G.degree v := by
  let E := s.biUnion fun v ↦ G.incidenceFinset v
  let Y := G.deleteEdges E
  let : DecidableRel Y.Adj := fun _ _ ↦ Classical.propDecidable _
  refine ⟨Y, G.deleteEdges_le (E : Set (Sym2 (Fin n))), ?_, ?_⟩
  · intro v hv
    apply (Y.degree_eq_zero v).mpr
    intro w h
    obtain ⟨ha, he⟩ := deleteEdges_adj.mp h
    exact he (mem_biUnion.mpr ⟨v, hv, (G.mem_incidenceFinset v _).mpr
      (G.mk'_mem_incidenceSet_left_iff.mpr ha)⟩)
  · have hE : E.card ≤ ∑ v ∈ s, G.degree v := by
      simpa only [card_incidenceFinset_eq_degree, E] using
        (card_biUnion_le (s := s) (t := fun v ↦ G.incidenceFinset v))
    rw [show Y.edgeFinset = G.edgeFinset \ E from G.edgeFinset_deleteEdges E]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hE _)

/-- Above the cutoff, degree mass (weighted by `q`) can be paid for with
squared deviation. The constant depends on the relative cutoff, not on `n`. -/
private lemma tail_point {η q d : ℝ} (hη : 0 < η) (hq : 0 ≤ q) (h : (1 + η) * q < d) :
    q * d ≤ ((1 + η) / η ^ 2) * (d - q) ^ 2 := by
  have h₁ : η * q ≤ d - q := by linarith only [h]
  have he : 0 ≤ d - q := (mul_nonneg hη.le hq).trans h₁
  have hd : 0 ≤ d := by linarith only [he, hq]
  have h₂ : η * d ≤ (1 + η) * (d - q) := by linarith only [h]
  have hprod := mul_le_mul h₁ h₂ (mul_nonneg hη.le hd) he
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  linarith only [hprod]

open scoped Classical in
/-- A finite trimming estimate. With `q = √n` and `s = 2e(G)`, the budget
`2n² + s - 2qs` bounds the original degree variance. After imposing the
relative cutoff `1 + η`, only a constant multiple of that budget is needed
to cover *all* ordered pairs without a join. -/
theorem exists_trim_bound (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hlin : ∀ a b l m, G.Adj a l → G.Adj a m → G.Adj b l → G.Adj b m → a ≠ b → l = m)
    (η : ℝ) (hη : 0 < η) :
    ∃ Y ≤ G, (∀ v, (Y.degree v : ℝ) ≤ (1 + η) * Real.sqrt n) ∧
      (#{p : Fin n × Fin n | ¬ ∃ l, Y.Adj p.1 l ∧ Y.Adj p.2 l} : ℝ) ≤
        (1 + 4 * ((1 + η) / η ^ 2)) *
          (2 * (n : ℝ) ^ 2 + 2 * #G.edgeFinset - 2 * Real.sqrt n * (2 * #G.edgeFinset)) := by
  let q := Real.sqrt n
  let K := (1 + η) / η ^ 2
  let B := 2 * (n : ℝ) ^ 2 + mass G - 2 * q * mass G
  let bad := univ.filter fun v ↦ (1 + η) * q < (G.degree v : ℝ)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq₂ : q ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hV : ∑ v, ((G.degree v : ℝ) - q) ^ 2 ≤ B := variance_le G hlin hq₂
  have htail : q * (∑ v ∈ bad, (G.degree v : ℝ)) ≤ K * B := calc
    _ = ∑ v ∈ bad, q * (G.degree v : ℝ) := mul_sum _ _ _
    _ ≤ ∑ v ∈ bad, K * ((G.degree v : ℝ) - q) ^ 2 :=
      sum_le_sum fun v hv ↦ tail_point hη hq (mem_filter.mp hv).2
    _ = K * ∑ v ∈ bad, ((G.degree v : ℝ) - q) ^ 2 := (mul_sum _ _ _).symm
    _ ≤ K * ∑ v, ((G.degree v : ℝ) - q) ^ 2 := mul_le_mul_of_nonneg_left
      (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) hK
    _ ≤ K * B := mul_le_mul_of_nonneg_left hV hK
  obtain ⟨Y, hYG, hiso, hcharge⟩ := isolate G bad
  refine ⟨Y, hYG, ?_, ?_⟩
  · intro v
    change (Y.degree v : ℝ) ≤ (1 + η) * q
    by_cases hv : v ∈ bad
    · rw [hiso v hv, Nat.cast_zero]; positivity
    · have hu : (G.degree v : ℝ) ≤ (1 + η) * q :=
        le_of_not_gt fun h ↦ hv (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (Nat.cast_le.mpr (degree_le_of_le hYG)).trans hu
  · have he : (#G.edgeFinset : ℝ) ≤ #Y.edgeFinset + ∑ v ∈ bad, (G.degree v : ℝ) := by
      exact_mod_cast hcharge
    have hloss : mass G ≤ mass Y + 2 * ∑ v ∈ bad, (G.degree v : ℝ) := by
      dsimp only [mass]; linarith only [he]
    have hmono : mass Y ≤ mass G := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (edgeFinset_mono hYG))) (by norm_num)
    have hlinY : Linear Y := fun a b l m h₁ h₂ h₃ h₄ ↦
      hlin a b l m (hYG h₁) (hYG h₂) (hYG h₃) (hYG h₄)
    have hcount := missing_add_second_le Y hlinY
    have hlow := second_lower Y hn q
    rw [hq₂] at hlow
    change (missing Y : ℝ) ≤ (1 + 4 * K) * B
    calc
      _ ≤ 2 * (n : ℝ) ^ 2 + mass G - 2 * q * mass Y := by
        linarith only [hcount, hlow, hmono]
      _ ≤ B + 4 * (q * ∑ v ∈ bad, (G.degree v : ℝ)) := by
        dsimp only [B]; linarith only [mul_le_mul_of_nonneg_left hloss hq]
      _ ≤ _ := by linarith only [htail]

private lemma rpow_three_halves (m : ℕ) :
    (m : ℝ) ^ (3 / 2 : ℝ) = m * Real.sqrt m := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma budget_factor (s : ℝ) {q N : ℝ} (hq : q ≠ 0) (hsq : q ^ 2 = N) :
    2 * N ^ 2 + s - 2 * q * s =
      (2 + (s / (N * q)) / q - 2 * (s / (N * q))) * N ^ 2 := by
  subst N
  field_simp [hq]

open scoped Classical in
/-- A sequence of ordinary linear graphs with `2e / n^(3/2) → 1` eventually
admits a spanning subgraph with degree cap `w ≈ √n` and at most `δ n²`
missing ordered joins. No regularity or bipartition of the host is assumed. -/
theorem eventually_exists_trim (n : ℕ → ℕ) (X : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop)
    (hlin : ∀ i a b l m, (X i).Adj a l → (X i).Adj a m → (X i).Adj b l → (X i).Adj b m →
      a ≠ b → l = m)
    (hdens : Tendsto (fun i ↦ (2 : ℝ) * (X i).edgeFinset.card / (n i : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 1)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ Y ≤ X i, ∃ w : ℕ, 0 < w ∧
      Real.sqrt (n i) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (1 + δ) * Real.sqrt (n i) ∧
      (∀ v, Y.degree v ≤ w) ∧
      (#{p : Fin (n i) × Fin (n i) | ¬ ∃ L, Y.Adj p.1 L ∧ Y.Adj p.2 L} : ℝ) ≤
        δ * (n i : ℝ) ^ 2 := by
  let q (i : ℕ) := Real.sqrt (n i)
  let ρ (i : ℕ) := mass (X i) / ((n i : ℝ) * q i)
  let η := δ / 2
  let C := 1 + 4 * ((1 + η) / η ^ 2)
  have hη : 0 < η := half_pos hδ
  have hq : Tendsto q atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    simpa only [ρ, q, mass, rpow_three_halves] using hdens
  -- The finite budget, divided by n², is `2 + ρ/q - 2ρ`.
  have herr : Tendsto (fun i ↦ C * (2 + ρ i / q i - 2 * ρ i)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).add (hρ.div_atTop hq)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hρ)
    simpa using ((tendsto_const_nhds (x := C)).mul h)
  have hlarge : ∀ᶠ i in atTop, 1 ≤ η * q i := (hq.const_mul_atTop hη).eventually_ge_atTop 1
  filter_upwards [(tendsto_order.mp herr).2 δ hδ, hlarge, hn.eventually_ge_atTop 1]
    with i hi hround hn'
  have hqi : 0 < q i := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn')
  have hq₂ : q i ^ 2 = (n i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨Y, hsub, hdeg, hmiss⟩ := exists_trim_bound (X i) hn' (hlin i) η hη
  let w := ⌈(1 + η) * q i⌉₊
  have hpos : 0 < (1 + η) * q i := mul_pos (by linarith only [hη]) hqi
  have hceil : (1 + η) * q i ≤ (w : ℝ) := Nat.le_ceil _
  refine ⟨Y, hsub, w, Nat.ceil_pos.mpr hpos, ?_, ?_, ?_, ?_⟩
  · exact (show q i ≤ (1 + η) * q i by linarith only [mul_nonneg hη.le hqi.le]).trans hceil
  · calc
      (w : ℝ) ≤ (1 + η) * q i + 1 := (Nat.ceil_lt_add_one hpos.le).le
      _ ≤ (1 + δ) * q i := by dsimp only [η] at hround ⊢; linarith only [hround]
  · exact fun v ↦ Nat.cast_le.mp ((hdeg v).trans hceil)
  · calc
      _ ≤ C * (2 * (n i : ℝ) ^ 2 + mass (X i) - 2 * q i * mass (X i)) := hmiss
      _ = (C * (2 + ρ i / q i - 2 * ρ i)) * (n i : ℝ) ^ 2 := by
        rw [budget_factor (mass (X i)) hqi.ne' hq₂, mul_assoc]
      _ ≤ δ * (n i : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)

end

end Cap713.OrderTrim
