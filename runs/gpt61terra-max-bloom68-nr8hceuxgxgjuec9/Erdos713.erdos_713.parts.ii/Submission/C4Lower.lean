import Mathlib

/-!
# A C4-free incidence graph and an extremal lower bound

For a finite field K, use K² for both the points and the nonvertical affine
lines.  A point (x,y) is incident to a line (m,b) if y = m*x+b.  The sum
of these two copies of K² is the vertex set.
-/

open SimpleGraph

namespace Erdos713.C4Lower

abbrev Vertex (K : Type*) := (K × K) ⊕ (K × K)

/-- The (undirected, bipartite) affine point-line incidence graph. -/
def incidenceGraph (K : Type*) [Field K] : SimpleGraph (Vertex K) where
  Adj v w := match v, w with
    | Sum.inl p, Sum.inr l => p.2 = l.1 * p.1 + l.2
    | Sum.inr l, Sum.inl p => p.2 = l.1 * p.1 + l.2
    | _, _ => False
  symm.symm := by
    intro v w h
    cases v <;> cases w <;> simp_all
  loopless.irrefl := by
    intro v
    cases v <;> simp

@[simp] theorem adj_point_line {K : Type*} [Field K] (p l : K × K) :
    (incidenceGraph K).Adj (Sum.inl p) (Sum.inr l) ↔
      p.2 = l.1 * p.1 + l.2 := Iff.rfl

@[simp] theorem adj_line_point {K : Type*} [Field K] (p l : K × K) :
    (incidenceGraph K).Adj (Sum.inr l) (Sum.inl p) ↔
      p.2 = l.1 * p.1 + l.2 := Iff.rfl

@[simp] theorem not_adj_points {K : Type*} [Field K] (p q : K × K) :
    ¬ (incidenceGraph K).Adj (Sum.inl p) (Sum.inl q) := id

@[simp] theorem not_adj_lines {K : Type*} [Field K] (l k : K × K) :
    ¬ (incidenceGraph K).Adj (Sum.inr l) (Sum.inr k) := id

/-- Two distinct points lie on at most one nonvertical affine line. -/
theorem line_unique {K : Type*} [Field K] {p q l k : K × K} (hpq : p ≠ q)
    (hpl : p.2 = l.1 * p.1 + l.2) (hql : q.2 = l.1 * q.1 + l.2)
    (hpk : p.2 = k.1 * p.1 + k.2) (hqk : q.2 = k.1 * q.1 + k.2) : l = k := by
  have hx : p.1 ≠ q.1 := by
    intro he
    apply hpq
    apply Prod.ext he
    calc
      p.2 = l.1 * p.1 + l.2 := hpl
      _ = l.1 * q.1 + l.2 := by rw [he]
      _ = q.2 := hql.symm
  have hm : (l.1 - k.1) * (p.1 - q.1) = 0 := by
    linear_combination -hpl + hql + hpk - hqk
  have hsl : l.1 = k.1 := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hx))
  apply Prod.ext hsl
  have h : l.1 * p.1 + l.2 = k.1 * p.1 + k.2 := hpl.symm.trans hpk
  rw [hsl] at h
  exact add_left_cancel h

/-- The incidence graph contains no (not-necessarily-induced) copy of C4. -/
theorem incidenceGraph_C4_free {K : Type*} [Field K] :
    (cycleGraph 4).Free (incidenceGraph K) := by
  intro ⟨f⟩
  have e01 : (incidenceGraph K).Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
  have e12 : (incidenceGraph K).Adj (f 1) (f 2) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
  have e23 : (incidenceGraph K).Adj (f 2) (f 3) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
  have e30 : (incidenceGraph K).Adj (f 3) (f 0) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)
  have h02 : f 0 ≠ f 2 := by
    intro h
    have h' : (0 : Fin 4) = 2 := f.injective h
    exact (by decide : (0 : Fin 4) ≠ 2) h'
  have h13 : f 1 ≠ f 3 := by
    intro h
    have h' : (1 : Fin 4) = 3 := f.injective h
    exact (by decide : (1 : Fin 4) ≠ 3) h'
  cases h0 : f 0 with
  | inl p =>
    cases h1 : f 1 with
    | inl p' => simp [h0, h1] at e01
    | inr l =>
      cases h2 : f 2 with
      | inr l' => simp [h1, h2] at e12
      | inl q =>
        cases h3 : f 3 with
        | inl q' => simp [h2, h3] at e23
        | inr k =>
          have hpq : p ≠ q := by simpa [h0, h2] using h02
          have hlk : l ≠ k := by simpa [h1, h3] using h13
          apply hlk
          exact line_unique hpq (by simpa [h0, h1] using e01)
            (by simpa [h1, h2] using e12)
            (by simpa [h3, h0] using e30)
            (by simpa [h2, h3] using e23)
  | inr l =>
    cases h1 : f 1 with
    | inr l' => simp [h0, h1] at e01
    | inl p =>
      cases h2 : f 2 with
      | inl p' => simp [h1, h2] at e12
      | inr k =>
        cases h3 : f 3 with
        | inr k' => simp [h2, h3] at e23
        | inl q =>
          have hpq : p ≠ q := by simpa [h1, h3] using h13
          have hlk : l ≠ k := by simpa [h0, h2] using h02
          apply hlk
          exact line_unique hpq (by simpa [h0, h1] using e01)
            (by simpa [h3, h0] using e30)
            (by simpa [h1, h2] using e12)
            (by simpa [h2, h3] using e23)

/-- In walk terminology, the graph has no cycle of length four. -/
theorem incidenceGraph_no_four_cycle {K : Type*} [Field K] :
    ¬ ∃ (v : Vertex K) (w : (incidenceGraph K).Walk v v), w.IsCycle ∧ w.length = 4 := by
  intro h
  apply incidenceGraph_C4_free (K := K)
  exact (SimpleGraph.cycleGraph_isContained_iff (by norm_num)).2 h

/-- Each edge is uniquely specified by x, slope m, and intercept b. -/
noncomputable def tripleToEdge {K : Type*} [Field K] (t : K × K × K) :
    (incidenceGraph K).edgeSet := by
  let x := t.1
  let m := t.2.1
  let b := t.2.2
  exact ⟨s(Sum.inl (x, m * x + b), Sum.inr (m, b)), by simp⟩

theorem tripleToEdge_injective {K : Type*} [Field K] :
    Function.Injective (tripleToEdge (K := K)) := by
  rintro ⟨x, m, b⟩ ⟨x', m', b'⟩ h
  have h' := congrArg Subtype.val h
  simp only [tripleToEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, false_and, or_false, Prod.mk.injEq] at h'
  rcases h' with ⟨⟨rfl, _⟩, ⟨rfl, rfl⟩⟩
  rfl

theorem tripleToEdge_surjective {K : Type*} [Field K] :
    Function.Surjective (tripleToEdge (K := K)) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    cases u with
    | inl p =>
      cases v with
      | inl q => exact (not_adj_points p q he).elim
      | inr l =>
        refine ⟨(p.1, l.1, l.2), ?_⟩
        apply Subtype.ext
        have hp : (p.1, l.1 * p.1 + l.2) = p := Prod.ext rfl (adj_point_line p l |>.mp he).symm
        simp [tripleToEdge, hp]
    | inr l =>
      cases v with
      | inr k => exact (not_adj_lines l k he).elim
      | inl p =>
        refine ⟨(p.1, l.1, l.2), ?_⟩
        apply Subtype.ext
        have hp : (p.1, l.1 * p.1 + l.2) = p := Prod.ext rfl (adj_line_point p l |>.mp he).symm
        simp [tripleToEdge, hp, Sym2.eq_swap]

open scoped Classical in
/-- The graph has precisely |K|³ edges. -/
theorem incidenceGraph_edge_card (K : Type*) [Field K] [Fintype K] :
    (incidenceGraph K).edgeFinset.card = (Fintype.card K)^3 := by
  classical
  rw [SimpleGraph.edgeFinset_card]
  have h := Fintype.card_congr (Equiv.ofBijective (tripleToEdge (K := K))
    ⟨tripleToEdge_injective, tripleToEdge_surjective⟩)
  simp only [Fintype.card_prod] at h
  rw [← h]
  ring

/-- The two sides each contain |K|² vertices. -/
theorem vertex_card (K : Type*) [Fintype K] :
    Fintype.card (Vertex K) = 2 * (Fintype.card K)^2 := by
  simp only [Vertex, Fintype.card_sum, Fintype.card_prod]
  ring

/-- The incidence graph is bipartite, with points and lines as the parts. -/
theorem incidenceGraph_bipartite {K : Type*} [Field K] :
    (incidenceGraph K).IsBipartite := by
  apply (SimpleGraph.isBipartite_iff_exists_isBipartiteWith).2
  refine ⟨Set.range (Sum.inl : (K × K) → Vertex K),
    Set.range (Sum.inr : (K × K) → Vertex K), ?_⟩
  constructor
  · apply Set.disjoint_left.2
    rintro v ⟨p, rfl⟩ ⟨l, hl⟩
    cases hl
  · intro v w h
    cases v with
    | inl p =>
      cases w with
      | inl q => exact (not_adj_points p q h).elim
      | inr l => exact Or.inl ⟨⟨p, rfl⟩, ⟨l, rfl⟩⟩
    | inr l =>
      cases w with
      | inl p => exact Or.inr ⟨⟨l, rfl⟩, ⟨p, rfl⟩⟩
      | inr k => exact (not_adj_lines l k h).elim

open scoped Classical in
/-- For prime p the explicit ZMod p incidence graph has the advertised sizes and is C4-free. -/
theorem zmod_incidence_graph (p : ℕ) [Fact p.Prime] :
    Fintype.card (Vertex (ZMod p)) = 2 * p^2 ∧
    (incidenceGraph (ZMod p)).edgeFinset.card = p^3 ∧
    (cycleGraph 4).Free (incidenceGraph (ZMod p)) ∧
    (incidenceGraph (ZMod p)).IsBipartite := by
  refine ⟨?_, ?_, incidenceGraph_C4_free, incidenceGraph_bipartite⟩
  · simpa using vertex_card (ZMod p)
  · simpa using incidenceGraph_edge_card (ZMod p)

open scoped Classical in
/-- The incidence construction, transported to the `Fin` vertex type used in the specification. -/
theorem exists_fin_incidence_graph (p : ℕ) (hp : p.Prime) :
    ∃ G : SimpleGraph (Fin (2 * p^2)), (cycleGraph 4).Free G ∧
      G.edgeFinset.card = p^3 ∧ G.IsBipartite := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card (Vertex (ZMod p)) = 2 * p^2 := by
    simpa using vertex_card (ZMod p)
  let e := Fintype.equivFinOfCardEq hc
  let G := incidenceGraph (ZMod p)
  let : DecidableRel (G.map e).Adj := fun _ _ => Classical.propDecidable _
  refine ⟨G.map e, ?_, ?_, ?_⟩
  · exact (SimpleGraph.free_congr_right (SimpleGraph.Iso.map e G)).mp incidenceGraph_C4_free
  · calc
      (G.map e).edgeFinset.card = G.edgeFinset.card :=
        (SimpleGraph.Iso.card_edgeFinset_eq (SimpleGraph.Iso.map e G)).symm
      _ = p^3 := by simpa [G] using incidenceGraph_edge_card (ZMod p)
  · exact SimpleGraph.Colorable.map e.toEmbedding incidenceGraph_bipartite

/-- The prime-field construction gives an extremal-number lower bound, with no padding. -/
theorem extremalNumber_lower_prime (p : ℕ) (hp : p.Prime) :
    p^3 ≤ extremalNumber (2 * p^2) (cycleGraph 4) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h := SimpleGraph.card_edgeFinset_le_extremalNumber
    (G := incidenceGraph (ZMod p)) (H := cycleGraph 4) incidenceGraph_C4_free
  simpa only [incidenceGraph_edge_card, vertex_card, ZMod.card] using h

/-- A convenient rational lower-bound constant for the incidence construction. -/
theorem rpow_three_halves_bound (x : ℝ) (hx : 0 ≤ x) :
    (2 * x^2) ^ ((3 : ℝ) / 2) ≤ 4 * x^3 := by
  have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
    calc
      (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have heq : (2 * x^2) ^ ((3 : ℝ) / 2) =
      (2 : ℝ) ^ ((3 : ℝ) / 2) * x^3 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg x)]
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
    norm_num
  rw [heq]
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hx _)

/-- On prime squares, ex(n,C4) is at least one quarter of n^(3/2). -/
theorem extremalNumber_lower_prime_real (p : ℕ) (hp : p.Prime) :
    (1 / 4 : ℝ) * ((2 * p^2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
      (extremalNumber (2 * p^2) (cycleGraph 4) : ℝ) := by
  have hnat : (p : ℝ)^3 ≤ (extremalNumber (2 * p^2) (cycleGraph 4) : ℝ) := by
    exact_mod_cast extremalNumber_lower_prime p hp
  have hpow := rpow_three_halves_bound (p : ℝ) (by positivity)
  push_cast
  linarith

/-- The prime-square orders are unbounded, with the same fixed lower-bound constant. -/
theorem extremalNumber_lower_unbounded (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N ≤ 2 * p^2 ∧
      (1 / 4 : ℝ) * ((2 * p^2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
        (extremalNumber (2 * p^2) (cycleGraph 4) : ℝ) := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p, hp, ?_, extremalNumber_lower_prime_real p hp⟩
  nlinarith [hp.two_le]

open Filter Asymptotics

/-- The unbounded lower bound rules out little-o of n^(3/2). -/
theorem extremalNumber_not_littleO :
    ¬ Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  intro h
  have hbound := h.bound (c := (1 / 8 : ℝ)) (by norm_num)
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨N, hN⟩ := hbound
  obtain ⟨p, hp, hpN, hlow⟩ := extremalNumber_lower_unbounded N
  have hpos : 0 < (((2 * p^2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
    apply Real.rpow_pos_of_pos
    have hp0 : 0 < p := hp.pos
    exact_mod_cast (show 0 < 2 * p^2 by positivity)
  have hhigh := hN (2 * p^2) hpN
  simp only [Real.norm_eq_abs] at hhigh
  rw [abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (extremalNumber (2 * p^2) (cycleGraph 4) : ℝ)),
    abs_of_pos hpos] at hhigh
  linarith

/-- Natural-number samples of a smaller power are little-o of a larger power. -/
theorem nat_rpow_isLittleO_of_lt {a b : ℝ} (hab : a < b) :
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (n : ℝ)^a) (fun n : ℕ => (n : ℝ)^b) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(b-a))) atTop (nhds (0 : ℝ)) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ)^b = 0 → (n : ℝ)^a = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn hz
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact ((Real.rpow_pos_of_pos hn' b).ne' hz).elim
  apply (Asymptotics.isLittleO_iff_tendsto' hne).2
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_sub hn' a b]
  congr 1
  ring

/-- Any asymptotic exact power for ex(n,C4) has exponent at least 3/2.
No assumption on the coefficient is needed. -/
theorem exponent_ge_three_halves (α c : ℝ)
    (hequiv : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ))
      (fun n : ℕ => c * (n : ℝ)^α)) :
    (3 : ℝ) / 2 ≤ α := by
  by_contra h
  have hα : α < (3 : ℝ) / 2 := lt_of_not_ge h
  have hpowers := (nat_rpow_isLittleO_of_lt hα).const_mul_left c
  exact extremalNumber_not_littleO (hequiv.trans_isLittleO hpowers)

/-- The four-cycle has exactly four edges. -/
theorem cycleGraph_four_edge_card : (cycleGraph 4).edgeFinset.card = 4 := by
  decide

/-- C4 meets the nondegeneracy assumptions in the Erdős 713 statement. -/
theorem cycleGraph_four_conditions :
    (cycleGraph 4).IsBipartite ∧ 2 ≤ (cycleGraph 4).edgeFinset.card := by
  constructor
  · simpa using (cycleGraph.bicoloring_of_even 4 (by decide)).colorable
  · rw [cycleGraph_four_edge_card]
    decide

/-- Even an O(n^α) upper bound would force α ≥ 3/2. -/
theorem exponent_ge_three_halves_of_isBigO (α : ℝ)
    (hbig : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ))
      (fun n : ℕ => (n : ℝ)^α)) :
    (3 : ℝ) / 2 ≤ α := by
  by_contra h
  have hα : α < (3 : ℝ) / 2 := lt_of_not_ge h
  exact extremalNumber_not_littleO (hbig.trans_isLittleO (nat_rpow_isLittleO_of_lt hα))

end Erdos713.C4Lower
