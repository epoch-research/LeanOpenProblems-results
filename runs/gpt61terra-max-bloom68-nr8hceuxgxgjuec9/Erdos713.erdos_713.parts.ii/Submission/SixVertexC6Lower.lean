import Submission.C4Lower
import Submission.C4Upper

/-!
# A girth-eight algebraic incidence construction

Over a field `K`, take two copies of `K³`: points `(x,y,z)` and lines
`(m,b,c)`.  Join them when `y = m*x+b` and `z = m*x²+c`.  The graph has
`2|K|³` vertices and `|K|⁴` edges and contains no six-cycle.  This is an
affine polynomial presentation of a classical girth-eight construction.  The
proof is self-contained: three successive point-line incidences force two
consecutive line slopes to agree.

For context, the Füredi--Simonovits survey arXiv:1306.5167, sections on
`C₆`, attributes related girth-eight constructions to Benson and Singleton,
and records the Bondy--Simonovits upper bound.  The latter is not assumed.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos713SixVertexC6

abbrev Triple (K : Type*) := K × K × K
abbrev Vertex (K : Type*) := Triple K ⊕ Triple K

/-- Polynomial point-line incidence, undirected by swapping the two sides. -/
def graph (K : Type*) [Field K] : SimpleGraph (Vertex K) where
  Adj v w := match v, w with
    | .inl p, .inr l => p.2.1 = l.1 * p.1 + l.2.1 ∧ p.2.2 = l.1 * p.1^2 + l.2.2
    | .inr l, .inl p => p.2.1 = l.1 * p.1 + l.2.1 ∧ p.2.2 = l.1 * p.1^2 + l.2.2
    | _, _ => False
  symm.symm := by intro v w h; cases v <;> cases w <;> simp_all
  loopless.irrefl := by intro v; cases v <;> simp

@[simp] theorem adj_point_line {K : Type*} [Field K] (p l : Triple K) :
    (graph K).Adj (.inl p) (.inr l) ↔
      p.2.1 = l.1 * p.1 + l.2.1 ∧ p.2.2 = l.1 * p.1^2 + l.2.2 := Iff.rfl

@[simp] theorem adj_line_point {K : Type*} [Field K] (p l : Triple K) :
    (graph K).Adj (.inr l) (.inl p) ↔
      p.2.1 = l.1 * p.1 + l.2.1 ∧ p.2.2 = l.1 * p.1^2 + l.2.2 := Iff.rfl

@[simp] theorem not_adj_points {K : Type*} [Field K] (p q : Triple K) :
    ¬ (graph K).Adj (.inl p) (.inl q) := id

@[simp] theorem not_adj_lines {K : Type*} [Field K] (l m : Triple K) :
    ¬ (graph K).Adj (.inr l) (.inr m) := id

/-- Distinct points incident with the same line have different first coordinates. -/
theorem point_first_ne {K : Type*} [Field K] {p q l : Triple K} (hpq : p ≠ q)
    (hp : (graph K).Adj (.inl p) (.inr l))
    (hq : (graph K).Adj (.inl q) (.inr l)) : p.1 ≠ q.1 := by
  intro he
  apply hpq
  apply Prod.ext he
  apply Prod.ext
  · calc
      p.2.1 = l.1 * p.1 + l.2.1 := hp.1
      _ = l.1 * q.1 + l.2.1 := by rw [he]
      _ = q.2.1 := hq.1.symm
  · calc
      p.2.2 = l.1 * p.1^2 + l.2.2 := hp.2
      _ = l.1 * q.1^2 + l.2.2 := by rw [he]
      _ = q.2.2 := hq.2.symm

/-- Lines with the same slope through a fixed point coincide. -/
theorem line_eq_of_slope_and_point {K : Type*} [Field K] {p l m : Triple K}
    (hs : l.1 = m.1) (hl : (graph K).Adj (.inl p) (.inr l))
    (hm : (graph K).Adj (.inl p) (.inr m)) : l = m := by
  apply Prod.ext hs
  apply Prod.ext
  · have h : l.1 * p.1 + l.2.1 = m.1 * p.1 + m.2.1 := hl.1.symm.trans hm.1
    rw [hs] at h
    exact add_left_cancel h
  · have h : l.1 * p.1^2 + l.2.2 = m.1 * p.1^2 + m.2.2 := hl.2.symm.trans hm.2
    rw [hs] at h
    exact add_left_cancel h

/-- Two distinct points cannot be joined by two distinct lines. -/
theorem no_incidence_rectangle {K : Type*} [Field K] {p q l m : Triple K}
    (hpq : p ≠ q) (hlm : l ≠ m)
    (hpl : (graph K).Adj (.inl p) (.inr l))
    (hql : (graph K).Adj (.inl q) (.inr l))
    (hpm : (graph K).Adj (.inl p) (.inr m))
    (hqm : (graph K).Adj (.inl q) (.inr m)) : False := by
  have hpqX := point_first_ne hpq hpl hql
  have hprod : (l.1 - m.1) * (p.1 - q.1) = 0 := by
    linear_combination -hpl.1 + hql.1 + hpm.1 - hqm.1
  have hs : l.1 = m.1 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hpqX)
  exact hlm (line_eq_of_slope_and_point hs hpl hpm)

/-- The polynomial incidence graph is also `C₄`-free over every field. -/
theorem graph_C4_free {K : Type*} [Field K] : (cycleGraph 4).Free (graph K) := by
  intro ⟨f⟩
  have e01 : (graph K).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have e12 : (graph K).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have e23 : (graph K).Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have e30 : (graph K).Adj (f 3) (f 0) := f.toHom.map_adj (by decide)
  have hne (i j : Fin 4) (hij : i ≠ j) : f i ≠ f j := by
    intro h
    exact hij (f.injective h)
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
        | inr m =>
          have hpq : p ≠ q := by simpa [h0, h2] using hne 0 2 (by decide)
          have hlm : l ≠ m := by simpa [h1, h3] using hne 1 3 (by decide)
          exact no_incidence_rectangle hpq hlm
            (by simpa [h0, h1] using e01)
            (by simpa [h1, h2] using e12.symm)
            (by simpa [h3, h0] using e30.symm)
            (by simpa [h2, h3] using e23)
  | inr l =>
    cases h1 : f 1 with
    | inr l' => simp [h0, h1] at e01
    | inl p =>
      cases h2 : f 2 with
      | inl p' => simp [h1, h2] at e12
      | inr m =>
        cases h3 : f 3 with
        | inr m' => simp [h2, h3] at e23
        | inl q =>
          have hpq : p ≠ q := by simpa [h1, h3] using hne 1 3 (by decide)
          have hlm : l ≠ m := by simpa [h0, h2] using hne 0 2 (by decide)
          exact no_incidence_rectangle hpq hlm
            (by simpa [h0, h1] using e01.symm)
            (by simpa [h3, h0] using e30)
            (by simpa [h1, h2] using e12)
            (by simpa [h2, h3] using e23.symm)

/-- Three successive point pairs cannot be joined by three distinct lines.
This polynomial identity works in every characteristic. -/
theorem no_incidence_triangle {K : Type*} [Field K] {p q r l m k : Triple K}
    (hpq : p ≠ q) (hqr : q ≠ r) (hlm : l ≠ m)
    (hpl : (graph K).Adj (.inl p) (.inr l))
    (hql : (graph K).Adj (.inl q) (.inr l))
    (hqm : (graph K).Adj (.inl q) (.inr m))
    (hrm : (graph K).Adj (.inl r) (.inr m))
    (hrk : (graph K).Adj (.inl r) (.inr k))
    (hpk : (graph K).Adj (.inl p) (.inr k)) : False := by
  have hpqX : p.1 ≠ q.1 := point_first_ne hpq hpl hql
  have hqrX : q.1 ≠ r.1 := point_first_ne hqr hqm hrm
  have h1 : l.1 * (p.1 - q.1) + m.1 * (q.1 - r.1) + k.1 * (r.1 - p.1) = 0 := by
    linear_combination -hpl.1 + hql.1 - hqm.1 + hrm.1 - hrk.1 + hpk.1
  have h2 : l.1 * (p.1^2 - q.1^2) + m.1 * (q.1^2 - r.1^2) +
      k.1 * (r.1^2 - p.1^2) = 0 := by
    linear_combination -hpl.2 + hql.2 - hqm.2 + hrm.2 - hrk.2 + hpk.2
  have hf : (l.1 - m.1) * (p.1 - q.1) * (q.1 - r.1) = 0 := by
    linear_combination h2 - (p.1 + r.1) * h1
  have hs : l.1 = m.1 := by
    apply sub_eq_zero.mp
    have h := (mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hqrX)
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hpqX)
  exact hlm (line_eq_of_slope_and_point hs hql hqm)

/-- The polynomial incidence graph is `C₆`-free for every field. -/
theorem graph_C6_free {K : Type*} [Field K] : (cycleGraph 6).Free (graph K) := by
  intro ⟨f⟩
  have e01 : (graph K).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have e12 : (graph K).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have e23 : (graph K).Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have e34 : (graph K).Adj (f 3) (f 4) := f.toHom.map_adj (by decide)
  have e45 : (graph K).Adj (f 4) (f 5) := f.toHom.map_adj (by decide)
  have e50 : (graph K).Adj (f 5) (f 0) := f.toHom.map_adj (by decide)
  have hne (i j : Fin 6) (hij : i ≠ j) : f i ≠ f j := by
    intro h
    exact hij (f.injective h)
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
        | inr m =>
          cases h4 : f 4 with
          | inr m' => simp [h3, h4] at e34
          | inl r =>
            cases h5 : f 5 with
            | inl r' => simp [h4, h5] at e45
            | inr k =>
              have hpq : p ≠ q := by simpa [h0, h2] using hne 0 2 (by decide)
              have hqr : q ≠ r := by simpa [h2, h4] using hne 2 4 (by decide)
              have hlm : l ≠ m := by simpa [h1, h3] using hne 1 3 (by decide)
              exact no_incidence_triangle hpq hqr hlm
                (by simpa [h0, h1] using e01)
                (by simpa [h1, h2] using e12.symm)
                (by simpa [h2, h3] using e23)
                (by simpa [h3, h4] using e34.symm)
                (by simpa [h4, h5] using e45)
                (by simpa [h5, h0] using e50.symm)
  | inr l =>
    cases h1 : f 1 with
    | inr l' => simp [h0, h1] at e01
    | inl p =>
      cases h2 : f 2 with
      | inl p' => simp [h1, h2] at e12
      | inr m =>
        cases h3 : f 3 with
        | inr m' => simp [h2, h3] at e23
        | inl q =>
          cases h4 : f 4 with
          | inl q' => simp [h3, h4] at e34
          | inr k =>
            cases h5 : f 5 with
            | inr k' => simp [h4, h5] at e45
            | inl r =>
              have hpq : p ≠ q := by simpa [h1, h3] using hne 1 3 (by decide)
              have hqr : q ≠ r := by simpa [h3, h5] using hne 3 5 (by decide)
              have hmk : m ≠ k := by simpa [h2, h4] using hne 2 4 (by decide)
              exact no_incidence_triangle hpq hqr hmk
                (by simpa [h1, h2] using e12)
                (by simpa [h2, h3] using e23.symm)
                (by simpa [h3, h4] using e34)
                (by simpa [h4, h5] using e45.symm)
                (by simpa [h5, h0] using e50)
                (by simpa [h0, h1] using e01.symm)

/-- Every edge is uniquely indexed by `(x,m,b,c)`. -/
noncomputable def tupleToEdge {K : Type*} [Field K] (t : K × K × K × K) :
    (graph K).edgeSet := by
  let x := t.1
  let m := t.2.1
  let b := t.2.2.1
  let c := t.2.2.2
  exact ⟨s(Sum.inl (x, m * x + b, m * x^2 + c), Sum.inr (m, b, c)), by simp⟩

theorem tupleToEdge_injective {K : Type*} [Field K] :
    Function.Injective (tupleToEdge (K := K)) := by
  rintro ⟨x, m, b, c⟩ ⟨x', m', b', c'⟩ h
  have h' := congrArg Subtype.val h
  simp only [tupleToEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, false_and, or_false, Prod.mk.injEq] at h'
  rcases h' with ⟨⟨rfl, _⟩, ⟨rfl, rfl, rfl⟩⟩
  rfl

theorem tupleToEdge_surjective {K : Type*} [Field K] :
    Function.Surjective (tupleToEdge (K := K)) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    cases u with
    | inl p =>
      cases v with
      | inl q => exact (not_adj_points p q he).elim
      | inr l =>
        refine ⟨(p.1, l.1, l.2.1, l.2.2), ?_⟩
        apply Subtype.ext
        have hp : (p.1, l.1 * p.1 + l.2.1, l.1 * p.1^2 + l.2.2) = p := by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · exact (adj_point_line p l |>.mp he).1.symm
            · exact (adj_point_line p l |>.mp he).2.symm
        simp [tupleToEdge, hp]
    | inr l =>
      cases v with
      | inr m => exact (not_adj_lines l m he).elim
      | inl p =>
        refine ⟨(p.1, l.1, l.2.1, l.2.2), ?_⟩
        apply Subtype.ext
        have hp : (p.1, l.1 * p.1 + l.2.1, l.1 * p.1^2 + l.2.2) = p := by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · exact (adj_line_point p l |>.mp he).1.symm
            · exact (adj_line_point p l |>.mp he).2.symm
        simp [tupleToEdge, hp, Sym2.eq_swap]

open scoped Classical in
/-- There are exactly `|K|⁴` edges. -/
theorem graph_edge_card (K : Type*) [Field K] [Fintype K] :
    (graph K).edgeFinset.card = (Fintype.card K)^4 := by
  classical
  rw [SimpleGraph.edgeFinset_card]
  have h := Fintype.card_congr (Equiv.ofBijective (tupleToEdge (K := K))
    ⟨tupleToEdge_injective, tupleToEdge_surjective⟩)
  simp only [Fintype.card_prod] at h
  rw [← h]
  ring

/-- The two sides each contain `|K|³` vertices. -/
theorem vertex_card (K : Type*) [Fintype K] :
    Fintype.card (Vertex K) = 2 * (Fintype.card K)^3 := by
  simp only [Vertex, Triple, Fintype.card_sum, Fintype.card_prod]
  ring

/-- The graph is visibly bipartite. -/
theorem graph_bipartite {K : Type*} [Field K] : (graph K).IsBipartite := by
  apply isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨Set.range (Sum.inl : Triple K → Vertex K),
    Set.range (Sum.inr : Triple K → Vertex K), ?_⟩
  constructor
  · apply Set.disjoint_left.mpr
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
      | inr m => exact (not_adj_lines l m h).elim

/-- Over a prime field, the construction gives an exact integer lower bound. -/
theorem extremal_lower_prime (p : ℕ) (hp : p.Prime) :
    p^4 ≤ extremalNumber (2 * p^3) (cycleGraph 6) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h := SimpleGraph.card_edgeFinset_le_extremalNumber
    (G := graph (ZMod p)) (H := cycleGraph 6) graph_C6_free
  simpa only [graph_edge_card, vertex_card, ZMod.card] using h

/-- A deliberately non-sharp real-power estimate for the vertex count. -/
theorem rpow_four_thirds_bound (x : ℝ) (hx : 0 ≤ x) :
    (2 * x^3) ^ (4 / 3 : ℝ) ≤ 4 * x^4 := by
  have h2 : (2 : ℝ) ^ (4 / 3 : ℝ) ≤ 4 := by
    calc
      (2 : ℝ) ^ (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have heq : (2 * x^3) ^ (4 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) * x^4 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hx _)]
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
    norm_num
  rw [heq]
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hx _)

/-- Explicit real lower bound on each prime-cube order. -/
theorem extremal_lower_prime_real (p : ℕ) (hp : p.Prime) :
    (1 / 4 : ℝ) * ((2 * p^3 : ℕ) : ℝ) ^ (4 / 3 : ℝ) ≤
      (extremalNumber (2 * p^3) (cycleGraph 6) : ℝ) := by
  have hnat : (p : ℝ)^4 ≤ (extremalNumber (2 * p^3) (cycleGraph 6) : ℝ) := by
    exact_mod_cast extremal_lower_prime p hp
  have hpow := rpow_four_thirds_bound (p : ℝ) (by positivity)
  push_cast
  linarith

/-- The same positive lower-bound constant holds at an unbounded sequence of
orders.  No upper bound or asymptotic constant is assumed. -/
theorem extremal_lower_unbounded (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N ≤ 2 * p^3 ∧
      (1 / 4 : ℝ) * ((2 * p^3 : ℕ) : ℝ) ^ (4 / 3 : ℝ) ≤
        (extremalNumber (2 * p^3) (cycleGraph 6) : ℝ) := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p, hp, ?_, extremal_lower_prime_real p hp⟩
  have hpp : p ≤ p^3 := Nat.le_self_pow (by decide) p
  omega

/-- The lower subsequence rules out little-o of `n^(4/3)`. -/
theorem extremal_not_littleO :
    ¬ Asymptotics.IsLittleO atTop (fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
  intro h
  have hbound := h.bound (c := (1 / 8 : ℝ)) (by norm_num)
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨N, hN⟩ := hbound
  obtain ⟨p, hp, hpN, hlow⟩ := extremal_lower_unbounded N
  have hpos : 0 < (((2 * p^3 : ℕ) : ℝ) ^ (4 / 3 : ℝ)) := by
    apply Real.rpow_pos_of_pos
    have hp0 : 0 < p := hp.pos
    exact_mod_cast (show 0 < 2 * p^3 by positivity)
  have hhigh := hN (2 * p^3) hpN
  simp only [Real.norm_eq_abs] at hhigh
  rw [abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (extremalNumber (2 * p^3) (cycleGraph 6) : ℝ)),
    abs_of_pos hpos] at hhigh
  linarith

/-- An upper `O(n^a)` bound for `C₆` forces `a ≥ 4/3`. -/
theorem exponent_ge_four_thirds_of_isBigO (a : ℝ)
    (hbig : Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ))
      (fun n : ℕ => (n : ℝ)^a)) : (4 / 3 : ℝ) ≤ a := by
  by_contra h
  have ha : a < (4 / 3 : ℝ) := lt_of_not_ge h
  exact extremal_not_littleO
    (hbig.trans_isLittleO (Erdos713C4Upper.natCast_rpow_isLittleO_of_lt ha))

/-- In particular, any power equivalent for `C₆` has exponent at least `4/3`. -/
theorem exponent_ge_four_thirds {a c : ℝ}
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a)) : (4 / 3 : ℝ) ≤ a := by
  apply exponent_ge_four_thirds_of_isBigO
  exact heq.isBigO.trans (Asymptotics.isBigO_const_mul_self c (fun n : ℕ => (n : ℝ)^a) atTop)

end Erdos713SixVertexC6
