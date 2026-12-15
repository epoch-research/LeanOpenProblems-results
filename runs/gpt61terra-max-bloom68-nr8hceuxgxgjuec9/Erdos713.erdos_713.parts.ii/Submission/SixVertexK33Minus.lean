import Submission.SmallSideClassify

/-!
# The graph `K₃,₃` with one edge deleted

Copies are ordinary, not necessarily induced graph copies.  This file is
independent of `Submission.Spec`.  The upper bound uses the following
codegree observation.  If two vertices `u,v` have four common neighbours,
then any two of those common neighbours have no further common neighbour:
otherwise six distinct vertices give a copy of `K₃,₃ − e`.  Double-counting
ordered four-cycles with one high-codegree pair bounds the sum of squared
degrees, and hence gives an `O(n^(3/2))` extremal bound.

The bounds for this graph are classical: see the survey of Füredi and
Simonovits, arXiv:1306.5167, Section 9 (the Erdős--Simonovits reduction and
the bounds of Füredi--West and Shen).  We do not assume those results.
-/

open SimpleGraph Filter Asymptotics
open scoped BigOperators

namespace Erdos713SixVertex

/-- A labeled `K₃,₃` with just the edge `(2,2)` deleted. -/
def K33Minus : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj x y := match x, y with
    | .inl i, .inr j => i ≠ 2 ∨ j ≠ 2
    | .inr j, .inl i => i ≠ 2 ∨ j ≠ 2
    | _, _ => False
  symm.symm := by
    intro x y h
    cases x <;> cases y <;> simp_all
  loopless.irrefl := by
    intro x
    cases x <;> simp

instance : DecidableRel K33Minus.Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [K33Minus] <;> infer_instance

/-- The deleted-edge graph is itself bipartite. -/
theorem K33Minus_le_K33 : K33Minus ≤ completeBipartiteGraph (Fin 3) (Fin 3) := by
  intro x y h
  cases x <;> cases y <;> simp_all [K33Minus, completeBipartiteGraph]

/-- Six distinct vertices with eight specified edges give a copy of `K₃,₃ − e`. -/
theorem K33Minus_contained_of_configuration {V : Type*} (G : SimpleGraph V)
    {u v w a b c : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hwc : w ≠ c)
    (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hwa : G.Adj w a) (hwb : G.Adj w b) : K33Minus ⊑ G := by
  classical
  let f : Fin 3 ⊕ Fin 3 → V := Sum.elim ![u, v, w] ![a, b, c]
  have hua' := hua.ne
  have hub' := hub.ne
  have huc' := huc.ne
  have hva' := hva.ne
  have hvb' := hvb.ne
  have hvc' := hvc.ne
  have hwa' := hwa.ne
  have hwb' := hwb.ne
  have hinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all [f]
      | inr j => fin_cases i <;> fin_cases j <;> simp_all [f]
    | inr i =>
      cases y with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all [f]
      | inr j => fin_cases i <;> fin_cases j <;> simp_all [f]
  let hom : K33Minus →g G := {
    toFun := f
    map_rel' := by
      intro x y hxy
      cases x with
      | inl i =>
        cases y with
        | inl j => simp [K33Minus] at hxy
        | inr j =>
          fin_cases i <;> fin_cases j <;> simp_all [K33Minus, f]
      | inr j =>
        cases y with
        | inl i =>
          fin_cases i <;> fin_cases j <;> simp_all [K33Minus, f, G.adj_comm]
        | inr i => simp [K33Minus] at hxy
  }
  exact ⟨⟨hom, hinj⟩⟩

open scoped Classical in
/-- The common neighbourhood of two vertices, as a finite set. -/
noncomputable def commonNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

@[simp] theorem mem_commonNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v x : V} :
    x ∈ commonNeighbors G u v ↔ G.Adj u x ∧ G.Adj v x := by
  simp [commonNeighbors]

open scoped Classical in
/-- A pair with at least four common neighbours can share no two of them with
any third vertex in a `K₃,₃ − e`-free graph.  In fact, each pair among those
neighbours has *exactly* the original two common neighbours. -/
theorem commonNeighbors_eq_pair_of_high {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : K33Minus.Free G)
    {u v a b : V} (huv : u ≠ v) (hlarge : 4 ≤ (commonNeighbors G u v).card)
    (ha : a ∈ commonNeighbors G u v) (hb : b ∈ commonNeighbors G u v)
    (hab : a ≠ b) : commonNeighbors G a b = {u, v} := by
  classical
  have ha' := (mem_commonNeighbors G).mp ha
  have hb' := (mem_commonNeighbors G).mp hb
  apply Finset.ext
  intro w
  constructor
  · intro hw
    by_contra hwuv
    have hwne : w ≠ u ∧ w ≠ v := by simpa using hwuv
    have hw' := (mem_commonNeighbors G).mp hw
    have hwa : G.Adj w a := hw'.1.symm
    have hwb : G.Adj w b := hw'.2.symm
    have hsmall : ({a, b, w} : Finset V).card ≤ 3 := by
      simp [hab, hwa.ne', hwb.ne']
    have hlt : ({a, b, w} : Finset V).card < (commonNeighbors G u v).card := by omega
    obtain ⟨c, hc, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hcne : c ≠ a ∧ c ≠ b ∧ c ≠ w := by simpa using hcnot
    have hc' := (mem_commonNeighbors G).mp hc
    exact hfree (K33Minus_contained_of_configuration G huv hwne.1.symm hwne.2.symm
      hab hcne.1.symm hcne.2.1.symm hcne.2.2.symm
      ha'.1 hb'.1 hc'.1 ha'.2 hb'.2 hc'.2 hwa hwb)
  · intro hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (mem_commonNeighbors G).mpr ⟨ha'.1.symm, hb'.1.symm⟩
    · exact (mem_commonNeighbors G).mpr ⟨ha'.2.symm, hb'.2.symm⟩

open scoped Classical in
/-- Ordered distinct vertex pairs with at least four common neighbours. -/
noncomputable def highPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (V × V) :=
  (Finset.univ : Finset V).offDiag.filter
    (fun uv => 4 ≤ (commonNeighbors G uv.1 uv.2).card)

@[simp] theorem mem_highPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} :
    (u, v) ∈ highPairs G ↔ u ≠ v ∧ 4 ≤ (commonNeighbors G u v).card := by
  simp [highPairs, Finset.mem_offDiag]

open scoped Classical in
/-- In a `K₃,₃ − e`-free graph the high-codegree pairs contribute at most
`2 |V|²` to the sum of all ordered common-neighbour counts. -/
theorem sum_high_codegrees_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : K33Minus.Free G) :
    (∑ uv ∈ highPairs G, (commonNeighbors G uv.1 uv.2).card) ≤
      2 * (Fintype.card V) ^ 2 := by
  classical
  let R : (V × V) → (V × V) → Prop := fun uv ab =>
    ab ∈ (commonNeighbors G uv.1 uv.2).offDiag
  have habove (uv : V × V) :
      Finset.bipartiteAbove R Finset.univ uv =
        (commonNeighbors G uv.1 uv.2).offDiag := by
    ext ab
    simp [Finset.mem_bipartiteAbove, R]
  have hrow (ab : V × V) :
      (Finset.bipartiteBelow R (highPairs G) ab).card ≤ 2 := by
    by_cases hex : (Finset.bipartiteBelow R (highPairs G) ab).Nonempty
    · obtain ⟨uv, huv⟩ := hex
      have huv' := (Finset.mem_bipartiteBelow R).mp huv
      have huvhigh : uv.1 ≠ uv.2 ∧
          4 ≤ (commonNeighbors G uv.1 uv.2).card := by
        exact (mem_highPairs G).mp (by simpa only [Prod.mk.eta] using huv'.1)
      have hab := Finset.mem_offDiag.mp huv'.2
      have hpair : commonNeighbors G ab.1 ab.2 = {uv.1, uv.2} :=
        commonNeighbors_eq_pair_of_high G hfree huvhigh.1 huvhigh.2 hab.1 hab.2.1 hab.2.2
      have hsub : Finset.bipartiteBelow R (highPairs G) ab ⊆
          ({uv.1, uv.2} : Finset V).offDiag := by
        intro xy hxy
        have hxy' := (Finset.mem_bipartiteBelow R).mp hxy
        have hxyhigh : xy.1 ≠ xy.2 := (mem_highPairs G).mp hxy'.1 |>.1
        have habxy := Finset.mem_offDiag.mp hxy'.2
        have ha := (mem_commonNeighbors G).mp habxy.1
        have hb := (mem_commonNeighbors G).mp habxy.2.1
        have hx : xy.1 ∈ commonNeighbors G ab.1 ab.2 :=
          (mem_commonNeighbors G).mpr ⟨ha.1.symm, hb.1.symm⟩
        have hy : xy.2 ∈ commonNeighbors G ab.1 ab.2 :=
          (mem_commonNeighbors G).mpr ⟨ha.2.symm, hb.2.symm⟩
        rw [hpair] at hx hy
        exact Finset.mem_offDiag.mpr ⟨hx, hy, hxyhigh⟩
      calc
        (Finset.bipartiteBelow R (highPairs G) ab).card ≤
            ({uv.1, uv.2} : Finset V).offDiag.card := Finset.card_le_card hsub
        _ = 2 := by simp [Finset.offDiag_card, huvhigh.1]
    · have hempty : Finset.bipartiteBelow R (highPairs G) ab = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hex
      simp [hempty]
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := highPairs G) (t := Finset.univ) R
  have hsquares :
      (∑ uv ∈ highPairs G, (commonNeighbors G uv.1 uv.2).offDiag.card) ≤
        2 * (Fintype.card V) ^ 2 := by
    calc
      (∑ uv ∈ highPairs G, (commonNeighbors G uv.1 uv.2).offDiag.card) =
          ∑ ab : V × V, (Finset.bipartiteBelow R (highPairs G) ab).card := by
            simpa only [habove] using hdouble
      _ ≤ ∑ _ab : V × V, (2 : ℕ) := Finset.sum_le_sum (fun ab _ => hrow ab)
      _ = 2 * (Fintype.card V) ^ 2 := by simp [Fintype.card_prod, pow_two, mul_comm]
  calc
    (∑ uv ∈ highPairs G, (commonNeighbors G uv.1 uv.2).card) ≤
        ∑ uv ∈ highPairs G, (commonNeighbors G uv.1 uv.2).offDiag.card := by
      apply Finset.sum_le_sum
      intro uv huv
      have hlarge := (mem_highPairs G).mp huv |>.2
      rw [Finset.offDiag_card]
      have hmul : 2 * (commonNeighbors G uv.1 uv.2).card ≤
          (commonNeighbors G uv.1 uv.2).card * (commonNeighbors G uv.1 uv.2).card := by
        nlinarith
      omega
    _ ≤ 2 * (Fintype.card V) ^ 2 := hsquares

open scoped Classical in
/-- Low-codegree pairs contribute at most `3 |V|²`; the high pairs contribute
at most `2 |V|²`, even though individual codegrees need not be bounded. -/
theorem sum_offdiag_codegrees_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : K33Minus.Free G) :
    (∑ uv ∈ (Finset.univ : Finset V).offDiag,
      (commonNeighbors G uv.1 uv.2).card) ≤ 5 * (Fintype.card V) ^ 2 := by
  classical
  let U := (Finset.univ : Finset V).offDiag
  let P : V × V → Prop := fun uv => 4 ≤ (commonNeighbors G uv.1 uv.2).card
  let low := U.filter (fun uv => ¬ P uv)
  have hcard : U.card ≤ (Fintype.card V) ^ 2 := by
    dsimp [U]
    rw [Finset.offDiag_card]
    simp only [Finset.card_univ, pow_two]
    omega
  have hlow : (∑ uv ∈ low, (commonNeighbors G uv.1 uv.2).card) ≤
      3 * (Fintype.card V) ^ 2 := by
    calc
      (∑ uv ∈ low, (commonNeighbors G uv.1 uv.2).card) ≤
          ∑ _uv ∈ low, (3 : ℕ) := by
        apply Finset.sum_le_sum
        intro uv huv
        have hnot : ¬ 4 ≤ (commonNeighbors G uv.1 uv.2).card :=
          (Finset.mem_filter.mp huv).2
        omega
      _ = low.card * 3 := by simp
      _ ≤ U.card * 3 := Nat.mul_le_mul_right 3 (Finset.card_filter_le U (fun uv => ¬ P uv))
      _ ≤ (Fintype.card V) ^ 2 * 3 := Nat.mul_le_mul_right 3 hcard
      _ = 3 * (Fintype.card V) ^ 2 := by ring
  have hsplit := Finset.sum_filter_add_sum_filter_not U P
    (fun uv => (commonNeighbors G uv.1 uv.2).card)
  have hhigh := sum_high_codegrees_le G hfree
  change (∑ uv ∈ U.filter P, (commonNeighbors G uv.1 uv.2).card) ≤
    2 * (Fintype.card V) ^ 2 at hhigh
  change (∑ uv ∈ U, (commonNeighbors G uv.1 uv.2).card) ≤ _
  rw [← hsplit]
  change (∑ uv ∈ U.filter P, (commonNeighbors G uv.1 uv.2).card) +
    (∑ uv ∈ low, (commonNeighbors G uv.1 uv.2).card) ≤ _
  calc
    _ ≤ 2 * (Fintype.card V) ^ 2 + 3 * (Fintype.card V) ^ 2 :=
      Nat.add_le_add hhigh hlow
    _ = 5 * (Fintype.card V) ^ 2 := by ring

open scoped Classical in
/-- The degree-square sum is quadratic for `K₃,₃ − e`-free graphs. -/
theorem sum_degree_sq_le_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : K33Minus.Free G) :
    (∑ x : V, G.degree x ^ 2) ≤ 6 * (Fintype.card V) ^ 2 := by
  classical
  have hdiag : (∑ uv ∈ (Finset.univ : Finset V).diag,
      (commonNeighbors G uv.1 uv.2).card) = ∑ u : V, G.degree u := by
    simp only [Finset.diag, Finset.sum_map, Function.Embedding.coeFn_mk,
      Function.diag_apply]
    apply Finset.sum_congr rfl
    intro u _
    change (G.neighborFinset u ∩ G.neighborFinset u).card = G.degree u
    rw [Finset.inter_self, G.card_neighborFinset_eq_degree]
  have hsplit : (∑ u : V, ∑ v : V, (commonNeighbors G u v).card) =
      (∑ u : V, G.degree u) +
      ∑ uv ∈ (Finset.univ : Finset V).offDiag,
        (commonNeighbors G uv.1 uv.2).card := by
    calc
      (∑ u : V, ∑ v : V, (commonNeighbors G u v).card) =
          ∑ uv : V × V, (commonNeighbors G uv.1 uv.2).card := by
            symm
            exact Fintype.sum_prod_type _
      _ = (∑ uv ∈ (Finset.univ : Finset V).diag,
            (commonNeighbors G uv.1 uv.2).card) +
          ∑ uv ∈ (Finset.univ : Finset V).offDiag,
            (commonNeighbors G uv.1 uv.2).card := by
              rw [← Finset.univ_product_univ, ← Finset.diag_union_offDiag,
                Finset.sum_union (Finset.disjoint_diag_offDiag _)]
      _ = _ := by rw [hdiag]
  have hdegrees : (∑ u : V, G.degree u) ≤ (Fintype.card V) ^ 2 := by
    calc
      (∑ u : V, G.degree u) ≤ ∑ _u : V, Fintype.card V := by
        apply Finset.sum_le_sum
        intro u _
        exact le_of_lt (G.degree_lt_card_verts u)
      _ = (Fintype.card V) ^ 2 := by simp [pow_two]
  have hoff := sum_offdiag_codegrees_le G hfree
  have hcount := Erdos713C4Upper.sum_common_neighbors_eq_sum_degree_sq G
  change (∑ u : V, ∑ v : V, (commonNeighbors G u v).card) = _ at hcount
  rw [← hcount, hsplit]
  calc
    _ ≤ (Fintype.card V) ^ 2 + 5 * (Fintype.card V) ^ 2 := Nat.add_le_add hdegrees hoff
    _ = 6 * (Fintype.card V) ^ 2 := by ring

open scoped Classical in
/-- A uniform cubic inequality for every `K₃,₃ − e`-free host. -/
theorem K33Minus_free_edge_sq_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : K33Minus.Free G) :
    4 * G.edgeFinset.card ^ 2 ≤ 6 * (Fintype.card V) ^ 3 := by
  have hcauchy : (∑ x : V, G.degree x) ^ 2 ≤
      Fintype.card V * ∑ x : V, G.degree x ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x : V => G.degree x))
  rw [G.sum_degrees_eq_twice_card_edges] at hcauchy
  calc
    4 * G.edgeFinset.card ^ 2 = (2 * G.edgeFinset.card) ^ 2 := by ring
    _ ≤ Fintype.card V * ∑ x : V, G.degree x ^ 2 := hcauchy
    _ ≤ Fintype.card V * (6 * (Fintype.card V) ^ 2) := by
      gcongr
      exact sum_degree_sq_le_six G hfree
    _ = 6 * (Fintype.card V) ^ 3 := by ring

open scoped Classical in
/-- The corresponding estimate holds for the actual extremal number, including
small orders and the empty-supremum convention. -/
theorem extremal_K33Minus_sq_le (n : ℕ) :
    4 * (extremalNumber n K33Minus) ^ 2 ≤ 6 * n ^ 3 := by
  classical
  have hmono : Monotone (fun m : ℕ => 4 * m ^ 2) := by
    intro a b hab
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hab 2)
  unfold extremalNumber
  change (fun m : ℕ => 4 * m ^ 2)
    (Finset.sup {G : SimpleGraph (Fin n) | K33Minus.Free G}
      (fun G => G.edgeFinset.card)) ≤ _
  calc
    _ = Finset.sup {G : SimpleGraph (Fin n) | K33Minus.Free G}
          (fun G => 4 * G.edgeFinset.card ^ 2) :=
      Finset.apply_sup_eq_sup_comp_of_linearOrder (fun m : ℕ => 4 * m ^ 2) hmono (by simp)
    _ ≤ _ := by
      apply Finset.sup_le
      intro G hG
      have hfree : K33Minus.Free G := by simpa using hG
      simpa only [Fintype.card_fin] using K33Minus_free_edge_sq_le G hfree

open scoped Classical in
/-- Every subgraph of `K₃,₃ − e` inherits the same cubic extremal estimate. -/
theorem extremal_subgraph_K33Minus_sq_le {W : Type*} (H : SimpleGraph W)
    (hsub : H ⊑ K33Minus) (n : ℕ) :
    4 * (extremalNumber n H) ^ 2 ≤ 6 * n ^ 3 := by
  have hmono : extremalNumber n H ≤ extremalNumber n K33Minus := hsub.extremalNumber_le
  calc
    4 * (extremalNumber n H) ^ 2 ≤ 4 * (extremalNumber n K33Minus) ^ 2 := by gcongr
    _ ≤ 6 * n ^ 3 := extremal_K33Minus_sq_le n

open scoped Classical in
/-- An explicit `O(n^(3/2))` bound, with a deliberately non-sharp constant. -/
theorem extremal_subgraph_K33Minus_le_rpow {W : Type*} (H : SimpleGraph W)
    (hsub : H ⊑ K33Minus) (n : ℕ) :
    (extremalNumber n H : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hreal : (4 : ℝ) * (extremalNumber n H : ℝ) ^ 2 ≤ 6 * (n : ℝ) ^ 3 := by
    exact_mod_cast extremal_subgraph_K33Minus_sq_le H hsub n
  have hpower : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    calc
      ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = (n : ℝ) ^ ((3 / 2 : ℝ) * (2 : ℝ)) :=
        (Real.rpow_mul (by positivity) _ _).symm
      _ = (n : ℝ) ^ 3 := by norm_num [Real.rpow_natCast]
  have hp : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsquare : (extremalNumber n H : ℝ) ^ 2 ≤
      (2 * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, hpower]
    nlinarith [hreal, show (0 : ℝ) ≤ (n : ℝ)^3 by positivity]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsquare

open scoped Classical in
/-- Every fixed forbidden subgraph of `K₃,₃ − e` has extremal number
`O(n^(3/2))`. -/
theorem extremal_subgraph_K33Minus_isBigO {W : Type*} (H : SimpleGraph W)
    (hsub : H ⊑ K33Minus) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using
      extremal_subgraph_K33Minus_le_rpow H hsub n

open scoped Classical in
/-- Consequently a positive equivalent power for any such graph has exponent
at most `3/2`. -/
theorem exponent_le_three_halves_of_sub_K33Minus {W : Type*} (H : SimpleGraph W)
    (hsub : H ⊑ K33Minus) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ≤ 3 / 2 := by
  by_contra hnot
  have ha : (3 / 2 : ℝ) < a := lt_of_not_ge hnot
  have hlittle : Asymptotics.IsLittleO atTop (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) :=
    (Erdos713C4Upper.natCast_rpow_isLittleO_of_lt ha).const_mul_right (ne_of_gt hc)
  have hbig : Asymptotics.IsBigO atTop (fun n : ℕ => c * (n : ℝ) ^ a)
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
    heq.isBigO_symm.trans (extremal_subgraph_K33Minus_isBigO H hsub)
  have hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (Real.rpow_pos_of_pos hn' _)
  exact hlittle.not_isBigO hfreq hbig

/-- The deleted-edge graph contains a four-cycle. -/
theorem cycle4_contained_K33Minus : cycleGraph 4 ⊑ K33Minus := by
  let f : Fin 4 → Fin 3 ⊕ Fin 3 := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let hom : cycleGraph 4 →g K33Minus := {
    toFun := f
    map_rel' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact False.elim ((by decide : ¬ (cycleGraph 4).Adj _ _) hij)
        | decide
  }
  exact ⟨⟨hom, hinj⟩⟩

open scoped Classical in
/-- A graph sandwiched between `C₄` and `K₃,₃ − e` has exponent exactly `3/2`
whenever a positive-coefficient power equivalent exists. -/
theorem cyclic_subgraph_K33Minus_power_exponent {W : Type*} (H : SimpleGraph W)
    (hc4 : cycleGraph 4 ⊑ H) (hsub : H ⊑ K33Minus) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 3 / 2 := by
  apply le_antisymm (exponent_le_three_halves_of_sub_K33Minus H hsub hc heq)
  apply Erdos713SmallSide.exponent_ge_three_halves_of_contains_C4 H hc4 a
  exact heq.isBigO.trans (Asymptotics.isBigO_const_mul_self c (fun n : ℕ => (n : ℝ) ^ a) atTop)

open scoped Classical in
/-- The corresponding Erdős 713 rationality conclusion. -/
theorem cyclic_subgraph_K33Minus_rationality {W : Type*} (H : SimpleGraph W)
    (hc4 : cycleGraph 4 ⊑ H) (hsub : H ⊑ K33Minus) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  have ha := cyclic_subgraph_K33Minus_power_exponent H hc4 hsub hc heq
  exact ⟨3 / 2, by norm_num [ha]⟩

end Erdos713SixVertex
