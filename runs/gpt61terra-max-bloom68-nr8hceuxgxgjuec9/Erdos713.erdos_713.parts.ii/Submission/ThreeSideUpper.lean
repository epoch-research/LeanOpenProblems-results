import Submission.C4Upper

/-!
# Three-side bipartite envelopes

For every `t`, `envelope t` has three left vertices, two universal right
vertices and `t` copies of each right vertex of degree two.  All copies in
this file are ordinary, not necessarily induced.  A triangle in the heavy
codegree graph on a common neighbourhood yields the envelope by a greedy
choice of `3*t` distinct vertices.  Mantel's theorem, double counting, and
Cauchy--Schwarz then imply a uniform `O(n^(3/2))` extremal upper bound.

The result also applies to every ordinary subgraph of an envelope, giving a
family of bipartite graphs of unbounded order with a three-vertex side.
This file is independent of `Submission.Spec`.
-/

open SimpleGraph Filter Asymptotics
open scoped BigOperators

namespace Erdos713ThreeSide

/-- The degree-two right vertices are indexed by the left vertex they miss. -/
def rightAdj {t : ℕ} (i : Fin 3) : Fin 2 ⊕ (Fin 3 × Fin t) → Prop
  | .inl _ => True
  | .inr (j, _) => i ≠ j

/-- The three-side envelope: two universal right vertices and, for each left
vertex, `t` degree-two right vertices missing exactly that vertex. -/
def envelope (t : ℕ) : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin t))) where
  Adj p q := match p, q with
    | .inl i, .inr r => rightAdj i r
    | .inr r, .inl i => rightAdj i r
    | _, _ => False
  symm.symm := by
    intro p q h
    cases p <;> cases q <;> simp_all
  loopless.irrefl := by
    intro p
    cases p <;> simp

instance (t : ℕ) : DecidableRel (envelope t).Adj := by
  intro p q
  cases p with
  | inl i =>
    cases q with
    | inl j => exact isFalse id
    | inr r => cases r <;> dsimp [envelope, rightAdj] <;> infer_instance
  | inr r =>
    cases q with
    | inl i => cases r <;> dsimp [envelope, rightAdj] <;> infer_instance
    | inr s => exact isFalse id

@[simp] theorem envelope_adj_universal (t : ℕ) (i : Fin 3) (q : Fin 2) :
    (envelope t).Adj (Sum.inl i) (Sum.inr (Sum.inl q)) := by
  simp [envelope, rightAdj]

@[simp] theorem envelope_adj_missing (t : ℕ) (i j : Fin 3) (k : Fin t) :
    (envelope t).Adj (Sum.inl i) (Sum.inr (Sum.inr (j, k))) ↔ i ≠ j := Iff.rfl

@[simp] theorem envelope_no_left_edge (t : ℕ) (i j : Fin 3) :
    ¬ (envelope t).Adj (Sum.inl i) (Sum.inl j) := by simp [envelope]

@[simp] theorem envelope_no_right_edge (t : ℕ) (i j : Fin 2 ⊕ (Fin 3 × Fin t)) :
    ¬ (envelope t).Adj (Sum.inr i) (Sum.inr j) := by simp [envelope]

/-- The family has `5 + 3t` vertices; it is not a fixed seven-vertex case. -/
theorem envelope_vertex_card (t : ℕ) :
    Fintype.card (Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin t))) = 5 + 3 * t := by
  simp [Fintype.card_sum, Fintype.card_prod]
  omega

/-- An explicit ordinary graph copy from three injective, pairwise disjoint
maps.  No non-edges are required in the host. -/
theorem envelope_contained_of_maps {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (a : Fin 3 → V) (b : Fin 2 → V) (c : Fin 3 × Fin t → V)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c)
    (hab : ∀ i q, a i ≠ b q) (hac : ∀ i p, a i ≠ c p)
    (hbc : ∀ q p, b q ≠ c p)
    (huni : ∀ i q, G.Adj (a i) (b q))
    (hpair : ∀ i j k, i ≠ j → G.Adj (a i) (c (j, k))) : envelope t ⊑ G := by
  classical
  let f : Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin t)) → V := Sum.elim a (Sum.elim b c)
  have hf : Function.Injective f := by
    intro u v huv
    rcases u with i | (q | p) <;> rcases v with j | (r | s)
    · exact congrArg Sum.inl (ha huv)
    · exact (hab i r huv).elim
    · exact (hac i s huv).elim
    · exact (hab j q huv.symm).elim
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (hb huv)
    · exact (hbc q s huv).elim
    · exact (hac j p huv.symm).elim
    · exact (hbc r p huv.symm).elim
    · exact congrArg (fun x => Sum.inr (Sum.inr x)) (hc huv)
  let φ : envelope t →g G := {
    toFun := f
    map_rel' := by
      intro u v huv
      rcases u with i | (q | p) <;> rcases v with j | (r | s)
      · exact False.elim huv
      · exact huni i r
      · exact hpair i s.1 s.2 huv
      · exact (huni j q).symm
      · exact False.elim huv
      · exact False.elim huv
      · exact (hpair j p.1 p.2 huv).symm
      · exact False.elim huv
      · exact False.elim huv
  }
  exact ⟨⟨φ, hf⟩⟩

/-- Greedy distinct representatives.  Each of `m` finite candidate sets has
at least `m` elements: choose the first `m-1` recursively and then take a
remaining element for the last index. -/
theorem greedy_fin_selection {V : Type*} [DecidableEq V] (m : ℕ)
    (S : Fin m → Finset V) (hS : ∀ i, m ≤ (S i).card) :
    ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨g, hginj, hg⟩ := ih (fun i => S i.castSucc) (fun i => by
      have := hS i.castSucc
      omega)
    have hcard : ((Finset.univ : Finset (Fin m)).image g).card <
        (S (Fin.last m)).card := by
      have himage := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := g)
      simp only [Finset.card_univ, Fintype.card_fin] at himage
      have hlast := hS (Fin.last m)
      omega
    obtain ⟨z, hz, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hzrange : z ∉ Set.range g := by simpa using hnot
    refine ⟨Fin.snoc g z, Fin.snoc_injective_of_injective hginj hzrange, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hz
    · simpa using hg j

/-- The same greedy selection lemma for an arbitrary finite index type. -/
theorem greedy_selection {I V : Type*} [Fintype I] [DecidableEq V]
    (S : I → Finset V) (hS : ∀ i, Fintype.card I ≤ (S i).card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  obtain ⟨f, hfinj, hf⟩ := greedy_fin_selection (Fintype.card I)
    (fun i => S (e.symm i)) (fun i => hS (e.symm i))
  refine ⟨f ∘ e, hfinj.comp e.injective, ?_⟩
  intro i
  simpa using hf (e i)

open scoped Classical in
/-- The common neighbourhood of `u` and `v`. -/
noncomputable def commonNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

@[simp] theorem mem_commonNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v x : V} :
    x ∈ commonNeighbors G u v ↔ G.Adj u x ∧ G.Adj v x := by
  simp [commonNeighbors]

/-- The threshold is strictly larger than `7 + 3t`. -/
def threshold (t : ℕ) : ℕ := 8 + 3 * t

theorem threshold_gt_seven_add (t : ℕ) : 7 + 3 * t < threshold t := by
  simp only [threshold]
  omega

/-- The simple graph of heavy codegree pairs. -/
noncomputable def heavyGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ threshold t ≤ (commonNeighbors G u v).card
  symm.symm := by
    intro u v huv
    refine ⟨huv.1.symm, ?_⟩
    simpa only [commonNeighbors, Finset.inter_comm] using huv.2
  loopless.irrefl := by simp

@[simp] theorem heavyGraph_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) {u v : V} :
    (heavyGraph G t).Adj u v ↔ u ≠ v ∧ threshold t ≤ (commonNeighbors G u v).card :=
  Iff.rfl

/-- A heavy triangle in a common neighbourhood supplies an ordinary copy of
`envelope t`.  The three heavy codegree sets remain large after excluding the
five already used vertices.  `greedy_selection` makes the `3t` choices
pairwise distinct and disjoint from the original five. -/
theorem envelope_contained_of_heavy_triangle {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    {x y : V} (hxy : x ≠ y) (a : Fin 3 → V) (hainj : Function.Injective a)
    (ha : ∀ i, a i ∈ commonNeighbors G x y)
    (hheavy : ∀ i j, i ≠ j → (heavyGraph G t).Adj (a i) (a j)) :
    envelope t ⊑ G := by
  classical
  let bad : Finset V := {x, y} ∪ (Finset.univ : Finset (Fin 3)).image a
  have hbad : bad.card ≤ 5 := by
    calc
      bad.card ≤ ({x, y} : Finset V).card +
          ((Finset.univ : Finset (Fin 3)).image a).card := Finset.card_union_le _ _
      _ ≤ 2 + 3 := by
        have h1 : ({x, y} : Finset V).card ≤ 2 := by simp [hxy]
        have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := a)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      _ = 5 := by omega
  let S : Fin 3 × Fin t → Finset V := fun p =>
    commonNeighbors G (a (p.1 + 1)) (a (p.1 + 2)) \ bad
  have hlarge (p : Fin 3 × Fin t) : Fintype.card (Fin 3 × Fin t) ≤ (S p).card := by
    have hne : p.1 + 1 ≠ p.1 + 2 := by
      rcases p with ⟨j, k⟩
      change j + 1 ≠ j + 2
      fin_cases j <;> decide
    have hh := (heavyGraph_adj G t).mp (hheavy (p.1 + 1) (p.1 + 2) hne) |>.2
    have hd := Finset.card_le_card_sdiff_add_card
      (s := commonNeighbors G (a (p.1 + 1)) (a (p.1 + 2))) (t := bad)
    simp only [Fintype.card_prod, Fintype.card_fin]
    dsimp [S, threshold] at *
    omega
  obtain ⟨c, hcinj, hc⟩ := greedy_selection S hlarge
  let b : Fin 2 → V := ![x, y]
  have hbinj : Function.Injective b := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [b]
  have hb (i : Fin 3) (q : Fin 2) : G.Adj (a i) (b q) := by
    have hh := (mem_commonNeighbors G).mp (ha i)
    fin_cases q
    · simpa [b] using hh.1.symm
    · simpa [b] using hh.2.symm
  have hcnot (p : Fin 3 × Fin t) : c p ∉ bad := (Finset.mem_sdiff.mp (hc p)).2
  have hac (i : Fin 3) (p : Fin 3 × Fin t) : a i ≠ c p := by
    intro h
    apply hcnot p
    rw [← h]
    simp [bad]
  have hbc (q : Fin 2) (p : Fin 3 × Fin t) : b q ≠ c p := by
    intro h
    apply hcnot p
    rw [← h]
    fin_cases q <;> simp [bad, b]
  have hc_adj (i j : Fin 3) (k : Fin t) (hij : i ≠ j) : G.Adj (a i) (c (j, k)) := by
    have hh := (mem_commonNeighbors G).mp (Finset.mem_sdiff.mp (hc (j, k))).1
    have hi : i = j + 1 ∨ i = j + 2 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hi with rfl | rfl
    · exact hh.1
    · exact hh.2
  apply envelope_contained_of_maps G t a b c hainj hbinj hcinj
  · intro i q
    exact (hb i q).ne
  · exact hac
  · exact hbc
  · exact hb
  · exact hc_adj

/-- In an envelope-free graph the heavy-pair graph induced on the common
neighbourhood of any two distinct vertices is triangle-free. -/
theorem heavy_induce_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (envelope t).Free G) {x y : V} (hxy : x ≠ y) :
    ((heavyGraph G t).induce (commonNeighbors G x y : Set V)).CliqueFree 3 := by
  classical
  by_contra hn
  obtain ⟨φ⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 3).mp hn
  let a : Fin 3 → V := fun i => (φ.toHom i).val
  have hainj : Function.Injective a := by
    intro i j h
    apply φ.injective
    exact Subtype.ext h
  have ha (i : Fin 3) : a i ∈ commonNeighbors G x y := (φ.toHom i).property
  have hh (i j : Fin 3) (hij : i ≠ j) : (heavyGraph G t).Adj (a i) (a j) := by
    have hadj : (completeGraph (Fin 3)).Adj i j := by simpa using hij
    exact φ.toHom.map_adj hadj
  exact hfree (envelope_contained_of_heavy_triangle G t hxy a hainj ha hh)

/-- Mantel's theorem in a division-free natural-number form. -/
theorem triangle_free_four_mul_edges_le {W : Type*} [Fintype W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (htri : J.CliqueFree 3) :
    4 * J.edgeFinset.card ≤ (Fintype.card W) ^ 2 := by
  classical
  have hm := (SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) htri)
  have hmod : (Fintype.card W % 2).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by omega))
  have he : J.edgeFinset.card ≤
      ((Fintype.card W) ^ 2 - (Fintype.card W % 2) ^ 2) / 4 := by
    simpa only [Nat.reduceSub, Nat.reduceMul, mul_one, hmod, add_zero] using hm
  calc
    4 * J.edgeFinset.card ≤
        4 * (((Fintype.card W) ^ 2 - (Fintype.card W % 2) ^ 2) / 4) :=
      Nat.mul_le_mul_left 4 he
    _ ≤ (Fintype.card W) ^ 2 - (Fintype.card W % 2) ^ 2 := Nat.mul_div_le _ _
    _ ≤ (Fintype.card W) ^ 2 := Nat.sub_le _ _

/-- Equivalently, the number of oriented edges in a triangle-free graph is
at most half the square of its order. -/
theorem triangle_free_ordered_edges_le {W : Type*} [Fintype W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (htri : J.CliqueFree 3) :
    2 * ((Finset.univ : Finset (W × W)).filter
      (fun uv => J.Adj uv.1 uv.2)).card ≤ (Fintype.card W) ^ 2 := by
  classical
  have hm := triangle_free_four_mul_edges_le J htri
  have horient := J.two_mul_card_edgeFinset
  change 2 * J.edgeFinset.card =
    ((Finset.univ : Finset (W × W)).filter (fun uv => J.Adj uv.1 uv.2)).card at horient
  rw [← horient]
  nlinarith

open scoped Classical in
/-- Ordered distinct pairs of host vertices. -/
noncomputable def offDiagPairs {V : Type*} [Fintype V] : Finset (V × V) :=
  (Finset.univ : Finset V).offDiag

open scoped Classical in
/-- Both orientations of every heavy pair. -/
noncomputable def heavyPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : Finset (V × V) :=
  offDiagPairs.filter (fun uv => threshold t ≤ (commonNeighbors G uv.1 uv.2).card)

@[simp] theorem mem_heavyPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) {u v : V} :
    (u, v) ∈ heavyPairs G t ↔ (heavyGraph G t).Adj u v := by
  classical
  simp [heavyPairs, offDiagPairs, Finset.mem_offDiag, heavyGraph_adj]

/-- Ordered double counting and Mantel: the left side counts ordered heavy
pairs together with ordered distinct common neighbours.  Reversing the count,
Mantel bounds the heavy orientations inside each common neighbourhood. -/
theorem two_sum_heavy_offdiag_le_sum_codegree_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (envelope t).Free G) :
    2 * (∑ uv ∈ heavyPairs G t, (commonNeighbors G uv.1 uv.2).offDiag.card) ≤
      ∑ xy ∈ offDiagPairs, (commonNeighbors G xy.1 xy.2).card ^ 2 := by
  classical
  let R : (V × V) → (V × V) → Prop := fun uv xy =>
    xy ∈ (commonNeighbors G uv.1 uv.2).offDiag
  let U : Finset (V × V) := offDiagPairs
  have habove (uv : V × V) :
      Finset.bipartiteAbove R U uv = (commonNeighbors G uv.1 uv.2).offDiag := by
    ext xy
    simp only [Finset.mem_bipartiteAbove, U, offDiagPairs, R, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    tauto
  have hrow (xy : V × V) (hxy : xy ∈ U) :
      2 * (Finset.bipartiteBelow R (heavyPairs G t) xy).card ≤
        (commonNeighbors G xy.1 xy.2).card ^ 2 := by
    have hxyne : xy.1 ≠ xy.2 := (Finset.mem_offDiag.mp hxy).2.2
    let N : Finset V := commonNeighbors G xy.1 xy.2
    let J : SimpleGraph N := (heavyGraph G t).induce (N : Set V)
    let row := Finset.bipartiteBelow R (heavyPairs G t) xy
    let oriented : Finset (N × N) :=
      Finset.univ.filter (fun uv => J.Adj uv.1 uv.2)
    have hends (uv : V × V) (huv : uv ∈ row) : uv.1 ∈ N ∧ uv.2 ∈ N := by
      have huv' := (Finset.mem_bipartiteBelow R).mp huv
      have hxyuv := Finset.mem_offDiag.mp huv'.2
      have hx := (mem_commonNeighbors G).mp hxyuv.1
      have hy := (mem_commonNeighbors G).mp hxyuv.2.1
      exact ⟨(mem_commonNeighbors G).mpr ⟨hx.1.symm, hy.1.symm⟩,
        (mem_commonNeighbors G).mpr ⟨hx.2.symm, hy.2.symm⟩⟩
    have hcard : row.card = oriented.card := by
      refine Finset.card_bij
        (fun uv huv => (⟨uv.1, (hends uv huv).1⟩, ⟨uv.2, (hends uv huv).2⟩)) ?_ ?_ ?_
      · intro uv huv
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hh := (Finset.mem_bipartiteBelow R).mp huv |>.1
        have hh' : (uv.1, uv.2) ∈ heavyPairs G t := by
          simpa only [Prod.mk.eta] using hh
        change (heavyGraph G t).Adj uv.1 uv.2
        exact (mem_heavyPairs G t).mp hh'
      · intro uv huv ab hab heq
        apply Prod.ext
        · exact congrArg (fun p : N × N => p.1.val) heq
        · exact congrArg (fun p : N × N => p.2.val) heq
      · intro pq hpq
        have hh : (heavyGraph G t).Adj pq.1.val pq.2.val :=
          (Finset.mem_filter.mp hpq).2
        have hp1 : pq.1.val ∈ commonNeighbors G xy.1 xy.2 := pq.1.property
        have hp2 : pq.2.val ∈ commonNeighbors G xy.1 xy.2 := pq.2.property
        have hp1' := (mem_commonNeighbors G).mp hp1
        have hp2' := (mem_commonNeighbors G).mp hp2
        have hmem : (pq.1.val, pq.2.val) ∈ row := by
          apply (Finset.mem_bipartiteBelow R).mpr
          refine ⟨(mem_heavyPairs G t).mpr hh, ?_⟩
          apply Finset.mem_offDiag.mpr
          refine ⟨(mem_commonNeighbors G).mpr ⟨hp1'.1.symm, hp2'.1.symm⟩,
            (mem_commonNeighbors G).mpr ⟨hp1'.2.symm, hp2'.2.symm⟩, hxyne⟩
        refine ⟨(pq.1.val, pq.2.val), hmem, ?_⟩
        apply Prod.ext <;> apply Subtype.ext <;> rfl
    have htri : J.CliqueFree 3 := heavy_induce_cliqueFree G t hfree hxyne
    have hm := triangle_free_ordered_edges_le J htri
    calc
      2 * row.card = 2 * oriented.card := by rw [hcard]
      _ ≤ N.card ^ 2 := by simpa only [Fintype.card_coe] using hm
      _ = (commonNeighbors G xy.1 xy.2).card ^ 2 := rfl
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := heavyPairs G t) (t := U) R
  calc
    2 * (∑ uv ∈ heavyPairs G t, (commonNeighbors G uv.1 uv.2).offDiag.card) =
        2 * (∑ xy ∈ U, (Finset.bipartiteBelow R (heavyPairs G t) xy).card) := by
          rw [← hdouble]
          simp only [habove]
    _ = ∑ xy ∈ U, 2 * (Finset.bipartiteBelow R (heavyPairs G t) xy).card := by
      rw [Finset.mul_sum]
    _ ≤ ∑ xy ∈ U, (commonNeighbors G xy.1 xy.2).card ^ 2 :=
      Finset.sum_le_sum (fun xy hxy => hrow xy hxy)
    _ = ∑ xy ∈ offDiagPairs, (commonNeighbors G xy.1 xy.2).card ^ 2 := rfl

/-- There are at most `n²` ordered distinct pairs in an `n`-vertex type. -/
theorem offDiagPairs_card_le {V : Type*} [Fintype V] :
    (offDiagPairs : Finset (V × V)).card ≤ (Fintype.card V) ^ 2 := by
  classical
  simp only [offDiagPairs, Finset.offDiag_card, Finset.card_univ, pow_two]
  exact Nat.sub_le _ _

open scoped Classical in
/-- For a set of size at least four, its ordered off-diagonal pairs number
at least three quarters of the square of its size. -/
theorem three_card_sq_le_four_offDiag {V : Type*} (s : Finset V) (hs : 4 ≤ s.card) :
    3 * s.card ^ 2 ≤ 4 * s.offDiag.card := by
  classical
  let d := s.card
  have hd : 4 ≤ d := hs
  have hpred : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
  have hmul : 4 * d ≤ d ^ 2 := by
    have h := Nat.mul_le_mul_left d hd
    nlinarith
  have hprod : d * (d - 1) + d = d ^ 2 := by
    calc
      d * (d - 1) + d = d * (d - 1 + 1) := by ring
      _ = d ^ 2 := by rw [hpred]; ring
  have hoff : s.offDiag.card = d * (d - 1) := by
    simp [d, Finset.offDiag_card, Nat.mul_sub_left_distrib]
  rw [hoff]
  nlinarith

/-- Heavy codegree squares are controlled by all codegree squares: the
strict improvement over one half in `d(d-1)/d²` is what closes the argument. -/
theorem three_sum_heavy_sq_le_two_sum_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (envelope t).Free G) :
    3 * (∑ uv ∈ heavyPairs G t, (commonNeighbors G uv.1 uv.2).card ^ 2) ≤
      2 * (∑ uv ∈ offDiagPairs, (commonNeighbors G uv.1 uv.2).card ^ 2) := by
  classical
  have hpoint :
      3 * (∑ uv ∈ heavyPairs G t, (commonNeighbors G uv.1 uv.2).card ^ 2) ≤
        4 * (∑ uv ∈ heavyPairs G t, (commonNeighbors G uv.1 uv.2).offDiag.card) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro uv huv
    have huv' : (uv.1, uv.2) ∈ heavyPairs G t := by simpa only [Prod.mk.eta] using huv
    have hh := (heavyGraph_adj G t).mp ((mem_heavyPairs G t).mp huv') |>.2
    apply three_card_sq_le_four_offDiag
    dsimp [threshold] at hh
    omega
  have hcount := two_sum_heavy_offdiag_le_sum_codegree_sq G t hfree
  omega

/-- The total sum of squares of off-diagonal codegrees is `O_t(n²)`. -/
theorem sum_offdiag_codegree_sq_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (envelope t).Free G) :
    (∑ uv ∈ offDiagPairs, (commonNeighbors G uv.1 uv.2).card ^ 2) ≤
      3 * (threshold t) ^ 2 * (Fintype.card V) ^ 2 := by
  classical
  let U : Finset (V × V) := offDiagPairs
  let P : V × V → Prop := fun uv => threshold t ≤ (commonNeighbors G uv.1 uv.2).card
  let low := U.filter (fun uv => ¬ P uv)
  let d : V × V → ℕ := fun uv => (commonNeighbors G uv.1 uv.2).card
  have hcard : U.card ≤ (Fintype.card V) ^ 2 := offDiagPairs_card_le
  have hlow : (∑ uv ∈ low, d uv ^ 2) ≤
      (threshold t) ^ 2 * (Fintype.card V) ^ 2 := by
    calc
      (∑ uv ∈ low, d uv ^ 2) ≤ ∑ _uv ∈ low, (threshold t) ^ 2 := by
        apply Finset.sum_le_sum
        intro uv huv
        have hn : ¬ threshold t ≤ d uv := (Finset.mem_filter.mp huv).2
        exact Nat.pow_le_pow_left (by omega) 2
      _ = low.card * (threshold t) ^ 2 := by simp
      _ ≤ U.card * (threshold t) ^ 2 :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le U (fun uv => ¬ P uv))
      _ ≤ (Fintype.card V) ^ 2 * (threshold t) ^ 2 := Nat.mul_le_mul_right _ hcard
      _ = (threshold t) ^ 2 * (Fintype.card V) ^ 2 := by ring
  have hsplit : (∑ uv ∈ U.filter P, d uv ^ 2) + (∑ uv ∈ low, d uv ^ 2) =
      ∑ uv ∈ U, d uv ^ 2 := Finset.sum_filter_add_sum_filter_not U P (fun uv => d uv ^ 2)
  have hheavy := three_sum_heavy_sq_le_two_sum_sq G t hfree
  change 3 * (∑ uv ∈ U.filter P, d uv ^ 2) ≤ 2 * (∑ uv ∈ U, d uv ^ 2) at hheavy
  have htotal : (∑ uv ∈ U, d uv ^ 2) ≤ 3 * (∑ uv ∈ low, d uv ^ 2) := by omega
  calc
    (∑ uv ∈ offDiagPairs, (commonNeighbors G uv.1 uv.2).card ^ 2) ≤
        3 * (∑ uv ∈ low, d uv ^ 2) := htotal
    _ ≤ 3 * ((threshold t) ^ 2 * (Fintype.card V) ^ 2) := Nat.mul_le_mul_left 3 hlow
    _ = 3 * (threshold t) ^ 2 * (Fintype.card V) ^ 2 := by ring

/-- The total off-diagonal codegree is at most `2 K n²`, where
`K = 8 + 3t`.  This applies Cauchy--Schwarz to the preceding square bound. -/
theorem sum_offdiag_codegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (envelope t).Free G) :
    (∑ uv ∈ offDiagPairs, (commonNeighbors G uv.1 uv.2).card) ≤
      2 * threshold t * (Fintype.card V) ^ 2 := by
  classical
  let U : Finset (V × V) := offDiagPairs
  let d : V × V → ℕ := fun uv => (commonNeighbors G uv.1 uv.2).card
  let D := ∑ uv ∈ U, d uv
  let M := threshold t * (Fintype.card V) ^ 2
  have hsquares := sum_offdiag_codegree_sq_le G t hfree
  change (∑ uv ∈ U, d uv ^ 2) ≤
    3 * (threshold t) ^ 2 * (Fintype.card V) ^ 2 at hsquares
  have hcauchy : D ^ 2 ≤ U.card * ∑ uv ∈ U, d uv ^ 2 := by
    simpa [D] using (sq_sum_le_card_mul_sum_sq (s := U) (f := d))
  have hDsq : D ^ 2 ≤ 3 * M ^ 2 := by
    calc
      D ^ 2 ≤ U.card * ∑ uv ∈ U, d uv ^ 2 := hcauchy
      _ ≤ (Fintype.card V) ^ 2 *
          (3 * (threshold t) ^ 2 * (Fintype.card V) ^ 2) :=
        Nat.mul_le_mul offDiagPairs_card_le hsquares
      _ = 3 * M ^ 2 := by dsimp [M]; ring
  have hD : D ≤ 2 * M := by
    by_contra hn
    have hgt : 2 * M < D := Nat.lt_of_not_ge hn
    have hp := Nat.pow_lt_pow_left hgt (by norm_num : 2 ≠ 0)
    have hm : 3 * M ^ 2 ≤ (2 * M) ^ 2 := by nlinarith
    omega
  change D ≤ 2 * threshold t * (Fintype.card V) ^ 2
  dsimp [M] at hD
  nlinarith

/-- An explicit coefficient depending only on `t`; it equals `17 + 6t`. -/
def coefficient (t : ℕ) : ℕ := 2 * threshold t + 1

theorem coefficient_eq (t : ℕ) : coefficient t = 17 + 6 * t := by
  simp only [coefficient, threshold]
  omega

/-- Counting two-step walks, including the diagonal, bounds the sum of
squared degrees by `(17 + 6t)n²`. -/
theorem sum_degree_sq_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (envelope t).Free G) :
    (∑ x : V, G.degree x ^ 2) ≤ coefficient t * (Fintype.card V) ^ 2 := by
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
      ∑ uv ∈ offDiagPairs, (commonNeighbors G uv.1 uv.2).card := by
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
      _ = _ := by rw [hdiag]; rfl
  have hdegrees : (∑ u : V, G.degree u) ≤ (Fintype.card V) ^ 2 := by
    calc
      (∑ u : V, G.degree u) ≤ ∑ _u : V, Fintype.card V := by
        apply Finset.sum_le_sum
        intro u _
        exact (G.degree_lt_card_verts u).le
      _ = (Fintype.card V) ^ 2 := by simp [pow_two]
  have hoff := sum_offdiag_codegree_le G t hfree
  have hcount := Erdos713C4Upper.sum_common_neighbors_eq_sum_degree_sq G
  change (∑ u : V, ∑ v : V, (commonNeighbors G u v).card) = _ at hcount
  calc
    (∑ x : V, G.degree x ^ 2) =
        (∑ u : V, G.degree u) +
          ∑ uv ∈ offDiagPairs, (commonNeighbors G uv.1 uv.2).card := by
      rw [← hcount, hsplit]
    _ ≤ (Fintype.card V) ^ 2 + 2 * threshold t * (Fintype.card V) ^ 2 :=
      Nat.add_le_add hdegrees hoff
    _ = coefficient t * (Fintype.card V) ^ 2 := by simp only [coefficient]; ring

/-- For every finite envelope-free host with `n` vertices and `e` edges,
`4e² ≤ (17 + 6t)n³`. -/
theorem envelope_free_edge_sq_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (envelope t).Free G) :
    4 * G.edgeFinset.card ^ 2 ≤ coefficient t * (Fintype.card V) ^ 3 := by
  classical
  have hcauchy : (∑ x : V, G.degree x) ^ 2 ≤
      Fintype.card V * ∑ x : V, G.degree x ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x : V => G.degree x))
  rw [G.sum_degrees_eq_twice_card_edges] at hcauchy
  calc
    4 * G.edgeFinset.card ^ 2 = (2 * G.edgeFinset.card) ^ 2 := by ring
    _ ≤ Fintype.card V * ∑ x : V, G.degree x ^ 2 := hcauchy
    _ ≤ Fintype.card V * (coefficient t * (Fintype.card V) ^ 2) :=
      Nat.mul_le_mul_left _ (sum_degree_sq_le G t hfree)
    _ = coefficient t * (Fintype.card V) ^ 3 := by ring

open scoped Classical in
/-- The explicit cubic bound for Mathlib's extremal number, for every `n`
and `t`, including the empty-supremum convention. -/
theorem extremal_envelope_sq_le (n t : ℕ) :
    4 * (extremalNumber n (envelope t)) ^ 2 ≤ coefficient t * n ^ 3 := by
  classical
  have hmono : Monotone (fun m : ℕ => 4 * m ^ 2) := by
    intro a b hab
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hab 2)
  unfold extremalNumber
  change (fun m : ℕ => 4 * m ^ 2)
    (Finset.sup {G : SimpleGraph (Fin n) | (envelope t).Free G}
      (fun G => G.edgeFinset.card)) ≤ _
  calc
    _ = Finset.sup {G : SimpleGraph (Fin n) | (envelope t).Free G}
          (fun G => 4 * G.edgeFinset.card ^ 2) :=
      Finset.apply_sup_eq_sup_comp_of_linearOrder (fun m : ℕ => 4 * m ^ 2) hmono (by simp)
    _ ≤ _ := by
      apply Finset.sup_le
      intro G hG
      have hfree : (envelope t).Free G := by simpa using hG
      simpa only [Fintype.card_fin] using envelope_free_edge_sq_le G t hfree

/-- The same scaled extremal bound with the coefficient fully expanded. -/
theorem extremal_envelope_sq_le_explicit (n t : ℕ) :
    4 * (extremalNumber n (envelope t)) ^ 2 ≤ (17 + 6 * t) * n ^ 3 := by
  simpa only [coefficient_eq] using extremal_envelope_sq_le n t

/-- In particular, the requested unscaled natural inequality holds with
`C_t = 17 + 6t`. -/
theorem extremal_envelope_sq_le_unscaled (n t : ℕ) :
    (extremalNumber n (envelope t)) ^ 2 ≤ (17 + 6 * t) * n ^ 3 := by
  have h := extremal_envelope_sq_le n t
  rw [coefficient_eq] at h
  omega

open scoped Classical in
/-- Every graph contained in an envelope inherits the same bound, regardless
of its own vertex type or order. -/
theorem extremal_subgraph_sq_le {W : Type*} (H : SimpleGraph W) (n t : ℕ)
    (hsub : H ⊑ envelope t) :
    4 * (extremalNumber n H) ^ 2 ≤ coefficient t * n ^ 3 := by
  have hmono : extremalNumber n H ≤ extremalNumber n (envelope t) := hsub.extremalNumber_le
  calc
    4 * (extremalNumber n H) ^ 2 ≤ 4 * (extremalNumber n (envelope t)) ^ 2 := by gcongr
    _ ≤ coefficient t * n ^ 3 := extremal_envelope_sq_le n t

/-- A natural cubic square bound implies an explicit real `n^(3/2)` bound. -/
theorem real_rpow_bound_of_sq_le (m n c : ℕ) (h : 4 * m ^ 2 ≤ c * n ^ 3) :
    (m : ℝ) ≤ (Real.sqrt (c : ℝ) / 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hreal : (4 : ℝ) * (m : ℝ) ^ 2 ≤ (c : ℝ) * (n : ℝ) ^ 3 := by
    exact_mod_cast h
  have hpower : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    calc
      ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = (n : ℝ) ^ ((3 / 2 : ℝ) * (2 : ℝ)) :=
        (Real.rpow_mul (by positivity) _ _).symm
      _ = (n : ℝ) ^ 3 := by norm_num [Real.rpow_natCast]
  have hp : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsquare : ((2 : ℝ) * (m : ℝ)) ^ 2 ≤
      (Real.sqrt (c : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg c), hpower]
    nlinarith [hreal]
  have hroot := (sq_le_sq₀ (by positivity : 0 ≤ (2 : ℝ) * (m : ℝ))
    (mul_nonneg (Real.sqrt_nonneg _) hp)).mp hsquare
  nlinarith

/-- Every graph contained in an envelope has the indicated explicit real
upper bound for all `n`. -/
theorem extremal_subgraph_le_rpow {W : Type*} (H : SimpleGraph W) (n t : ℕ)
    (hsub : H ⊑ envelope t) :
    (extremalNumber n H : ℝ) ≤
      (Real.sqrt (coefficient t : ℝ) / 2) * (n : ℝ) ^ (3 / 2 : ℝ) :=
  real_rpow_bound_of_sq_le _ _ _ (extremal_subgraph_sq_le H n t hsub)

/-- An explicit real bound for the envelope itself, with coefficient
`√(17 + 6t) / 2`. -/
theorem extremal_envelope_le_rpow (n t : ℕ) :
    (extremalNumber n (envelope t) : ℝ) ≤
      (Real.sqrt ((17 + 6 * t : ℕ) : ℝ) / 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  simpa only [coefficient_eq] using extremal_subgraph_le_rpow (envelope t) n t
    (SimpleGraph.IsContained.refl _)

/-- Uniformly for each fixed `t`, every ordinary subgraph of `envelope t`
has extremal number `O(n^(3/2))`. -/
theorem extremal_subgraph_isBigO {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hsub : H ⊑ envelope t) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt (coefficient t : ℝ) / 2)
    (Filter.Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using
      extremal_subgraph_le_rpow H n t hsub

/-- The `O(n^(3/2))` estimate for the envelope itself, for every `t`. -/
theorem extremal_envelope_isBigO (t : ℕ) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n (envelope t) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  extremal_subgraph_isBigO (envelope t) t (SimpleGraph.IsContained.refl _)

/-- The envelope is a subgraph of the complete bipartite graph on the
specified left and right sides. -/
theorem envelope_le_completeBipartite (t : ℕ) :
    envelope t ≤ completeBipartiteGraph (Fin 3) (Fin 2 ⊕ (Fin 3 × Fin t)) := by
  intro u v huv
  cases u <;> cases v <;> simp_all [envelope, completeBipartiteGraph]

open scoped Classical in
/-- A finite bipartite graph with at most three left vertices and at most
 two right vertices adjacent to every left vertex embeds into an envelope.
 The parameter is the entire size of the right side, so isolated vertices
 are included, and no induced-copy hypothesis is used. -/
theorem contained_envelope_of_few_full {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R))
    (hbip : H ≤ completeBipartiteGraph L R) (hleft : Fintype.card L ≤ 3)
    (hfull : Nat.card {r : R // ∀ l : L, H.Adj (Sum.inl l) (Sum.inr r)} ≤ 2) :
    H ⊑ envelope (Fintype.card R) := by
  classical
  let full : R → Prop := fun r => ∀ l : L, H.Adj (Sum.inl l) (Sum.inr r)
  let eL : L ↪ Fin 3 := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hleft))
  let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  have hUcard : Fintype.card {r : R // full r} ≤ 2 := by
    rw [Fintype.card_eq_nat_card]
    exact hfull
  let eU : {r : R // full r} ↪ Fin 2 := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using hUcard))
  let missing (r : R) (hr : ¬ full r) : L := Classical.choose (not_forall.mp hr)
  have hmissing (r : R) (hr : ¬ full r) :
      ¬ H.Adj (Sum.inl (missing r hr)) (Sum.inr r) :=
    Classical.choose_spec (not_forall.mp hr)
  let label (r : R) : Fin 2 ⊕ (Fin 3 × Fin (Fintype.card R)) :=
    if hr : full r then Sum.inl (eU ⟨r, hr⟩)
    else Sum.inr (eL (missing r hr), eR r)
  have hlabel : Function.Injective label := by
    intro r s heq
    by_cases hr : full r <;> by_cases hs : full s
    · simp only [label, dif_pos hr, dif_pos hs, Sum.inl.injEq] at heq
      exact congrArg Subtype.val (eU.injective heq)
    · simp [label, hr, hs] at heq
    · simp [label, hr, hs] at heq
    · simp only [label, dif_neg hr, dif_neg hs, Sum.inr.injEq, Prod.mk.injEq] at heq
      exact eR.injective heq.2
  have hcross (l : L) (r : R) (hadj : H.Adj (Sum.inl l) (Sum.inr r)) :
      (envelope (Fintype.card R)).Adj (Sum.inl (eL l)) (Sum.inr (label r)) := by
    by_cases hr : full r
    · simp [label, hr]
    · have hne : eL l ≠ eL (missing r hr) := by
        intro heq
        have heq' : l = missing r hr := eL.injective heq
        rw [heq'] at hadj
        exact hmissing r hr hadj
      simpa only [label, dif_neg hr, envelope_adj_missing] using hne
  let f : L ⊕ R → Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin (Fintype.card R))) :=
    Sum.map eL label
  have hinj : Function.Injective f := Sum.map_injective.mpr ⟨eL.injective, hlabel⟩
  let φ : H →g envelope (Fintype.card R) := {
    toFun := f
    map_rel' := by
      intro u v huv
      rcases u with l | r <;> rcases v with l' | r'
      · have hh := hbip huv
        simp [completeBipartiteGraph] at hh
      · exact hcross l r' huv
      · exact (hcross l' r huv.symm).symm
      · have hh := hbip huv
        simp [completeBipartiteGraph] at hh
  }
  exact ⟨⟨φ, hinj⟩⟩

/-- If the left side has fewer than three vertices, one unused left slot
accommodates every right vertex, even if all right vertices are universal
on the original left side. -/
theorem contained_envelope_of_left_lt_three {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R))
    (hbip : H ≤ completeBipartiteGraph L R) (hleft : Fintype.card L < 3) :
    H ⊑ envelope (Fintype.card R) := by
  classical
  let eL : L ↪ Fin 3 := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fin]
    omega))
  let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  have hlt : ((Finset.univ : Finset L).image eL).card <
      (Finset.univ : Finset (Fin 3)).card := by
    have hcard := Finset.card_image_le (s := (Finset.univ : Finset L)) (f := eL)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard ⊢
    omega
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hne (l : L) : eL l ≠ j := by
    intro heq
    apply hj
    rw [← heq]
    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
  let label : R → Fin 2 ⊕ (Fin 3 × Fin (Fintype.card R)) := fun r =>
    Sum.inr (j, eR r)
  have hlabel : Function.Injective label := by
    intro r s heq
    apply eR.injective
    have hh : (j, eR r) = (j, eR s) := Sum.inr.inj heq
    exact congrArg Prod.snd hh
  let f : L ⊕ R → Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin (Fintype.card R))) :=
    Sum.map eL label
  have hinj : Function.Injective f := Sum.map_injective.mpr ⟨eL.injective, hlabel⟩
  let φ : H →g envelope (Fintype.card R) := {
    toFun := f
    map_rel' := by
      intro u v huv
      rcases u with l | r <;> rcases v with l' | r'
      · have hh := hbip huv
        simp [completeBipartiteGraph] at hh
      · exact (envelope_adj_missing _ _ _ _).mpr (hne l)
      · exact ((envelope_adj_missing _ _ _ _).mpr (hne l')).symm
      · have hh := hbip huv
        simp [completeBipartiteGraph] at hh
  }
  exact ⟨⟨φ, hinj⟩⟩

open scoped Classical in
/-- Structural criterion: a bipartite graph with a side of size at most
three is contained in an envelope whenever either that side has at most two
vertices, or at most two vertices of the other side are universal to it. -/
theorem contained_envelope_of_small_side {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R))
    (hbip : H ≤ completeBipartiteGraph L R) (hleft : Fintype.card L ≤ 3)
    (hcriterion : Fintype.card L ≤ 2 ∨
      Nat.card {r : R // ∀ l : L, H.Adj (Sum.inl l) (Sum.inr r)} ≤ 2) :
    H ⊑ envelope (Fintype.card R) := by
  rcases hcriterion with hsmall | hfew
  · exact contained_envelope_of_left_lt_three H hbip (by omega)
  · exact contained_envelope_of_few_full H hbip hleft hfew

open scoped Classical in
/-- An explicit finite bound for an arbitrary bipartite graph with a small
side satisfying the displayed universal-vertex criterion.  The opposite
side is arbitrary and can have any finite order. -/
theorem extremal_small_side_sq_le {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R))
    (hbip : H ≤ completeBipartiteGraph L R) (hleft : Fintype.card L ≤ 3)
    (hcriterion : Fintype.card L ≤ 2 ∨
      Nat.card {r : R // ∀ l : L, H.Adj (Sum.inl l) (Sum.inr r)} ≤ 2)
    (n : ℕ) :
    4 * (extremalNumber n H) ^ 2 ≤ (17 + 6 * Fintype.card R) * n ^ 3 := by
  simpa only [coefficient_eq] using
    extremal_subgraph_sq_le H n (Fintype.card R)
      (contained_envelope_of_small_side H hbip hleft hcriterion)

open scoped Classical in
/-- Broad three-side case: the opposite side may be arbitrarily large; at
most two of its vertices may see all three left vertices.  The theorem also
covers every bipartite graph with a side of size at most two, with no
restriction on the opposite side. -/
theorem extremal_small_side_isBigO {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R))
    (hbip : H ≤ completeBipartiteGraph L R) (hleft : Fintype.card L ≤ 3)
    (hcriterion : Fintype.card L ≤ 2 ∨
      Nat.card {r : R // ∀ l : L, H.Adj (Sum.inl l) (Sum.inr r)} ≤ 2) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  extremal_subgraph_isBigO H (Fintype.card R)
    (contained_envelope_of_small_side H hbip hleft hcriterion)

open scoped Classical in
/-- An unlabelled bipartite graph satisfying the small-side criterion is
contained in an envelope.  Vertices outside the named other side, including
isolated vertices, are retained in the complement side. -/
theorem contained_envelope_of_bipartition {V : Type*} [Fintype V]
    (H : SimpleGraph V) (s other : Set V) (hbip : H.IsBipartiteWith s other)
    (hleft : s.ncard ≤ 3)
    (hcriterion : s.ncard ≤ 2 ∨
      Nat.card {r : (sᶜ : Set V) // ∀ l : s, H.Adj l.val r.val} ≤ 2) :
    H ⊑ envelope sᶜ.ncard := by
  classical
  have hcomp : H.IsBipartiteWith s sᶜ := by
    refine ⟨disjoint_compl_right, ?_⟩
    intro x y hxy
    rcases hbip.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hx, Set.disjoint_right.mp hbip.disjoint hy⟩
    · exact Or.inr ⟨Set.disjoint_right.mp hbip.disjoint hx, hy⟩
  let e : s ⊕ (sᶜ : Set V) ≃ V := Equiv.Set.sumCompl s
  let H' : SimpleGraph (s ⊕ (sᶜ : Set V)) := H.comap e
  have hbip' : H' ≤ completeBipartiteGraph s (sᶜ : Set V) := by
    intro u v huv
    rcases u with l | r <;> rcases v with l' | r'
    · have hh : H.Adj l.val l'.val := by
        simpa [H', e] using huv
      rcases hcomp.mem_of_adj hh with ⟨_, hz⟩ | ⟨hz, _⟩
      · exact (hz l'.property).elim
      · exact (hz l.property).elim
    · simp [completeBipartiteGraph]
    · simp [completeBipartiteGraph]
    · have hh : H.Adj r.val r'.val := by
        simpa [H', e] using huv
      rcases hcomp.mem_of_adj hh with ⟨hz, _⟩ | ⟨_, hz⟩
      · exact (r.property hz).elim
      · exact (r'.property hz).elim
  have hleft' : Fintype.card s ≤ 3 := by
    simpa only [Set.fintypeCard_eq_ncard] using hleft
  have hcriterion' : Fintype.card s ≤ 2 ∨
      Nat.card {r : (sᶜ : Set V) //
        ∀ l : s, H'.Adj (Sum.inl l) (Sum.inr r)} ≤ 2 := by
    rcases hcriterion with hsmall | hfew
    · left
      simpa only [Set.fintypeCard_eq_ncard] using hsmall
    · right
      simpa only [H', SimpleGraph.comap_adj, e, Equiv.Set.sumCompl_apply_inl,
        Equiv.Set.sumCompl_apply_inr] using hfew
  have hcontained : H' ⊑ envelope (Fintype.card (sᶜ : Set V)) :=
    contained_envelope_of_small_side H' hbip' hleft' hcriterion'
  have hiso : H ⊑ H' := (SimpleGraph.Iso.comap e H).symm.isContained
  rw [← Set.fintypeCard_eq_ncard (sᶜ : Set V)]
  exact hiso.trans hcontained

open scoped Classical in
/-- An unlabelled finite-graph version of the explicit three-side bound. -/
theorem extremal_bipartition_sq_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (s other : Set V) (hbip : H.IsBipartiteWith s other)
    (hleft : s.ncard ≤ 3)
    (hcriterion : s.ncard ≤ 2 ∨
      Nat.card {r : (sᶜ : Set V) // ∀ l : s, H.Adj l.val r.val} ≤ 2)
    (n : ℕ) :
    4 * (extremalNumber n H) ^ 2 ≤ (17 + 6 * sᶜ.ncard) * n ^ 3 := by
  simpa only [coefficient_eq] using
    extremal_subgraph_sq_le H n sᶜ.ncard
      (contained_envelope_of_bipartition H s other hbip hleft hcriterion)

open scoped Classical in
/-- For any finite bipartite graph with a side of size at most three, at
most two universal vertices on the opposite side suffice for an
`O(n^(3/2))` extremal bound.  If the side has size at most two, the
universal-vertex condition is not needed. -/
theorem extremal_bipartition_isBigO {V : Type*} [Fintype V]
    (H : SimpleGraph V) (s other : Set V) (hbip : H.IsBipartiteWith s other)
    (hleft : s.ncard ≤ 3)
    (hcriterion : s.ncard ≤ 2 ∨
      Nat.card {r : (sᶜ : Set V) // ∀ l : s, H.Adj l.val r.val} ≤ 2) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  extremal_subgraph_isBigO H sᶜ.ncard
    (contained_envelope_of_bipartition H s other hbip hleft hcriterion)

/-- The displayed left and right sets form a bipartition of the envelope. -/
theorem envelope_isBipartiteWith (t : ℕ) :
    (envelope t).IsBipartiteWith
      (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin t))))
      (Set.range (Sum.inr : (Fin 2 ⊕ (Fin 3 × Fin t)) →
        Fin 3 ⊕ (Fin 2 ⊕ (Fin 3 × Fin t)))) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro v hvL hvR
    rcases hvL with ⟨i, rfl⟩
    rcases hvR with ⟨j, hj⟩
    cases hj
  · intro p q hpq
    cases p <;> cases q <;> simp_all [envelope]

/-- In particular, each envelope is bipartite. -/
theorem envelope_isBipartite (t : ℕ) : (envelope t).IsBipartite :=
  (envelope_isBipartiteWith t).isBipartite

/-- Every envelope contains a four-cycle, already on the two universal
right vertices and any two of the left vertices. -/
theorem K22_contained_envelope (t : ℕ) :
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ envelope t := by
  classical
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨{Sum.inl (0 : Fin 3), Sum.inl (1 : Fin 3)},
    {Sum.inr (Sum.inl (0 : Fin 2)), Sum.inr (Sum.inl (1 : Fin 2))}, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro u hu v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      exact envelope_adj_universal _ _ _

/-- Small concrete checks of the labeled construction. -/
example : (envelope 0).edgeFinset.card = 6 := by decide
example : (envelope 1).edgeFinset.card = 12 := by decide
example : (envelope 2).edgeFinset.card = 18 := by decide

end Erdos713ThreeSide

/-! ## Axiom audit

These commands check the transitive dependencies of the embedding, counting,
and main finite and asymptotic results.  The intended axioms are only Lean's
standard `propext`, `Classical.choice`, and `Quot.sound` (or a subset).
-/
#print axioms Erdos713ThreeSide.envelope_vertex_card
#print axioms Erdos713ThreeSide.envelope_isBipartite
#print axioms Erdos713ThreeSide.K22_contained_envelope
#print axioms Erdos713ThreeSide.envelope_contained_of_maps
#print axioms Erdos713ThreeSide.greedy_fin_selection
#print axioms Erdos713ThreeSide.greedy_selection
#print axioms Erdos713ThreeSide.envelope_contained_of_heavy_triangle
#print axioms Erdos713ThreeSide.heavy_induce_cliqueFree
#print axioms Erdos713ThreeSide.triangle_free_four_mul_edges_le
#print axioms Erdos713ThreeSide.two_sum_heavy_offdiag_le_sum_codegree_sq
#print axioms Erdos713ThreeSide.sum_offdiag_codegree_sq_le
#print axioms Erdos713ThreeSide.sum_offdiag_codegree_le
#print axioms Erdos713ThreeSide.sum_degree_sq_le
#print axioms Erdos713ThreeSide.envelope_free_edge_sq_le
#print axioms Erdos713ThreeSide.extremal_envelope_sq_le
#print axioms Erdos713ThreeSide.extremal_envelope_sq_le_explicit
#print axioms Erdos713ThreeSide.extremal_envelope_sq_le_unscaled
#print axioms Erdos713ThreeSide.extremal_subgraph_sq_le
#print axioms Erdos713ThreeSide.extremal_envelope_le_rpow
#print axioms Erdos713ThreeSide.extremal_subgraph_isBigO
#print axioms Erdos713ThreeSide.extremal_envelope_isBigO
#print axioms Erdos713ThreeSide.contained_envelope_of_small_side
#print axioms Erdos713ThreeSide.extremal_small_side_sq_le
#print axioms Erdos713ThreeSide.extremal_small_side_isBigO
#print axioms Erdos713ThreeSide.contained_envelope_of_bipartition
#print axioms Erdos713ThreeSide.extremal_bipartition_sq_le
#print axioms Erdos713ThreeSide.extremal_bipartition_isBigO
