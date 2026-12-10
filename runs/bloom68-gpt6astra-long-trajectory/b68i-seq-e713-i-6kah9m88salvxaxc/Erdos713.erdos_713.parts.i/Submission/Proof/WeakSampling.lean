import Submission.Proof.WeakSplitting

/-! Independent Bernoulli sampling of physical UNDIRECTED edges. All outcomes
are spanning physical subgraphs, including the original isolated vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
namespace WeakSector
attribute [local instance 2000] graphDecidable
variable {V : Type*} [Fintype V]

noncomputable abbrev samplingEq (V : Type*) : DecidableEq (Sym2 V) :=
  fun a b => Classical.propDecidable (a = b)
noncomputable abbrev samplingFintype (V : Type*) [Fintype V] : Fintype (Sym2 V → Bool) :=
  @Pi.instFintype (Sym2 V) (fun _ => Bool) (samplingEq V) Sym2.instFintype (fun _ => Bool.fintype)
attribute [local instance 2000] samplingFintype

noncomputable def edgeLaw (t : Sym2 V → ℝ) (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) :
    FiniteLaw (Sym2 V → Bool) := FiniteLaw.independent (fun e => FiniteLaw.bernoulli (t e) (h0 e) (h1 e))

noncomputable def sampledGraph (G : SimpleGraph V) (ω : Sym2 V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ω s(x,y) = true
  symm := ⟨fun x y h => ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

lemma sampledGraph_le (G : SimpleGraph V) (ω : Sym2 V → Bool) : sampledGraph G ω ≤ G := fun _ _ h => h.1

lemma sampled_edge_mem (G : SimpleGraph V) (ω : Sym2 V → Bool) (e : Sym2 V) :
    e ∈ (sampledGraph G ω).edgeFinset ↔ e ∈ G.edgeFinset ∧ ω e = true := by
  induction e using Sym2.ind with
  | _ x y => simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,sampledGraph]

def survives (E : Finset (Sym2 V)) (ω : Sym2 V → Bool) : Prop := ∀ e ∈ E, ω e = true

lemma survives_union (E F : Finset (Sym2 V)) (ω : Sym2 V → Bool) :
    survives (E ∪ F) ω ↔ survives E ω ∧ survives F ω := by
  simp only [survives,mem_union,or_imp,forall_and]

lemma survives_probability (t : Sym2 V → ℝ) (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1)
    (E : Finset (Sym2 V)) : (edgeLaw t h0 h1).prob (survives E) = ∏ e ∈ E, t e := by
  unfold edgeLaw survives
  have h := FiniteLaw.independent_prob (fun e => FiniteLaw.bernoulli (t e) (h0 e) (h1 e))
    E (fun _ x => x = true)
  simp only [FiniteLaw.bernoulli_true] at h
  exact h


noncomputable def squareProduct (t : Sym2 V → ℝ) (q : SquareKey V) : ℝ := ∏ e ∈ squareEdges q, t e

lemma squareProduct_nonneg (t : Sym2 V → ℝ) (h0 : ∀ e, 0 ≤ t e) (q : SquareKey V) :
    0 ≤ squareProduct t q := prod_nonneg (fun e _ => h0 e)

lemma sampled_square_iff (G : SimpleGraph V) (ω : Sym2 V → Bool) {q : SquareKey V}
    (hq : q ∈ squares G) : q ∈ squares (sampledGraph G ω) ↔ survives (squareEdges q) ω := by
  constructor
  · intro hs e he
    exact (sampled_edge_mem G ω e).1 (square_edges_subset (sampledGraph G ω) hs he) |>.2
  · intro h
    apply square_restrict G (sampledGraph G ω) hq
    intro e he
    exact (sampled_edge_mem G ω e).2 ⟨square_edges_subset G hq he,h e he⟩

/-- Full weighted normalizer: every original actual common root is included. -/
noncomputable def pairZ (G : SimpleGraph V) (t : Sym2 V → ℝ) (x y : V) : ℝ :=
  ∑ u ∈ G.neighborFinset x ∩ G.neighborFinset y, t s(x,u) * t s(y,u)

lemma pairZ_comm (G : SimpleGraph V) (t : Sym2 V → ℝ) (x y : V) : pairZ G t x y = pairZ G t y x := by
  simp only [pairZ,inter_comm,mul_comm]

noncomputable def diagonalZ (G : SimpleGraph V) (t : Sym2 V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨pairZ G t,pairZ_comm G t⟩

noncomputable def weakKey (G : SimpleGraph V) (t : Sym2 V → ℝ) (R : ℝ) : SquareKey V → Prop :=
  Sym2.lift ⟨fun p q => diagonalZ G t p ≤ R ∧ diagonalZ G t q ≤ R,fun _ _ => propext and_comm⟩

noncomputable def allowedKey (B : Set (Sym2 V)) : SquareKey V → Prop :=
  Sym2.lift ⟨fun p q => p ∉ B ∧ q ∉ B,fun _ _ => propext and_comm⟩

noncomputable def weakSquares (G : SimpleGraph V) (t : Sym2 V → ℝ) (B : Set (Sym2 V)) (R : ℝ) :
    Finset (SquareKey V) := (squares G).filter fun q => allowedKey B q ∧ weakKey G t R q

noncomputable def weakMass (G : SimpleGraph V) (t : Sym2 V → ℝ) (B : Set (Sym2 V)) (R b : ℝ) : ℝ :=
  ∑ q ∈ weakSquares G t B R, b * squareProduct t q

noncomputable def diagonalEdges (x y a b : V) : Finset (Sym2 V) := {s(x,a),s(x,b),s(y,a),s(y,b)}

lemma diagonalEdges_square (x y a b : V) : diagonalEdges x y a b = squareEdges (squareKey (x,a) (b,y)) := by
  rw [squareEdges_key]
  ext e
  simp only [diagonalEdges,mem_insert,mem_singleton]
  simp only [Sym2.eq_swap]
  tauto

lemma diagonalEdges_comm (x y a b : V) : diagonalEdges x y a b = diagonalEdges a b x y := by
  ext e
  simp only [diagonalEdges,mem_insert,mem_singleton]
  simp only [Sym2.eq_swap]
  tauto

noncomputable def extraRoots (G : SimpleGraph V) (x y a b : V) : Finset V :=
  (G.neighborFinset x ∩ G.neighborFinset y) \ {a,b}

lemma extra_root_edges_fresh (G : SimpleGraph V) (x y a b u : V) (hu : u ∈ extraRoots G x y a b) :
    Disjoint (diagonalEdges x y a b) ({s(x,u),s(y,u)} : Finset (Sym2 V)) := by
  obtain ⟨hcommon,hout⟩ := mem_sdiff.1 hu
  have hxu := ((mem_inter.1 hcommon).1 : u ∈ G.neighborFinset x)
  have hyu := ((mem_inter.1 hcommon).2 : u ∈ G.neighborFinset y)
  have hx : x ≠ u := ((G.mem_neighborFinset x u).1 hxu).ne
  have hy : y ≠ u := ((G.mem_neighborFinset y u).1 hyu).ne
  have hua : u ≠ a := fun h => hout (by simp [h])
  have hub : u ≠ b := fun h => hout (by simp [h])
  apply disjoint_left.2
  intro e he hf
  simp only [diagonalEdges,mem_insert,mem_singleton] at he hf
  rcases he with rfl | rfl | rfl | rfl <;>
    simp only [Sym2.eq_iff] at hf <;> aesop

lemma extraRoots_sample (G : SimpleGraph V) (ω : Sym2 V → Bool) (x y a b : V) :
    extraRoots (sampledGraph G ω) x y a b = (extraRoots G x y a b).filter
      (fun u => ω s(x,u) = true ∧ ω s(y,u) = true) := by
  ext u
  simp only [extraRoots,mem_sdiff,mem_inter,SimpleGraph.mem_neighborFinset,
    sampledGraph,mem_filter]
  tauto

/-- Conditional on the four edges, exactly TWO forced roots are already
present. This is an equality of actual physical cardinalities. -/
lemma sampled_codeg_two_add (G : SimpleGraph V) (ω : Sym2 V → Bool) (x y a b : V)
    (hab : a ≠ b) (hxa : G.Adj x a) (hxb : G.Adj x b) (hya : G.Adj y a) (hyb : G.Adj y b)
    (hS : survives (diagonalEdges x y a b) ω) :
    codeg (sampledGraph G ω) x y = 2 + (extraRoots (sampledGraph G ω) x y a b).card := by
  have ha : a ∈ (sampledGraph G ω).neighborFinset x ∩ (sampledGraph G ω).neighborFinset y := by
    simp only [mem_inter,SimpleGraph.mem_neighborFinset,sampledGraph]
    exact ⟨⟨hxa,hS _ (by simp [diagonalEdges])⟩,⟨hya,hS _ (by simp [diagonalEdges])⟩⟩
  have hb : b ∈ (sampledGraph G ω).neighborFinset x ∩ (sampledGraph G ω).neighborFinset y := by
    simp only [mem_inter,SimpleGraph.mem_neighborFinset,sampledGraph]
    exact ⟨⟨hxb,hS _ (by simp [diagonalEdges])⟩,⟨hyb,hS _ (by simp [diagonalEdges])⟩⟩
  have he := card_sdiff_add_card_eq_card (s := ({a,b} : Finset V))
    (insert_subset_iff.2 ⟨ha,singleton_subset_iff.2 hb⟩)
  simp only [card_pair hab] at he
  dsimp [codeg,extraRoots]
  omega

/-- Unnormalized conditional expectation. This equality is valid also when
the square product is zero, so there is no division by a null event. -/
theorem extraRoots_survival_expectation (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (x y a b : V) (hxy : x ≠ y) :
    (edgeLaw t h0 h1).expect (fun ω => if survives (diagonalEdges x y a b) ω then
      ((extraRoots (sampledGraph G ω) x y a b).card : ℝ) else 0) =
      (∏ e ∈ diagonalEdges x y a b, t e) *
        ∑ u ∈ extraRoots G x y a b, t s(x,u)*t s(y,u) := by
  let μ := edgeLaw t h0 h1
  let E := diagonalEdges x y a b
  let U := extraRoots G x y a b
  have he (ω : Sym2 V → Bool) :
      (if survives E ω then ((extraRoots (sampledGraph G ω) x y a b).card : ℝ) else 0) =
      ∑ u ∈ U, if survives E ω ∧ (ω s(x,u) = true ∧ ω s(y,u) = true) then (1 : ℝ) else 0 := by
    rw [extraRoots_sample]
    by_cases hS : survives E ω
    · simp only [hS,if_true,true_and,card_eq_sum_ones,sum_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      rfl
    · simp [hS]
  have hprob (u : V) (hu : u ∈ U) :
      μ.prob (fun ω => survives E ω ∧ (ω s(x,u) = true ∧ ω s(y,u) = true)) =
        (∏ e ∈ E, t e) * (t s(x,u)*t s(y,u)) := by
    have hf : s(x,u) ≠ s(y,u) := by simp only [ne_eq,Sym2.eq_iff]; aesop
    have hp : (fun ω => survives E ω ∧ (ω s(x,u) = true ∧ ω s(y,u) = true)) =
        survives (E ∪ {s(x,u),s(y,u)}) := by
      funext ω
      apply propext
      simp [survives,and_assoc,and_comm]
    rw [hp,survives_probability]
    rw [prod_union (extra_root_edges_fresh G x y a b u hu)]
    simp [hf,E]
  change μ.expect (fun ω => if survives E ω then
    ((extraRoots (sampledGraph G ω) x y a b).card : ℝ) else 0) =
    (∏ e ∈ E, t e) * ∑ u ∈ U, t s(x,u)*t s(y,u)
  simp_rw [he,FiniteLaw.expect_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  convert hprob u hu using 1
  unfold FiniteLaw.expect FiniteLaw.prob
  apply sum_congr rfl
  intro ω _
  by_cases h : survives E ω ∧ (ω s(x,u) = true ∧ ω s(y,u) = true) <;> simp [h]

lemma extraRoots_expectation_le (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (x y a b : V) (hxy : x ≠ y) :
    (edgeLaw t h0 h1).expect (fun ω => if survives (diagonalEdges x y a b) ω then
      ((extraRoots (sampledGraph G ω) x y a b).card : ℝ) else 0) ≤
      (∏ e ∈ diagonalEdges x y a b, t e) * pairZ G t x y := by
  rw [extraRoots_survival_expectation G t h0 h1 x y a b hxy]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun e _ => h0 e))
  exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun u _ _ => mul_nonneg (h0 _) (h0 _))

end WeakSector
