import FormalConjecturesUtil

/-! # A partition with dense internal cuts and sparse external cuts -/

open Finset SimpleGraph

namespace Erdos184.CFS

variable {V : Type*} [DecidableEq V]

private def Valid (U : Finset V) (P : Finset (Finset V)) : Prop :=
  (∀ S ∈ P, S.Nonempty) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = U

private lemma valid_iff {U : Finset V} {P : Finset (Finset V)} :
    Valid U P ↔ (∀ S ∈ P, S.Nonempty) ∧
    (∀ S ∈ P, ∀ T ∈ P, S ≠ T → ∀ x ∈ S, x ∉ T) ∧
    (∀ x, x ∈ U ↔ ∃ S ∈ P, x ∈ S) := by
  simp only [Valid, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, id_eq,
    Finset.disjoint_left, Finset.mem_coe, Finset.ext_iff, Finset.mem_biUnion]
  exact and_congr_right' <| and_congr_right' <| forall_congr' (fun _ => iff_comm)

omit [DecidableEq V] in
private lemma different {A B : Finset V} (hA : A.Nonempty) (h : Disjoint A B) : A ≠ B := by
  intro hh
  subst B
  exact hA.ne_empty (disjoint_self.mp h)

private theorem splitValid {U : Finset V} {P : Finset (Finset V)} (hP : Valid U P)
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (hAB : A ∪ B ∈ P) :
    Valid U (insert A (insert B (P.erase (A ∪ B)))) := by
  rw [valid_iff] at *
  rcases hP with ⟨hpos, hdis, hcov⟩
  rw [Finset.disjoint_left] at hd
  simp only [Finset.mem_insert, Finset.mem_erase] at *
  constructor
  · grind
  constructor
  · intro S hS T hT hST x hx hxT
    grind
  · intro x
    specialize hcov x
    constructor
    · intro hx
      obtain ⟨S, hS, hxS⟩ := hcov.1 hx
      by_cases hs : S = A ∪ B
      · rw [hs, Finset.mem_union] at hxS
        rcases hxS with h|h
        · exact ⟨A, Or.inl rfl, h⟩
        · exact ⟨B, Or.inr (Or.inl rfl), h⟩
      · exact ⟨S, Or.inr (Or.inr ⟨hs,hS⟩), hxS⟩
    · rintro ⟨S, hS, hxS⟩
      apply hcov.2
      rcases hS with rfl | rfl | ⟨_, hS⟩
      · exact ⟨_, hAB, mem_union_left B hxS⟩
      · exact ⟨_, hAB, mem_union_right A hxS⟩
      · exact ⟨_, hS, hxS⟩

private theorem mergeValid {U : Finset V} {P : Finset (Finset V)} (hP : Valid U P)
    {A B : Finset V} (hA : A ∈ P) (hB : B ∈ P) (_hd : A ≠ B) :
    Valid U (insert (A ∪ B) ((P.erase A).erase B)) := by
  rw [valid_iff] at *
  rcases hP with ⟨hpos, hdis, hcov⟩
  simp only [Finset.mem_insert, Finset.mem_erase] at *
  constructor
  · intro S hs
    rcases hs with rfl | ⟨-, -, hs⟩
    · exact (hpos _ hA).inl
    · exact hpos _ hs
  constructor
  · intro S hS T hT hST x hx hxT
    grind
  · intro x
    specialize hcov x
    constructor
    · intro hx
      obtain ⟨S, hS, hxS⟩ := hcov.1 hx
      by_cases hSA : S = A
      · subst S; exact ⟨_, Or.inl rfl, mem_union_left B hxS⟩
      by_cases hSB : S = B
      · subst S; exact ⟨_, Or.inl rfl, mem_union_right A hxS⟩
      exact ⟨_, Or.inr ⟨hSB,hSA,hS⟩, hxS⟩
    · rintro ⟨S, rfl|⟨_,_,hS⟩, hx⟩
      · rcases Finset.mem_union.1 hx with h|h
        · exact hcov.2 ⟨_,hA,h⟩
        · exact hcov.2 ⟨_,hB,h⟩
      · exact hcov.2 ⟨_,hS,hx⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma cross_union_left {A B : Finset V} (C : Finset V) (hd : Disjoint A B) :
    (G.interedges (A ∪ B) C).card = (G.interedges A C).card + (G.interedges B C).card := by
  rw [← Finset.card_union_of_disjoint (G.interedges_disjoint_left hd C)]
  congr 1
  ext p
  simp only [G.mem_interedges_iff, Finset.mem_union]
  tauto

omit [DecidableEq V] in
private lemma cross_comm (A B : Finset V) :
    (G.interedges A B).card = (G.interedges B A).card := by
  let _ : Std.Symm G.Adj := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) A B

private lemma cross_union_right (C : Finset V) {A B : Finset V} (hd : Disjoint A B) :
    (G.interedges C (A ∪ B)).card = (G.interedges C A).card + (G.interedges C B).card := by
  rw [cross_comm G C (A ∪ B), cross_union_left G C hd, cross_comm G A, cross_comm G B]

private def score (d : ℝ) (S : Finset V) : ℝ :=
  ((G.interedges S S).card : ℝ) - d * S.card * S.card

private lemma score_union (d : ℝ) {A B : Finset V} (hd : Disjoint A B) :
    score G d (A ∪ B) = score G d A + score G d B +
      2 * ((G.interedges A B).card - d * A.card * B.card) := by
  simp only [score, cross_union_left G _ hd, cross_union_right G _ hd,
    card_union_of_disjoint hd, Nat.cast_add]
  rw [cross_comm G B A]
  ring

/-- Optimal cut partition: dense cuts inside each cluster, sparse cuts between every two clusters. -/
theorem exists_cutPartition [Fintype V] (d : ℝ) : ∃ P : Finset (Finset V),
    (∀ S ∈ P, S.Nonempty) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = univ ∧
    (∀ S ∈ P, ∀ A B : Finset V, Disjoint A B → A ∪ B = S →
      d * A.card * B.card ≤ ((G.interedges A B).card : ℝ)) ∧
    (∀ S ∈ P, ∀ T ∈ P, S ≠ T → ((G.interedges S T).card : ℝ) ≤ d * S.card * T.card) := by
  classical
  let Ω : Finset (Finset (Finset V)) := univ.filter (Valid univ)
  have hΩ' (P : Finset (Finset V)) : P ∈ Ω ↔ Valid univ P := by simp [Ω]
  have hΩ : Ω.Nonempty := by
    let Q : Finpartition (univ : Finset V) := ⊥
    exact ⟨Q.parts, (hΩ' Q.parts).2 ⟨fun _ hs => Q.nonempty_of_mem_parts hs, Q.disjoint,
      Q.biUnion_parts⟩⟩
  obtain ⟨P, hp, hmax⟩ := Ω.exists_max_image (fun Q => ∑ S ∈ Q, score G d S) hΩ
  have hP := (hΩ' P).1 hp
  refine ⟨P, hP.1, hP.2.1, hP.2.2, ?_, ?_⟩
  · intro U hU A B hd hAB
    subst U
    by_cases ha : A.Nonempty
    · by_cases hb : B.Nonempty
      · have hN : A ≠ B := different ha hd
        have herr (C : Finset V) (hC : C.Nonempty) (hc : C ⊆ A ∪ B) : C ∉ P.erase (A ∪ B) := by
          intro hmem
          rcases mem_erase.1 hmem with ⟨hc',hc''⟩
          obtain ⟨x,hx⟩ := hC
          exact Finset.disjoint_left.1 (hP.2.1 hc'' hU hc') hx (hc hx)
        have hnotA := herr A ha (subset_union_left : A ⊆ A ∪ B)
        have hnotB := herr B hb (subset_union_right : B ⊆ A ∪ B)
        have hM := hmax _ ((hΩ' _).2 (splitValid hP ha hb hd hU))
        have hnotA' : A ∉ insert B (P.erase (A ∪ B)) := by simpa only [Finset.mem_insert, not_or] using And.intro hN hnotA
        rw [sum_insert hnotA',sum_insert hnotB] at hM
        have hE := sum_erase_add P (score G d) hU
        linarith only [score_union G d hd, hM, hE]
      · rw [Finset.not_nonempty_iff_eq_empty.1 hb]
        simp
    · rw [Finset.not_nonempty_iff_eq_empty.1 ha]
      simp
  · intro A hA B hB hd
    have hne : Disjoint A B := hP.2.1 hA hB hd
    have hnot : A ∪ B ∉ (P.erase A).erase B := by
      intro hm
      have e := mem_erase.1 ((mem_erase.1 hm).2)
      obtain ⟨x,hx⟩ := hP.1 _ hA
      exact Finset.disjoint_left.1 (hP.2.1 e.2 hA e.1) (mem_union_left _ hx) hx
    have hM := hmax _ ((hΩ' _).2 (mergeValid hP hA hB hd))
    rw [sum_insert hnot] at hM
    have eA := sum_erase_add P (score G d) hA
    have eB := sum_erase_add (P.erase A) (score G d) (mem_erase.2 ⟨hd.symm,hB⟩)
    linarith only [score_union G d hne, hM, eA, eB]

/-- The ordered adjacency count against the full set is the sum of the global degrees. -/
lemma card_interedges_univ [Fintype V] (S : Finset V) :
    (G.interedges S univ).card = ∑ x ∈ S, G.degree x := by
  classical
  change (Rel.interedges G.Adj S univ).card = _
  rw [Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · simp_rw [Finset.card_map, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    rintro z hz hz'
    rcases Finset.mem_map.1 hz with ⟨v, _, rfl⟩
    rcases Finset.mem_map.1 hz' with ⟨u, _, he⟩
    exact hab (congr_arg Prod.fst he).symm

/-- If external cuts are sparse then each part contains at least `δ - d*n` vertices. -/
theorem part_large_of_mindeg [Fintype V] {d δ : ℝ} (hd : 0 ≤ d)
    (hδ : ∀ x : V, δ ≤ (G.degree x : ℝ))
    {P : Finset (Finset V)} (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hcov : P.biUnion id = univ)
    (hsparse : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → ((G.interedges S T).card : ℝ) ≤ d * S.card * T.card)
    {S : Finset V} (hS : S ∈ P) (hne : S.Nonempty) :
    δ - d * (Fintype.card V : ℝ) ≤ S.card := by
  classical
  have h1 : (G.interedges S univ).card = ∑ T ∈ P, (G.interedges S T).card := by
    rw [← hcov, G.interedges_biUnion_right, Finset.card_biUnion]
    · rfl
    · intro a ha b hb hab
      exact G.interedges_disjoint_right _ (hdis ha hb hab)
  have h2 : (∑ T ∈ P, T.card) = Fintype.card V := by
    rw [← Finset.card_univ, ← hcov, Finset.card_biUnion hdis]
    rfl
  have h3 : (∑ T ∈ P.erase S, T.card) ≤ Fintype.card V := by
    rw [← h2]; exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have h4 : (∑ T ∈ P.erase S, ((G.interedges S T).card : ℝ)) ≤
      d * S.card * (Fintype.card V : ℝ) := calc
    _ ≤ ∑ T ∈ P.erase S, d * S.card * T.card := Finset.sum_le_sum <| fun T hT =>
      hsparse _ hS _ (Finset.mem_erase.1 hT).2 (Finset.mem_erase.1 hT).1.symm
    _ = d * S.card * ((∑ T ∈ P.erase S, T.card : ℕ) : ℝ) := by simp [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast h3) (by positivity)
  have h5 : (S.card : ℝ) * δ ≤ ((G.interedges S univ).card : ℝ) := by
    rw [card_interedges_univ, Nat.cast_sum]
    simpa using Finset.sum_le_sum (s := S) (f := fun _ => δ) (g := fun x => (G.degree x : ℝ)) (fun i _ => hδ i)
  have h6 : ((G.interedges S S).card : ℝ) ≤ (S.card : ℝ) * S.card := by
    exact_mod_cast G.card_interedges_le_mul S S
  have hc : ((G.interedges S univ).card : ℝ) = ∑ T ∈ P, ((G.interedges S T).card : ℝ) := by
    exact_mod_cast h1
  have hc' := Finset.sum_erase_add P (fun T => ((G.interedges S T).card : ℝ)) hS
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast hne.card_pos
  apply le_of_mul_le_mul_left (a := (S.card : ℝ)) _ hp
  nlinarith only [h5, h6, hc, hc', h4]

/-- The total ordered crossing edge count of a cut partition is at most `d*n^2`. -/
theorem total_cross_le [Fintype V] {d : ℝ} (hd : 0 ≤ d) {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hcov : P.biUnion id = univ)
    (hext : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → ((G.interedges S T).card : ℝ) ≤ d * S.card * T.card) :
    (∑ S ∈ P, ∑ T ∈ P.erase S, ((G.interedges S T).card : ℝ)) ≤ d * (Fintype.card V : ℝ)^2 := by
  classical
  have h : (∑ T ∈ P, (T.card : ℝ)) = Fintype.card V := by
    norm_cast
    rw [← Finset.card_univ, ← hcov, Finset.card_biUnion hdis]; rfl
  calc
    _ ≤ ∑ S ∈ P, ∑ T ∈ P.erase S, d * S.card * T.card := by
      exact Finset.sum_le_sum fun S hs => Finset.sum_le_sum fun T ht =>
        hext _ hs _ (Finset.mem_erase.1 ht).2 (Finset.mem_erase.1 ht).1.symm
    _ ≤ ∑ S ∈ P, ∑ T ∈ P, d * S.card * T.card := by
      exact Finset.sum_le_sum fun S _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity)
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, h, pow_two, mul_assoc]

end Erdos184.CFS
