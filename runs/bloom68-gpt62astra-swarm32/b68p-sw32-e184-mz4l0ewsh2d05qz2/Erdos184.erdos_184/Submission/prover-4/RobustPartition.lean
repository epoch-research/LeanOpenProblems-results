import FormalConjecturesUtil

/-! Splitting a graph along cheap cuts with both vertex classes large. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos184Prep

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The directed incidences with their endpoints in different parts. -/
def externalArcs {s : Finset V} (P : Finpartition s) : Finset (V × V) :=
  (G.interedges s s).filter (fun e ↦ P.part e.1 ≠ P.part e.2)

@[simp] theorem mem_externalArcs {s : Finset V} {P : Finpartition s} {x y : V} :
    (x,y) ∈ externalArcs G P ↔ x ∈ s ∧ y ∈ s ∧ G.Adj x y ∧ P.part x ≠ P.part y := by
  simp only [externalArcs, mem_filter, SimpleGraph.mk_mem_interedges_iff]
  tauto

/-- A lower bound on the number of cross edges in every cut of a block
whose two sides each have size at least `a`. -/
def RobustBlock (a b : ℕ) (B : Finset V) : Prop :=
  ∀ U ⊆ B, a ≤ U.card → a ≤ (B \ U).card → b ≤ (G.interedges U (B \ U)).card

private noncomputable def glueParts {s t A : Finset V} (P : Finpartition s) (Q : Finpartition t)
    (hdis : Disjoint s t) (hcov : s ∪ t = A) : Finpartition A := by
  classical
  refine Finpartition.ofExistsUnique (P.parts ∪ Q.parts) ?_ ?_ ?_
  · intro p hp x hx
    rw [← hcov, mem_union]
    exact (mem_union.mp hp).elim (fun h ↦ Or.inl (P.le h hx)) (fun h ↦ Or.inr (Q.le h hx))
  · intro x hx
    rw [← hcov, mem_union] at hx
    rcases hx with hs | ht
    · obtain ⟨p, hp, hxp⟩ := P.exists_mem hs
      refine ⟨p, ⟨mem_union_left _ hp,hxp⟩, ?_⟩
      rintro q ⟨hq,hxq⟩
      rcases mem_union.mp hq with hq | hq
      · exact P.eq_of_mem_parts hq hp hxq hxp
      · exact (disjoint_left.mp hdis hs (Q.le hq hxq)).elim
    · obtain ⟨p, hp, hxp⟩ := Q.exists_mem ht
      refine ⟨p, ⟨mem_union_right _ hp,hxp⟩, ?_⟩
      rintro q ⟨hq,hxq⟩
      rcases mem_union.mp hq with hq | hq
      · exact (disjoint_left.mp hdis (P.le hq hxq) ht).elim
      · exact Q.eq_of_mem_parts hq hp hxq hxp
  · simp

private lemma parts_glueParts {s t A : Finset V} (P : Finpartition s) (Q : Finpartition t)
    (hdis : Disjoint s t) (hcov : s ∪ t = A) :
    (glueParts P Q hdis hcov).parts = P.parts ∪ Q.parts := rfl

private lemma card_glueParts {s t A : Finset V} (P : Finpartition s) (Q : Finpartition t)
    (hdis : Disjoint s t) (hcov : s ∪ t = A) :
    (glueParts P Q hdis hcov).parts.card = P.parts.card + Q.parts.card := by
  classical
  rw [parts_glueParts, card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨x,hx⟩ := P.nonempty_of_mem_parts hp
  exact disjoint_left.mp hdis (P.le hp hx) (Q.le hq hx)

private lemma externalArcs_glueParts {s t A : Finset V} (P : Finpartition s) (Q : Finpartition t)
    (hdis : Disjoint s t) (hcov : s ∪ t = A) :
    (externalArcs G (glueParts P Q hdis hcov)).card ≤
      (externalArcs G P).card + (externalArcs G Q).card + 2*(G.interedges s t).card := by
  classical
  let R := glueParts P Q hdis hcov
  have hP {x : V} (h : x ∈ s) : R.part x = P.part x := by
    apply R.part_eq_of_mem _ (P.mem_part h)
    exact mem_union_left _ (P.part_mem.mpr h)
  have hQ {x : V} (h : x ∈ t) : R.part x = Q.part x := by
    apply R.part_eq_of_mem _ (Q.mem_part h)
    exact mem_union_right _ (Q.part_mem.mpr h)
  have hh : externalArcs G R ⊆ (externalArcs G P ∪ externalArcs G Q) ∪
      (G.interedges s t ∪ G.interedges t s) := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,hxy,hne⟩ := (mem_externalArcs G).mp he
    rw [← hcov, mem_union] at hx hy
    simp only [mem_union, mem_externalArcs, SimpleGraph.mk_mem_interedges_iff]
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Or.inl <| Or.inl ⟨hx,hy,hxy,by simpa only [hP hx,hP hy] using hne⟩
    · exact Or.inr <| Or.inl ⟨hx,hy,hxy⟩
    · exact Or.inr <| Or.inr ⟨hx,hy,hxy⟩
    · exact Or.inl <| Or.inr ⟨hx,hy,hxy,by simpa only [hQ hx,hQ hy] using hne⟩
  haveI : Std.Symm G.Adj := G.symm
  have hst : (G.interedges t s).card = (G.interedges s t).card :=
    Rel.card_interedges_comm (r := G.Adj) t s
  exact (card_le_card hh).trans <| (card_union_le _ _).trans <|
    (add_le_add (card_union_le _ _) (card_union_le _ _)).trans <| by rw [hst, two_mul]

/-- Split a vertex set along cheap large cuts until all pieces are robust. The total
number of directed edges crossing between pieces costs at most `2*b` per split. -/
theorem exists_robust_partition (A : Finset V) (a b : ℕ) (ha : 0 < a) (hA : a ≤ A.card) :
    ∃ P : Finpartition A,
      (∀ B ∈ P.parts, a ≤ B.card ∧ RobustBlock G a b B) ∧
      (externalArcs G P).card + 2*b ≤ 2*b*P.parts.card := by
  classical
  by_cases h : RobustBlock G a b A
  · have hne : A ≠ ⊥ := by change A ≠ ∅; exact card_pos.mp (by omega) |>.ne_empty
    let P : Finpartition A := Finpartition.indiscrete hne
    have parts : P.parts = {A} := rfl
    have hzero : externalArcs G P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ hmem
      rcases (mem_externalArcs G).mp hmem with ⟨hx,hy,_,hxy⟩
      have hmemA : A ∈ P.parts := by simp [parts]
      exact hxy ((P.part_eq_of_mem hmemA hx).trans (P.part_eq_of_mem hmemA hy).symm)
    refine ⟨P, ?_, by simp [parts, hzero]⟩
    simp [parts, hA, h]
  · simp only [RobustBlock, not_forall, not_le] at h
    obtain ⟨s, hs, hsa, hta, hcut⟩ := h
    let t := A \ s
    have hdis : Disjoint s t := disjoint_sdiff
    have hcov : s ∪ t = A := union_sdiff_of_subset hs
    have hhcard : s.card + t.card = A.card := by rw [← card_union_of_disjoint hdis, hcov]
    change a ≤ t.card at hta
    have h1 : s.card < A.card := by omega
    have h2 : t.card < A.card := by omega
    obtain ⟨P,hP,hPext⟩ := exists_robust_partition s a b ha hsa
    obtain ⟨Q,hQ,hQext⟩ := exists_robust_partition t a b ha hta
    let R := glueParts P Q hdis hcov
    refine ⟨R, ?_, ?_⟩
    · intro B hB
      exact (mem_union.mp hB).elim (hP B) (hQ B)
    · have hR := externalArcs_glueParts G P Q hdis hcov
      change (externalArcs G R).card ≤ _ at hR
      have hcardR : R.parts.card = P.parts.card + Q.parts.card := card_glueParts ..
      rw [hcardR,mul_add]
      change (G.interedges s t).card < b at hcut
      omega
termination_by A.card

end Erdos184Prep
