import Submission.Ribbon184
import Submission.Paths184

/-! Accounting for partial rough decompositions. The singles of a partial
cover are always its *actual complement*, not a multiset of trimming errors. -/
namespace EG184.RoughBuild
set_option linter.style.openClassical false
open scoped Classical
universe u v
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}
variable {F : Fans J B P}

noncomputable def ink (ps : List (Ribbon V)) := used (ps.map Ribbon.edges)

def Covered (F : Fans J B P) (E : Finset (Sym2 V)) (n : ℕ) : Prop :=
  ∃ ps : List (Ribbon V), (∀ p ∈ ps, RibbonOK F p) ∧
    (ps.map Ribbon.edges).Pairwise Disjoint ∧ ink ps ⊆ E ∧
    ps.length ≤ n ∧ (E \ ink ps).card ≤ 2*n

@[simp] theorem ink_nil : ink ([] : List (Ribbon V)) = ∅ := by simp [ink, used]
@[simp] theorem ink_one (p : Ribbon V) : ink [p] = p.edges := by simp [ink, used]

theorem covered_empty : Covered F ∅ 0 := by
  refine ⟨[], ?_⟩; simp

theorem Covered.weaken {E : Finset (Sym2 V)} {n m : ℕ} (h : Covered F E n)
    (hn : n ≤ m) : Covered F E m := by
  obtain ⟨ps,hg,hd,hs,hl,hc⟩ := h
  exact ⟨ps,hg,hd,hs,hl.trans hn,hc.trans (Nat.mul_le_mul_left _ hn)⟩

/-- Each simple path contributes at most one ribbon; a run of length zero
is discarded, so it can never contribute a spurious path to the cover. -/
theorem covered_one (p : Ribbon V) (E D : Finset (Sym2 V))
    (hgood : p.run ≠ [] → RibbonOK F p) (hE : E = p.edges ∪ D)
    (hD : D.card ≤ 2) : Covered F E 1 := by
  classical
  by_cases hr : p.run = []
  · have hp : p.edges = ∅ := by simp [Ribbon.edges, Ribbon.word, hr, edgeListSet, lineEdges]
    rw [hp, Finset.empty_union] at hE
    subst E
    refine ⟨[], ?_⟩; simp [hD]
  · refine ⟨[p], by simpa using hgood hr, by simp, ?_, by simp, ?_⟩
    · rw [ink_one, hE]; exact Finset.subset_union_left
    · rw [ink_one, hE]
      apply (Finset.card_le_card ?_).trans hD
      intro e he
      exact (Finset.mem_union.mp (Finset.mem_sdiff.mp he).1).resolve_left (Finset.mem_sdiff.mp he).2

theorem Covered.union {E D : Finset (Sym2 V)} {n m : ℕ} (h : Covered F E n)
    (k : Covered F D m) (hED : Disjoint E D) : Covered F (E ∪ D) (n+m) := by
  classical
  obtain ⟨xs,xg,xd,xsE,xl,xc⟩ := h
  obtain ⟨ys,yg,yd,ysD,yl,yc⟩ := k
  have ink_add : ink (xs ++ ys) = ink xs ∪ ink ys := by simp [ink, used, Finset.union_biUnion]
  refine ⟨xs ++ ys, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact (List.mem_append.mp hp).elim (xg p) (yg p)
  · rw [List.map_append, List.pairwise_append]
    refine ⟨xd,yd,?_⟩
    intro a ha b hb
    apply hED.mono _ _
    · apply Finset.Subset.trans _ xsE
      intro e he; exact Finset.mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,he⟩
    · apply Finset.Subset.trans _ ysD
      intro e he; exact Finset.mem_biUnion.mpr ⟨b,List.mem_toFinset.mpr hb,he⟩
  · rw [ink_add]; exact Finset.union_subset_union xsE ysD
  · simpa using Nat.add_le_add xl yl
  · rw [ink_add]
    have hh : (E ∪ D) \ (ink xs ∪ ink ys) ⊆ (E \ ink xs) ∪ (D \ ink ys) := by
      intro e he
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he ⊢
      tauto
    have := (Finset.card_le_card hh).trans (Finset.card_union_le ..)
    omega

/-- Sum the budgets of an edge-disjoint list, with one unit per input path. -/
theorem covered_list (ps : List (List V))
    (hd : (ps.map edgeListSet).Pairwise Disjoint)
    (h : ∀ p ∈ ps, Covered F (edgeListSet p) 1) :
    Covered F (used (ps.map edgeListSet)) ps.length := by
  classical
  induction ps with
  | nil => simpa [used] using (covered_empty (F := F))
  | cons p ps ih =>
    rw [List.map_cons, List.pairwise_cons] at hd
    have hc := ih hd.2 fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    have hdis : Disjoint (edgeListSet p) (used (ps.map edgeListSet)) := by
      apply Finset.disjoint_left.mpr
      intro e he hu
      obtain ⟨s,hs,hes⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (hd.1 s (List.mem_toFinset.mp hs)) he hes
    simpa [used, Nat.add_comm] using hp.union hc hdis

/-- Sum over a finite family (in particular the exceptional cluster classes). -/
theorem covered_biUnion {ι : Type v} (I : Finset ι) (edges : ι → Finset (Sym2 V)) (cost : ι → ℕ)
    (hd : (I : Set ι).PairwiseDisjoint edges) (h : ∀ i ∈ I, Covered F (edges i) (cost i)) :
    Covered F (I.biUnion edges) (∑ i ∈ I, cost i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (covered_empty (F := F))
  | @insert i I hi ih =>
    have hc := ih (hd.subset (by simp)) fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hp := h i (Finset.mem_insert_self i I)
    have hdis : Disjoint (edges i) (I.biUnion edges) := by
      apply Finset.disjoint_left.mpr
      intro e he hu
      obtain ⟨j,hj,hej⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
        (fun hij => hi (hij ▸ hj))) he hej
    simpa [Finset.sum_insert hi] using hp.union hc hdis

end EG184.RoughBuild
