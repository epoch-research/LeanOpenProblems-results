import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Unique wedges and actual covered pairs use the same finite budget
Neither endpoints nor packings at different stages have to be disjoint.
Only the unique common neighbours are used for the global injection. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

/-- Spanning restriction: vertices outside `S` become isolated. -/
def keep (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem keep_le (G : SimpleGraph V) (S : Finset V) : keep G S ≤ G := fun _ _ h => h.1

variable [Fintype V]

def twice (G : SimpleGraph V) : ℝ := 2 * (G.edgeFinset.card : ℝ)
def degreeMass (G : SimpleGraph V) (S : Finset V) : ℝ := ∑ x ∈ S, (G.degree x : ℝ)
def energy (G : SimpleGraph V) (S : Finset V) : ℝ := ∑ x ∈ S, (G.degree x : ℝ)^2

theorem twice_keep (G : SimpleGraph V) (Y : Finset V) :
    twice G ≤ twice (keep G Y) + 2 * degreeMass G (univ \ Y) := by
  let X := univ \ Y
  let I := X.biUnion (fun x => G.incidenceFinset x)
  have cover : G.edgeFinset ⊆ (keep G Y).edgeFinset ∪ I := by
    rintro ⟨x,y⟩ he
    have hxy : G.Adj x y := mem_edgeFinset.mp he
    by_cases hx : x ∈ Y <;> by_cases hy : y ∈ Y
    · exact mem_union_left _ (mem_edgeFinset.mpr (show (keep G Y).Adj x y from ⟨hxy,hx,hy⟩))
    · apply mem_union_right; apply mem_biUnion.mpr; refine ⟨y,by simp [X,hy],?_⟩
      simpa [Sym2.eq_swap (a := x) (b := y)] using (G.mem_incidenceFinset y s(y,x)).mpr ((G.mem_incidenceSet y x).mpr hxy.symm)
    all_goals
      apply mem_union_right; apply mem_biUnion.mpr; exact ⟨x,by simp [X,hx],(G.mem_incidenceFinset x _).mpr ((G.mem_incidenceSet x y).mpr hxy)⟩
  have hI : I.card ≤ ∑ x ∈ X, G.degree x := by simpa only [card_incidenceFinset_eq_degree] using (card_biUnion_le (s := X) (t := fun x => G.incidenceFinset x))
  have hn := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left hI _))
  have hr : (G.edgeFinset.card : ℝ) ≤ (keep G Y).edgeFinset.card + degreeMass G X := by
    unfold degreeMass; exact_mod_cast hn
  unfold twice; dsimp only [X] at hr; linarith

/-- Ordered distinct endpoints joined through `x`. -/
def wedges (G : SimpleGraph V) (x : V) := (G.neighborFinset x).offDiag
/-- An alternative centre in the same ambient graph (not in a remainder). -/
def Alt (G : SimpleGraph V) (x : V) (p : V × V) : Prop := ∃ y ≠ x, G.Adj y p.1 ∧ G.Adj y p.2

def uniquePairs (G : SimpleGraph V) (x : V) := (wedges G x).filter fun p => ¬ Alt G x p
def repeated (G : SimpleGraph V) (x : V) := (wedges G x).filter (Alt G x)
def repeatMass (G : SimpleGraph V) (U : Finset V) : ℕ := ∑ x ∈ U, (repeated G x).card

def covered (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ ∃ y, G.Adj y p.1 ∧ G.Adj y p.2

@[simp] theorem mem_wedges {G : SimpleGraph V} {x : V} {p : V × V} :
    p ∈ wedges G x ↔ G.Adj x p.1 ∧ G.Adj x p.2 ∧ p.1 ≠ p.2 := by simp [wedges]

@[simp] theorem mem_covered {G : SimpleGraph V} {p : V × V} :
    p ∈ covered G ↔ p.1 ≠ p.2 ∧ ∃ y, G.Adj y p.1 ∧ G.Adj y p.2 := mem_filter_univ _

theorem unique_disjoint (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    Disjoint (uniquePairs G x) (uniquePairs G y) := by
  apply Finset.disjoint_left.mpr; intro p hx hy
  obtain ⟨hy1,hy2,_⟩ := mem_wedges.mp (mem_filter.mp hy).1
  exact (mem_filter.mp hx).2 ⟨y,hxy.symm,hy1,hy2⟩

theorem unique_disjoint_covered (G L : SimpleGraph V) (Y : Finset V) (hL : L ≤ keep G Y) :
    Disjoint ((univ \ Y).biUnion (uniquePairs G)) (covered L) := by
  apply Finset.disjoint_left.mpr; intro p hp hc
  obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
  obtain ⟨_,y,hy,hz⟩ := mem_covered.mp hc
  obtain ⟨hy1,hy2,_⟩ := hL hy
  exact (mem_filter.mp hp).2 ⟨y,fun h => (mem_sdiff.mp hx).2 (h ▸ hy2),hy1,(hL hz).1⟩

/-- Exact global disjoint-pair budget before restoring the diagonal terms. -/
theorem disjoint_budget (G L : SimpleGraph V) (Y : Finset V) (hL : L ≤ keep G Y) :
    (∑ x ∈ univ \ Y, (uniquePairs G x).card) + (covered L).card ≤ (univ : Finset V).offDiag.card := by
  let X := univ \ Y
  have h : (X : Set V).PairwiseDisjoint (uniquePairs G) := fun _ _ _ _ h => unique_disjoint G h
  rw [← card_biUnion h, ← card_union_of_disjoint (unique_disjoint_covered G L Y hL)]
  apply card_le_card; intro p hp; apply mem_offDiag.mpr; refine ⟨mem_univ _,mem_univ _,?_⟩
  rcases mem_union.mp hp with hu|hc
  · obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu; exact (mem_wedges.mp (mem_filter.mp hx).1).2.2
  · exact (mem_covered.mp hc).1

/-- Sum of squared ambient degrees plus actual terminal coverage, with exactly
one diagonal per neighbour restored and the repeated-wedge debit explicit. -/
theorem energy_budget (G L : SimpleGraph V) (Y : Finset V) (hL : L ≤ keep G Y) :
    energy G (univ \ Y) + (covered L).card ≤ (Fintype.card V : ℝ)^2 +
      repeatMass G (univ \ Y) + degreeMass G (univ \ Y) := by
  let X := univ \ Y
  have row (x : V) : G.degree x ^ 2 = (uniquePairs G x).card + (repeated G x).card + G.degree x := by
    have split := card_filter_add_card_filter_not (s := wedges G x) (Alt G x)
    have tot : (wedges G x).card = G.degree x * G.degree x - G.degree x := offDiag_card _
    change G.degree x ^ 2 = ((wedges G x).filter _).card + ((wedges G x).filter _).card + _
    have hd : G.degree x ≤ G.degree x * G.degree x := Nat.le_mul_self _
    rw [sq]; omega
  have total : ∑ x ∈ X, G.degree x^2 = (∑ x ∈ X, (uniquePairs G x).card) + repeatMass G X + ∑ x ∈ X, G.degree x := by
    simp only [row, sum_add_distrib, repeatMass]
  have hb := disjoint_budget G L Y hL
  rw [offDiag_card,card_univ] at hb
  have hn : (∑ x ∈ X, G.degree x^2) + (covered L).card ≤ Fintype.card V ^ 2 + repeatMass G X + ∑ x ∈ X,G.degree x := by
    change (∑ x ∈ X, (uniquePairs G x).card) + _ ≤ _ at hb
    rw [total,sq]; omega
  unfold energy degreeMass; exact_mod_cast hn

end
end Erdos713.Peel
