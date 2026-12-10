import Submission.E713.PrismCutDefs
import Submission.E713.UAvg

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Actual two-sided closed blocks. A line is not a chosen completion of a
codegree-three pair: every pair on *either* side must see the entire other side. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PCV
variable {V : Type} [Fintype V] (G : SimpleGraph V)

abbrev hood (p : V × V) := (G.commonNeighbors p.1 p.2).toFinset
lemma hood_card (p : V × V) : (hood G p).card = code G p := by
  simp only [hood, code, Set.toFinset_card, Nat.card_eq_fintype_card]
lemma mem_hood {p : V × V} {v : V} : v ∈ hood G p ↔ G.Adj p.1 v ∧ G.Adj p.2 v :=
  Set.mem_toFinset.trans G.mem_commonNeighbors

omit [Fintype V] in
lemma third_exists {U : Finset V} (hc : U.card = 3) {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (hn : x ≠ y) : ∃ z, U = {x,y,z} := by
  have h2 : ({x,y} : Finset V).card = 2 := card_pair_eq_two_iff.mpr hn
  obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card (h2.trans_lt (by omega : 2 < U.card))
  have hne : z ≠ x ∧ z ≠ y := by simpa [not_or] using hout
  have h3 := card_triple_eq_three_iff.mpr ⟨hn,hne.1.symm,hne.2.symm⟩
  exact ⟨z,(eq_of_subset_of_card_le (by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hx (And.intro hy hz) : ({x,y,z} : Finset V) ⊆ U)
    (h3 ▸ hc.le)).symm⟩

omit [Fintype V] in
lemma third_unique {x y z w : V} (hn : x ≠ z ∧ y ≠ z) (he : ({x,y,z} : Finset V) = {x,y,w}) : z = w := by
  have h : z ∈ ({x,y,w} : Finset V) := he ▸ (by simp : z ∈ ({x,y,z} : Finset V))
  simpa [hn.1.symm, hn.2.symm] using h

structure Block (U S : Finset V) : Prop where
  left_size : U.card = 3
  right_size : S.card = 3
  forward : ∀ p ∈ U.offDiag, hood G p = S
  reverse : ∀ q ∈ S.offDiag, hood G q = U

variable {G}
lemma Block.swap {U S : Finset V} (b : Block G U S) : Block G S U :=
  ⟨b.right_size,b.left_size,b.reverse,b.forward⟩

lemma Block.unique {U S U' S' : Finset V} (b : Block G U S) (b' : Block G U' S')
    {p : V × V} (hp : p ∈ U.offDiag) (hp' : p ∈ U'.offDiag) : U = U' := by
  obtain rfl : S = S' := (b.forward _ hp).symm.trans (b'.forward _ hp')
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp (b.right_size ▸ (by decide : 1 < 3))
  have hq : (u,v) ∈ S.offDiag := mem_offDiag.mpr ⟨hu,hv,hn⟩
  exact (b.reverse _ hq).symm.trans (b'.reverse _ hq)

variable (G)
def Line (x y z : V) := ∃ S, Block G {x,y,z} S
variable {G} {x y z w : V}
lemma Line.dist (l : Line G x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  card_triple_eq_three_iff.mp l.choose_spec.left_size
lemma Line.comm (l : Line G x y z) : Line G y x z := by
  obtain ⟨S,b⟩ := l; exact ⟨S,by simpa only [insert_comm y x] using b⟩
lemma Line.inv (l : Line G x y z) : Line G x z y := by
  obtain ⟨S,b⟩ := l; exact ⟨S,by simpa only [Finset.pair_comm z y] using b⟩
lemma Line.unique (l : Line G x y z) (l' : Line G x y w) : z = w := by
  obtain ⟨S,b⟩ := l; obtain ⟨S',b'⟩ := l'
  obtain ⟨hn,hxz,hyz⟩ := card_triple_eq_three_iff.mp b.left_size
  apply third_unique ⟨hxz,hyz⟩
  apply b.unique b' (p := (x,y)) <;> exact mem_offDiag.mpr ⟨by simp, by simp, hn⟩

variable (G)
def Dom (x y : V) := ∃ z, Line G x y z
def turn (x y : V) := if h : Dom G x y then h.choose else y
lemma line_turn (h : Dom G x y) : Line G x y (turn G x y) := by
  rw [turn,dif_pos h]; exact h.choose_spec
lemma turn_of_line (l : Line G x y z) : turn G x y = z := (line_turn G ⟨z,l⟩).unique l
lemma turn_inv (x y : V) : turn G x (turn G x y) = y := by
  by_cases h : Dom G x y
  · exact turn_of_line G (line_turn G h).inv
  · simp only [turn,dif_neg h]

def table : Table V where
  tr x := ⟨turn G x, turn G x, turn_inv G x, turn_inv G x⟩
  inv := turn_inv G
  dom := Dom G
  commD := fun ⟨z,l⟩ ↦ ⟨z,l.comm⟩
  comm := fun h ↦ (turn_of_line G (line_turn G h).comm).symm
  invD := fun h ↦ ⟨_,(line_turn G h).inv⟩
  distinct := fun h ↦ (line_turn G h).dist

/-- Extract the opposite side from the operands themselves. -/
lemma dom_block (h : Dom G x y) : Block G {x,y,turn G x y} (hood G (x,y)) := by
  have l := line_turn G h
  obtain ⟨S,b⟩ := l
  rw [b.forward (x,y) (mem_offDiag.mpr ⟨by simp,by simp,(card_triple_eq_three_iff.mp b.left_size).1⟩)]
  exact b

end Erdos713Partial.Prism.PCV
