import Submission.E713.PCVBlocks

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The auxiliary, symmetric collection of candidate triples. A designated
palette is an actual pair whose *whole* common neighborhood is the triple.
These candidates need not be lines of the closed table. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PCV
variable {V : Type} [Fintype V] (G : SimpleGraph V)

structure Candidate (U : Finset V) : Prop where
  size : U.card = 3
  degrees : ∀ p ∈ U.offDiag, code G p = 3
  witness : ∃ q : V × V, q.1 ≠ q.2 ∧ hood G q = U

variable {G} {U : Finset V}
def Candidate.pal (c : Candidate G U) : V × V := c.witness.choose
lemma Candidate.pal_ne (c : Candidate G U) : c.pal.1 ≠ c.pal.2 := c.witness.choose_spec.1
lemma Candidate.pal_eq (c : Candidate G U) : hood G c.pal = U := c.witness.choose_spec.2
lemma Candidate.sees (c : Candidate G U) {v : V} (hv : v ∈ U) : G.Adj v c.pal.1 ∧ G.Adj v c.pal.2 := by
  rw [← c.pal_eq] at hv
  obtain ⟨h,k⟩ := (mem_hood G).mp hv
  exact ⟨h.symm,k.symm⟩

variable (G)
def candidatesAt (p : V × V) := univ.filter (fun U : Finset V ↦ Candidate G U ∧ p ∈ U.offDiag)

private lemma hood_eq_of_palette_eq {q r : V × V} (h : ({q.1,q.2} : Finset V) = {r.1,r.2}) :
    hood G q = hood G r := by
  ext v
  have spec (s : V × V) : v ∈ hood G s ↔ ∀ a ∈ ({s.1,s.2} : Finset V), G.Adj a v := by rw [mem_hood]; simp
  rw [spec,spec,h]

/-- The unordered designated palette lies among the three two-subsets of
`N(p)`. It determines its entire triple, so this bound has no orientation loss. -/
lemma candidates_cap (p : V × V) : (candidatesAt G p).card ≤ 3 := by
  let T := candidatesAt G p
  by_cases hT : T.Nonempty
  · have c (i : ↥T) : Candidate G i.val := (mem_filter.mp i.property).2.1
    have foot (i : ↥T) : p ∈ i.val.offDiag := (mem_filter.mp i.property).2.2
    let W (i : ↥T) : Finset V := {(c i).pal.1,(c i).pal.2}
    have key (i : ↥T) : W i ∈ (hood G p).powersetCard 2 := by
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (foot i)
      have a := (c i).sees hx; have b := (c i).sees hy
      exact mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨(mem_hood G).mpr ⟨a.1,b.1⟩,
        singleton_subset_iff.mpr ((mem_hood G).mpr ⟨a.2,b.2⟩)⟩,card_pair_eq_two_iff.mpr (c i).pal_ne⟩
    let tag (i : ↥T) : ↥((hood G p).powersetCard 2) := ⟨W i,key i⟩
    have inj : Function.Injective tag := by
      intro i j he
      exact Subtype.ext ((c i).pal_eq.symm.trans ((hood_eq_of_palette_eq G (congrArg Subtype.val he)).trans (c j).pal_eq))
    obtain ⟨U,hU⟩ := hT
    let i : ↥T := ⟨U,hU⟩
    have h3 := (hood_card G p).trans ((c i).degrees p (foot i))
    have cnt := Nat.card_le_card_of_injective tag inj
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,h3,show Nat.choose 3 2 = 3 by decide] using cnt
  · change T.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hT]

lemma completion_cap (x y : V) : num (fun z ↦ Candidate G {x,y,z}) ≤ 3 := by
  let I := {z : V // Candidate G {x,y,z}}
  let tag (i : I) : ↥(candidatesAt G (x,y)) := ⟨{x,y,i.val},mem_filter.mpr ⟨mem_univ _,i.property,
    mem_offDiag.mpr ⟨by simp,by simp,(card_triple_eq_three_iff.mp i.property.size).1⟩⟩⟩
  have inj : Function.Injective tag := fun i _ h ↦ Subtype.ext
    (third_unique (card_triple_eq_three_iff.mp i.property.size).2 (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective tag inj).trans (by simpa [Nat.card_eq_fintype_card] using candidates_cap G (x,y))

def Independent (U : Finset V) := ∀ p ∈ U.offDiag, ¬G.Adj p.1 p.2
abbrev GoodTriple (U : Finset V) := Candidate G U ∧ Independent G U

def Double (F : Finset V → Prop) (p : V × V) :=
  ∃ z w, z ≠ w ∧ F {p.1,p.2,z} ∧ F {p.1,p.2,w}
abbrev Amb := Double (Candidate G)
abbrev Usable := Double (GoodTriple G)

/-- Remove triples spoiled by an adjacency. Each ordered edge spoils at
most three candidate triples, each containing six ordered operand pairs. -/
lemma ambiguous_count : num (Amb G) ≤ num (Usable G) + 18*num (fun p : V × V ↦ G.Adj p.1 p.2) := by
  let E := univ.filter fun q : V × V ↦ G.Adj q.1 q.2
  let spoil (q p : V × V) := ∃ U ∈ candidatesAt G q, p ∈ U.offDiag
  have per (q : V × V) : num (spoil q) ≤ 18 := calc
    _ ≤ ∑ U ∈ candidatesAt G q, num (fun p ↦ p ∈ U.offDiag) := num_exists_mem_le _ _
    _ ≤ ∑ _ ∈ candidatesAt G q, 6 := by
      apply sum_le_sum; intro U hU
      have c : Candidate G U := (mem_filter.mp hU).2.1
      simp only [num,Nat.card_eq_fintype_card,Fintype.card_coe,offDiag_card,c.size]; decide
    _ ≤ 18 := by simp; have h := candidates_cap G q; omega
  have lost : num (fun p ↦ ∃ q ∈ E, spoil q p) ≤ 18*E.card := calc
    _ ≤ ∑ q ∈ E, num (spoil q) := num_exists_mem_le _ _
    _ ≤ ∑ _ ∈ E, 18 := sum_le_sum (fun q _ ↦ per q)
    _ = _ := by simp [Nat.mul_comm]
  have mark {p : V × V} {z : V} (c : Candidate G {p.1,p.2,z}) (bad : ¬Independent G {p.1,p.2,z}) :
      ∃ q ∈ E, spoil q p := by
    obtain ⟨q,hq⟩ := Classical.not_forall.mp bad
    obtain ⟨hq,a⟩ := Classical.not_imp.mp hq
    refine ⟨q,mem_filter.mpr ⟨mem_univ _,Classical.not_not.mp a⟩,{p.1,p.2,z},
      mem_filter.mpr ⟨mem_univ _,c,hq⟩,mem_offDiag.mpr ⟨by simp,by simp,(card_triple_eq_three_iff.mp c.size).1⟩⟩
  rw [num_eq_card_filter (fun p : V × V ↦ G.Adj p.1 p.2)]
  apply (num_mono (q := fun p ↦ Usable G p ∨ ∃ q ∈ E, spoil q p) ?_).trans
    ((num_or_le ..).trans (Nat.add_le_add_left lost _))
  rintro p ⟨z,w,hne,hz,hw⟩
  by_cases az : Independent G {p.1,p.2,z}
  · by_cases aw : Independent G {p.1,p.2,w}
    · exact Or.inl ⟨z,w,hne,⟨hz,az⟩,hw,aw⟩
    · exact Or.inr (mark hw aw)
  · exact Or.inr (mark hz az)

end Erdos713Partial.Prism.PCV
