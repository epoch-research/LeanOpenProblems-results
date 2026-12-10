import Submission.E713.PPNBooks

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Large intersections cannot form a clique in the books marking one row.
For a private endpoint we may even use the same *candidate set* as its
partner: the transversal gives them different vertex names. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PPN
variable {V : Type} {G : SimpleGraph V} {s : ℕ} {B : Finset (Book V)}

private def first : Row → Branch
  | .inl b => b
  | .inr o => (false,o.getD 63)

private def second : Row → Branch
  | .inl (b,i) => (b,i-1)
  | .inr o => (true,o.getD 63)

private lemma ends_ne (r : Row) : first r ≠ second r := by
  rcases r with ⟨b,i⟩ | o
  · exact fun h ↦ (by decide : ∀ j : Ix, j ≠ j-1) i (congrArg Prod.snd h)
  · exact fun h ↦ Bool.false_ne_true (congrArg Prod.fst h)

private lemma rung_end (b : Branch) : first (p2 b) = b ∨ second (p2 b) = b := by
  rcases b with ⟨c,i⟩
  cases c
  · left; simp [first,p2]
  · right; by_cases h : i = 63 <;> simp [second,p2,h]

set_option maxRecDepth 8192 in
/-- On a common mark all 256 witnesses are distinct. Assign row names from
intersections after excluding the entire witness image; each candidate set
still has at least `card Row` elements, which implies Hall's condition. -/
theorem contained_of_clique (P : Packing G s B) {z : V} (f : Branch → Book V)
    (hf : Function.Injective f) (hm : ∀ b, f b ∈ atRow B z)
    (hc : ∀ b c, b ≠ c → 1000 ≤ ((f b).rows ∩ (f c).rows).card) : J ⊑ G := by
  have hb (b) := (mem_filter.mp (hm b)).1
  have hz (b) := (mem_filter.mp (hm b)).2
  let col (t : Branch × Bool) := if t.2 then (f t.1).right else (f t.1).left
  have side (b : Branch) (e : Bool) : (f b).left = col (b,e) ∨ (f b).right = col (b,e) := by
    cases e <;> simp [col]
  have ci : Function.Injective col := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    have hside := side a i; rw [he] at hside
    have hab := hf (P.owner (hb a) (hb b) (hz a) (hz b) hside (side b j))
    subst b
    cases i <;> cases j <;> try rfl
    · exact ((P.valid _ (hb a)).ne he).elim
    · exact ((P.valid _ (hb a)).ne he.symm).elim
  let C := univ.image col
  let both (r : Row) := (f (first r)).rows ∩ (f (second r)).rows
  let pool (r : Row) := both r \ C
  have hC : C.card ≤ 256 := card_image_le.trans_eq (by simp [Branch,Ix,Fintype.card_prod])
  have enough (r : Row) : Fintype.card Row ≤ (pool r).card := by
    have h₁ : 1000 ≤ (both r).card := hc _ _ (ends_ne r)
    have h₂ := le_card_sdiff C (both r)
    have h₃ : Fintype.card Row = 193 := by simp [Row,Branch,Ix,Fintype.card_prod]
    dsimp only [pool]; omega
  obtain ⟨row,ri,hr⟩ := (all_card_le_biUnion_card_iff_exists_injective pool).mp (by
    intro t
    rcases t.eq_empty_or_nonempty with rfl | ⟨r,hr⟩
    · simp
    · exact t.card_le_univ.trans ((enough r).trans (card_le_card (subset_biUnion_of_mem pool hr))))
  have hr' (r) := mem_inter.mp (mem_sdiff.mp (hr r)).1
  have adj (r : Row) (b : Branch) (e : Bool) (h : first r = b ∨ second r = b) :
      G.Adj (row r) (col (b,e)) := by
    have hu : row r ∈ (f b).rows := by rcases h with rfl|rfl; exacts [(hr' r).1,(hr' r).2]
    have hp := (P.valid _ (hb b)).adj _ hu
    cases e; exacts [hp.1,hp.2]
  have separate (r : Row) (t : Branch × Bool) : row r ≠ col t := by
    intro he
    have no : row r ∉ C := (mem_sdiff.mp (hr r)).2
    exact no (mem_image.mpr ⟨t,mem_univ t,he.symm⟩)
  let p : Placement G := {
    row := ⟨row,ri⟩
    col := ⟨col,ci⟩
    ne_rc := separate
    on0 := fun b e ↦ adj _ b e (Or.inl rfl)
    on1 := fun b e ↦ adj _ b e (Or.inr (by simp [p1,second]))
    on2 := fun b e ↦ adj _ b e (rung_end b) }
  exact p.contained

/-- Intersection graph on a specified collection of books. -/
def overlap (S : Finset (Book V)) : SimpleGraph S where
  Adj a b := a ≠ b ∧ 1000 ≤ (a.val.rows ∩ b.val.rows).card
  symm := ⟨fun a b h ↦ ⟨h.1.symm,by simpa only [inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem overlap_free (P : Packing G s B) (free : J.Free G) {z : V} {S : Finset (Book V)}
    (sub : S ⊆ atRow B z) : (overlap S).CliqueFree (127+1) := by
  have hc : Fintype.card Branch = 127+1 := by simp [Branch,Ix,Fintype.card_prod]
  rw [← hc,cliqueFree_iff_top_free]
  rintro ⟨g⟩
  exact free (contained_of_clique P (fun b ↦ (g b).val) (Subtype.val_injective.comp g.injective)
    (fun b ↦ sub (g b).property) (fun b c h ↦ (g.toHom.map_rel' (show (⊤ : SimpleGraph Branch).Adj b c from h)).2))

end Erdos713Partial.Prism.PPN
