import Submission.E713.PCVBlocks

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Double count a covered flag through `h` together with a second vertex
on its opposite side. Each flag has two choices; each such vertex has at
most six ordered flags, without any hypothesis on the degree of `h`. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PCV
variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma flag_bound (h : V) :
    num (fun p : V × V ↦ Dom G p.1 p.2 ∧ G.Adj h p.1 ∧ G.Adj h p.2) ≤ 3*Nat.card V := by
  let F := univ.filter fun p : V × V ↦ Dom G p.1 p.2 ∧ G.Adj h p.1 ∧ G.Adj h p.2
  let R (p : V × V) (u : V) := u ≠ h ∧ u ∈ hood G p
  have spec {p : V × V} (hp : p ∈ F) : Dom G p.1 p.2 ∧ h ∈ hood G p := by
    obtain ⟨hd,hx,hy⟩ := (mem_filter.mp hp).2
    exact ⟨hd,(mem_hood G).mpr ⟨hx.symm,hy.symm⟩⟩
  have two (p) (hp : p ∈ F) : 2 ≤ (univ.bipartiteAbove R p).card := by
    have he : univ.bipartiteAbove R p = (hood G p).erase h := by ext u; simp [R]
    rw [he,card_erase_of_mem (spec hp).2,(dom_block G (spec hp).1).right_size]
  have six (u : V) (_ : u ∈ univ) : (F.bipartiteBelow R u).card ≤ 6 := by
    let B := F.bipartiteBelow R u
    by_cases hb : B.Nonempty
    · obtain ⟨p,hp⟩ := hb
      obtain ⟨hpF,nu,hu⟩ := (mem_bipartiteBelow R).mp hp
      obtain ⟨hd,hh⟩ := spec hpF
      have b := dom_block G hd
      have eq := b.reverse (h,u) (mem_offDiag.mpr ⟨hh,hu,nu.symm⟩)
      have sub : B ⊆ (hood G (h,u)).offDiag := by
        intro q hq
        obtain ⟨hqF,_,hqu⟩ := (mem_bipartiteBelow R).mp hq
        obtain ⟨d,m⟩ := spec hqF
        have hm := (mem_hood G).mp m
        have hv := (mem_hood G).mp hqu
        exact mem_offDiag.mpr ⟨(mem_hood G).mpr ⟨hm.1.symm,hv.1.symm⟩,
          (mem_hood G).mpr ⟨hm.2.symm,hv.2.symm⟩,(line_turn G d).dist.1⟩
      exact (card_le_card sub).trans_eq (by rw [offDiag_card,eq,b.left_size])
    · change B.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hb]
  have cnt := card_mul_le_card_mul R two six
  rw [card_univ,← Nat.card_eq_fintype_card] at cnt
  rw [num_eq_card_filter]; change F.card ≤ _; omega

theorem closed_table : Closed G (table G) where
  cc := fun h ↦ (hood_card G _).symm.trans (dom_block G h).right_size
  complete := by
    intro x y h d hx hy
    have b := dom_block G d
    have hyz : (y,turn G x y) ∈ ({x,y,turn G x y} : Finset V).offDiag :=
      mem_offDiag.mpr ⟨by simp,by simp,(line_turn G d).dist.2.2⟩
    have hh : h ∈ hood G (x,y) := (mem_hood G).mpr ⟨hx,hy⟩
    rw [← b.forward _ hyz] at hh; exact ((mem_hood G).mp hh).2
  back := by
    intro x y u v d hu hv hn
    have b := dom_block G d
    have he := b.reverse (u,v) (mem_offDiag.mpr ⟨Set.mem_toFinset.mpr hu,Set.mem_toFinset.mpr hv,hn⟩)
    simpa [hood,table] using congrArg (fun S : Finset V ↦ (S : Set V)) he
  flags := flag_bound G

end Erdos713Partial.Prism.PCV
