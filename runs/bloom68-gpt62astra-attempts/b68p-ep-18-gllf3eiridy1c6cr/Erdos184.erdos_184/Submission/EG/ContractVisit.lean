import Submission.EG.ContractCycle
import Submission.EG.ContractGraph

/-! The demand at one visited proxy. The index is the edge set of the piece
in the supplied partition, not a pair of pin labels. Thus coincident pin
labels never cause an undercount of endpoint occurrences. -/

namespace EG.Contract
open Finset

/-- Singletons do not require a route, even if they use a spoke. -/
def Visits (p : ℕ) (Y : Vs) (c : Ed) := c.card ≠ 1 ∧ ∃ y ∈ Y, s(p,y) ∈ c

structure Cut (c : Ed) (S Y : Vs) (B : Ed) (p u v : ℕ) (t : List ℕ) : Prop where
  left : u ∈ Y
  right : v ∈ Y
  distinct : u ≠ v
  path : IsPath S B u v t
  eq_edges : c = pedges t ∪ {s(p,u),s(p,v)}

theorem cut_visit {S Y : Vs} {B c : Ed} {p : ℕ}
    (hn : p ∉ S) (hB : On S B) (hY : Y ⊆ S) (hp : Piece c)
    (hs : c ⊆ B ∪ star Y (fun _ => p)) (hv : Visits p Y c) :
    ∃ (u v : ℕ) (t : List ℕ), Cut c S Y B p u v t := by
  obtain ⟨hcard,z,-,hz⟩ := hv
  obtain h | ⟨x,l,hnd,hlen,he⟩ := hp
  · exact (hcard h).elim
  obtain ⟨u,v,t,hh,hl,ht,hnt,huv,heq⟩ := cut_cycle hnd hlen he hz
  have tip {y} (he : s(p,y) ∈ c) : y ∈ Y := by
    rcases mem_union.mp (hs he) with h | h
    · exact (hn (hB _ _ h).1).elim
    · exact mem_proxy_star.mp h
  have hu : u ∈ Y := tip (by rw [heq]; simp)
  have hv : v ∈ Y := tip (by rw [heq]; simp)
  have hpath : pedges t ⊆ B := by
    intro e het
    rcases mem_union.mp (hs (heq ▸ mem_union_left _ het)) with hb | hstar
    · exact hb
    · obtain ⟨y,-,rfl⟩ := mem_image.mp hstar
      exact (hnt (pedges_ends t het).1).elim
  refine ⟨u,v,t,hu,hv,huv,⟨hh,hl,ht,?_,hpath⟩,heq⟩
  obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp hh
  exact support_of_pedges hB (hY hu) hpath

theorem Cut.left_spoke {c S Y B p u v t} (h : Cut c S Y B p u v t) : s(p,u) ∈ c := by
  rw [h.eq_edges]; simp

theorem Cut.right_spoke {c S Y B p u v t} (h : Cut c S Y B p u v t) : s(p,v) ∈ c := by
  rw [h.eq_edges]; simp

/-- Reinsert a simple route in place of the removed proxy. Its path vertices
live in a disjoint set; its list may have just one vertex (two equal pins). -/
theorem Cut.splice {c S Y B p u v t} (h : Cut c S Y B p u v t) {g : Vs} {K : Ed}
    (a : ℕ → ℕ) (hd : Disjoint S g) (hn : p ∉ S) (hB : On S B) {q : List ℕ}
    (hq : IsPath g K (a v) (a u) q) : Piece (c.image (pull p a) ∪ pedges q) := by
  have himg : (pedges t).image (pull p a) = pedges t :=
    image_pull_base a hn (hB.mono Subset.rfl h.path.2.2.2.2)
  rw [h.eq_edges,image_union,himg,image_insert,image_singleton,pull_spoke,pull_spoke,
    Sym2.eq_swap (a := a u) (b := u),Sym2.eq_swap (a := a v) (b := v)]
  exact Peeling.closed_piece hd h.path h.distinct hq

theorem no_visit_piece {c B : Ed} {S Y : Vs} {p : ℕ} (a : ℕ → ℕ)
    (hn : p ∉ S) (hB : On S B) (hp : Piece c) (hs : c ⊆ B ∪ star Y (fun _ => p))
    (h : ¬Visits p Y c) : Piece (c.image (pull p a)) := by
  by_cases hcard : c.card = 1
  · obtain ⟨e,rfl⟩ := card_eq_one.mp hcard
    exact Or.inl (by simp)
  · have hb : c ⊆ B := by
      intro e he
      rcases mem_union.mp (hs he) with hb | ht
      · exact hb
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
        exact (h ⟨hcard,y,hy,he⟩).elim
    rwa [image_pull_base a hn (hB.mono Subset.rfl hb)]

/-- The two tagged ends inject into distinct exterior tips: different pieces
are edge-disjoint, and the two spokes of one cut have different tips. -/
theorem visit_load {I : Finset Ed} {S Y : Vs} {B : Ed} {p : ℕ} {u v : Ed → ℕ}
    {t : Ed → List ℕ} (hc : ∀ c ∈ I, Cut c S Y B p (u c) (v c) (t c))
    (hd : (I : Set Ed).PairwiseDisjoint id) (a : ℕ → ℕ) (x : ℕ) :
    Load I (fun c => a (v c)) (fun c => a (u c)) x ≤ (Y.filter fun y => a y = x).card := by
  classical
  have owner {c d : Ed} (h : c ∈ I) (h' : d ∈ I) {e} (he : e ∈ c) (he' : e ∈ d) : c = d := by
    by_contra hn; exact disjoint_left.mp (hd h h' hn) he he'
  let indices (f : Ed → ℕ) := I.filter fun c => a (f c) = x
  have inj (f : Ed → ℕ) (hf : ∀ c ∈ I, s(p,f c) ∈ c) :
      ((indices f).image f).card = (indices f).card := by
    apply card_image_of_injOn
    intro c hc d hd hcd
    have h₁ := (mem_filter.mp hc).1
    have h₂ := (mem_filter.mp hd).1
    exact owner h₁ h₂ (hf c h₁) (hcd ▸ hf d h₂)
  have apart : Disjoint ((indices v).image v) ((indices u).image u) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hy
    obtain ⟨d,hd',heq⟩ := mem_image.mp hz
    have h₁ := (mem_filter.mp hc').1
    have h₂ := (mem_filter.mp hd').1
    have hcd : c = d := owner h₁ h₂ (hc c h₁).right_spoke (heq ▸ (hc d h₂).left_spoke)
    subst d; exact (hc c h₁).distinct heq
  have sub (f : Ed → ℕ) (hf : ∀ c ∈ I, f c ∈ Y) :
      (indices f).image f ⊆ Y.filter fun y => a y = x := by
    intro y hy
    obtain ⟨c,hh,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨hf c (mem_filter.mp hh).1,(mem_filter.mp hh).2⟩
  change (indices v).card + (indices u).card ≤ _
  rw [← inj v (fun c h => (hc c h).right_spoke),← inj u (fun c h => (hc c h).left_spoke),
    ← card_union_of_disjoint apart]
  exact card_le_card (union_subset (sub v fun c h => (hc c h).right) (sub u fun c h => (hc c h).left))

end EG.Contract
