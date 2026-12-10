import Submission.EG.Interface

/-! The simple quotient and its physical edges. Vertices in a nonempty group
are represented by its minimum; a column of retained edges has size at most
one in that group, so an exterior tip determines the physical pin uniquely. -/

namespace EG.Contract
open Finset
noncomputable section

/-- A star specified by distinct exterior tips and a (possibly varying) pin. -/
def star (Y : Vs) (a : ℕ → ℕ) : Ed := Y.image fun y => s(a y,y)

theorem spoke_inj (p : ℕ) : Function.Injective (fun y : ℕ => s(p,y)) := by
  intro y z h
  rcases Sym2.eq_iff.mp h with h | ⟨h₁,h₂⟩
  · exact h.2
  · exact h₂.trans h₁

@[simp] theorem mem_proxy_star {p y : ℕ} {Y : Vs} : s(p,y) ∈ star Y (fun _ => p) ↔ y ∈ Y := by
  constructor
  · rintro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    exact spoke_inj p he ▸ hz
  · intro h; exact mem_image.mpr ⟨y,h,rfl⟩

theorem on_union {S : Vs} {A B : Ed} (ha : On S A) (hb : On S B) : On S (A ∪ B) :=
  fun x y h => (mem_union.mp h).elim (ha x y) (hb x y)

theorem on_cross {W A O : Vs} (X : Ed) (hA : A ⊆ W) (hO : O ⊆ W) (hd : Disjoint A O) :
    On W (cross X A O) := by
  intro x y he
  rcases (adj_cross.mp he).2 with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact ⟨hA hx,hO hy,fun h => disjoint_left.mp hd hx (h ▸ hy)⟩
  · exact ⟨hO hx,hA hy,fun h => disjoint_left.mp hd hy (h ▸ hx)⟩

theorem on_star {Y W : Vs} {a : ℕ → ℕ} (hs : ∀ y ∈ Y, a y ∈ W ∧ y ∈ W ∧ a y ≠ y) :
    On W (star Y a) := by
  intro x z h
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  obtain ⟨ha,hb,hn⟩ := hs y hy
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨ha,hb,hn⟩
  · exact ⟨hb,ha,hn.symm⟩

/-- Replace a quotient spoke by its actual original edge; all non-spokes
are fixed. Only the values on the quotient edge set will be used. -/
def pull (p : ℕ) (a : ℕ → ℕ) (e : Sym2 ℕ) : Sym2 ℕ :=
  open scoped Classical in
  if h : ∃ y : ℕ, e = s(p,y) then s(a h.choose,h.choose) else e

@[simp] theorem pull_spoke (p y : ℕ) (a : ℕ → ℕ) : pull p a s(p,y) = s(a y,y) := by
  classical
  have h : ∃ z : ℕ, s(p,y) = s(p,z) := ⟨y,rfl⟩
  rw [pull,dif_pos h,← spoke_inj p h.choose_spec]

theorem pull_base {S : Vs} {B : Ed} {p : ℕ} (a : ℕ → ℕ) (hn : p ∉ S) (hB : On S B)
    {e : Sym2 ℕ} (he : e ∈ B) : pull p a e = e := by
  classical
  apply dif_neg
  rintro ⟨y,rfl⟩; exact hn (hB _ _ he).1

theorem image_pull_base {S : Vs} {B : Ed} {p : ℕ} (a : ℕ → ℕ) (hn : p ∉ S) (hB : On S B) :
    B.image (pull p a) = B := by
  calc
    _ = B.image id := image_congr (fun _ he => pull_base a hn hB he)
    _ = B := image_id

theorem image_pull_all {S Y : Vs} {B : Ed} {p : ℕ} (a : ℕ → ℕ) (hn : p ∉ S) (hB : On S B) :
    (B ∪ star Y (fun _ => p)).image (pull p a) = B ∪ star Y a := by
  rw [image_union,image_pull_base a hn hB]
  simp [star,image_image,Function.comp_def]

/-- Projecting a selected representative back is a left inverse on the quotient.
In particular two pieces cannot reuse a physical spoke or base edge. -/
theorem injOn_pull {S g Y : Vs} {B : Ed} {p : ℕ} {a : ℕ → ℕ}
    (hd : Disjoint S g) (hp : p ∈ g) (hY : Y ⊆ S) (ha : ∀ y ∈ Y, a y ∈ g) (hB : On S B) :
    Set.InjOn (pull p a) (B ∪ star Y (fun _ => p) : Ed) := by
  classical
  let f (z : ℕ) := if z ∈ g then p else z
  have hn {x} (hx : x ∈ S) : x ∉ g := disjoint_left.mp hd hx
  have hl (e : Sym2 ℕ) (he : e ∈ B ∪ star Y (fun _ => p)) : Sym2.map f (pull p a e) = e := by
    rcases mem_union.mp he with he | he
    · rw [pull_base a (fun h => hn h hp) hB he]
      induction e using Sym2.inductionOn with | _ x y =>
        obtain ⟨hx,hy,-⟩ := hB x y he
        simp [f,hn hx,hn hy]
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      simp [f,ha y hy,hn (hY hy)]
  exact fun e he z hz h => (hl e he).symm.trans ((congrArg (Sym2.map f) h).trans (hl z hz))

theorem disjoint_pool {S g Y : Vs} {B J : Ed} {a : ℕ → ℕ}
    (hd : Disjoint S g) (hY : Y ⊆ S) (hB : On S B) : Disjoint (B ∪ star Y a) (inside J g) := by
  refine disjoint_left.mpr fun e he hi => ?_
  rcases mem_union.mp he with hb | hs
  · induction e using Sym2.inductionOn with | _ x y =>
      exact disjoint_left.mp hd (hB _ _ hb).1 (adj_inside.mp hi).2.1
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    exact disjoint_left.mp hd (hY hy) (adj_inside.mp hi).2.2

/-- The value at an empty set is irrelevant: no empty group is in `live`. -/
def proxy (g : Vs) := if h : g.Nonempty then g.min' h else 0

theorem proxy_mem {g : Vs} (h : g.Nonempty) : proxy g ∈ g := by
  rw [proxy,dif_pos h]; exact min'_mem ..

def tips (X : Ed) (O g : Vs) := O.filter fun y => (nbr X g y).Nonempty

def pin (X : Ed) (g : Vs) (y : ℕ) := proxy (nbr X g y)

def compressed (X : Ed) (O g : Vs) := star (tips X O g) (fun _ => proxy g)

theorem pin_mem {X : Ed} {O g : Vs} {y : ℕ} (hy : y ∈ tips X O g) :
    pin X g y ∈ g ∧ s(pin X g y,y) ∈ X := by
  obtain ⟨hx,he⟩ := mem_filter.mp (proxy_mem (mem_filter.mp hy).2)
  exact ⟨hx,Sym2.eq_swap (a := y) (b := pin X g y) ▸ he⟩

/-- No edge disappears under projection: the column bound identifies the
chosen pin with the endpoint of *each* retained edge in the column. -/
theorem physical_star {X : Ed} {O g : Vs}
    (hc : ∀ y ∈ O, (nbr X g y).card ≤ 1) :
    star (tips X O g) (pin X g) = cross X g O := by
  ext e
  constructor
  · intro he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨hx,he⟩ := pin_mem hy
    exact adj_cross.mpr ⟨he,Or.inl ⟨hx,(mem_filter.mp hy).1⟩⟩
  · intro he
    obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp he
    have hm : x ∈ nbr X g y := mem_filter.mpr ⟨hx,Sym2.eq_swap (a := x) (b := y) ▸ he⟩
    have ht : y ∈ tips X O g := mem_filter.mpr ⟨hy,x,hm⟩
    have hp : pin X g y = x := card_le_one.mp (hc y hy) _ (proxy_mem ⟨x,hm⟩) _ hm
    exact mem_image.mpr ⟨y,ht,by rw [hp]⟩

theorem pin_row {X : Ed} {O g : Vs} (v : ℕ) :
    ((tips X O g).filter fun y => pin X g y = v).card ≤ (nbr X O v).card := by
  apply card_le_card
  intro y hy
  obtain ⟨ht,hv⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hv ▸ (pin_mem ht).2⟩

def live (G : Finset Vs) := G.filter Finset.Nonempty

@[simp] theorem live_span (G : Finset Vs) : (live G).biUnion id = G.biUnion id := by
  ext x
  simp only [live,mem_biUnion,mem_filter,id_eq]
  exact ⟨fun ⟨g,⟨hg,_⟩,hx⟩ => ⟨g,hg,hx⟩,fun ⟨g,hg,hx⟩ => ⟨g,⟨hg,x,hx⟩,hx⟩⟩

def vertices (S : Vs) (G : Finset Vs) := S ∪ G.image proxy

def edges (B X : Ed) (O : Vs) (G : Finset Vs) := B ∪ G.biUnion (compressed X O)

theorem quotient_on {S O : Vs} {G : Finset Vs} {B X : Ed} (hB : On S B) (hO : O ⊆ S)
    (hne : ∀ g ∈ G, g.Nonempty) (hd : ∀ g ∈ G, Disjoint S g) :
    On (vertices S G) (edges B X O G) := by
  apply on_union (hB.mono subset_union_left Subset.rfl)
  intro x y he
  obtain ⟨g,hg,he⟩ := mem_biUnion.mp he
  apply on_star (Y := tips X O g) (a := fun _ => proxy g) _ x y he
  intro z hz
  have hm := hO (mem_filter.mp hz).1
  refine ⟨mem_union_right _ (mem_image.mpr ⟨g,hg,rfl⟩),mem_union_left _ hm,?_⟩
  exact fun h => disjoint_left.mp (hd g hg) hm (h ▸ proxy_mem (hne g hg))

theorem quotient_size {V Q : Vs} (G : Finset Vs) (hQ : Q ⊆ V) :
    (vertices ((V \ Q) ∪ (Q \ G.biUnion id)) (live G)).card ≤
      V.card - Q.card + (Q \ G.biUnion id).card + G.card := by
  have h₁ := card_union_le (V \ Q) (Q \ G.biUnion id)
  rw [card_sdiff_of_subset hQ] at h₁
  exact (card_union_le ..).trans (Nat.add_le_add h₁ (card_image_le.trans (card_filter_le ..)))

/-- Split all retained boundary edges into the uncompressed part and the
per-group stars. The hypothesis is orientation independent. -/
theorem boundary_split {X : Ed} {Q O : Vs} (G : Finset Vs)
    (hb : ∀ x y : ℕ, s(x,y) ∈ X → x ∈ Q ∧ y ∈ O ∨ y ∈ Q ∧ x ∈ O) :
    cross X (Q \ G.biUnion id) O ∪ (live G).biUnion (fun g => cross X g O) = X := by
  apply Subset.antisymm
  · apply union_subset (filter_subset ..)
    intro e he
    obtain ⟨g,_,he⟩ := mem_biUnion.mp he
    exact (mem_filter.mp he).1
  · intro e he
    obtain ⟨x,hx,y,hy,rfl⟩ : ∃ x ∈ Q, ∃ y ∈ O, e = s(x,y) := by
      induction e using Sym2.inductionOn with | _ x y =>
        rcases hb x y he with ⟨hx,hy⟩ | ⟨hy,hx⟩
        · exact ⟨x,hx,y,hy,rfl⟩
        · exact ⟨y,hy,x,hx,Sym2.eq_swap⟩
    by_cases hm : x ∈ G.biUnion id
    · obtain ⟨g,hg,hxg⟩ := mem_biUnion.mp hm
      exact mem_union_right _ (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,x,hxg⟩,
        adj_cross.mpr ⟨he,Or.inl ⟨hxg,hy⟩⟩⟩)
    · exact mem_union_left _ (adj_cross.mpr ⟨he,Or.inl ⟨mem_sdiff.mpr ⟨hx,hm⟩,hy⟩⟩)

end
end EG.Contract
