import Submission.E571.PhysicalRouting

/-! Routing with one reserved mediator per bond and fresh physical tails.
The reservoir version lets the ordinary physical router choose the mediator
when it is handed its ban (which includes the other named positions and every
previously used interior). Thus even across petals no mediator is reused. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.ShortRouting
open PathTools
variable {V : Type*} {G : SimpleGraph V}

/-- The join after the initial `h` edges of a path of total length `s+h`. -/
def joinPos (s h : ℕ) : Fin ((s+h)+1) := ⟨h,by omega⟩

/-- Prepend an entire injective tail to an ample path while reserving all its
vertices. Both final ends are exempt from the ban; record the join position. -/
theorem prefix_link_at {s h A : ℕ} (p : (Path h).Copy G) (v : V) (S : Finset V)
    (miss : v ∉ Set.range p) (clean : ∀ i ≠ 0, p i ∉ S)
    (tail : Link G s A (p (Fin.last h)) v) (budget : S.card+h ≤ A) :
    ∃ f : (Path (s+h)).Copy G, f 0 = p 0 ∧ f (Fin.last _) = v ∧ f (joinPos s h) = p (Fin.last h) ∧
      ∀ i, i ≠ 0 → i ≠ Fin.last _ → f i ∉ S := by
  classical
  induction h generalizing S with
  | zero =>
    obtain ⟨f,h₀,h₁,hf⟩ := tail S (by simpa using budget)
    exact ⟨f,h₀,h₁,h₀,hf⟩
  | succ h ih =>
    let q := p.comp (dropFirst h)
    have eq (i : Fin (h+1)) : q i = p i.succ := by simp [q]
    have e : G.Adj (p 0) (q 0) := by rw [eq]; exact adj_first p.toHom
    have last : q (Fin.last h) = p (Fin.last (h+1)) := by rw [eq]; rfl
    obtain ⟨f,h₀,h₁,join,avoid⟩ := ih q (insert (p 0) S) (fun ⟨i,hi⟩ => miss ⟨i.succ,(eq i).symm.trans hi⟩)
      (fun i _ => by rw [eq,mem_insert]; exact not_or.mpr ⟨p.injective.ne (Fin.succ_ne_zero _),clean _ (Fin.succ_ne_zero _)⟩)
      (last.symm ▸ tail) (by have := card_insert_le (p 0) S; omega)
    have hpf : p 0 ∉ Set.range f := by
      rintro ⟨i,hi⟩
      by_cases hz : i = 0
      · subst i; exact e.ne (hi.symm.trans h₀)
      by_cases h' : i = Fin.last (s+h)
      · subst i; exact miss ⟨0,hi.symm.trans h₁⟩
      exact avoid i hz h' (mem_insert.mpr (Or.inl hi))
    refine ⟨prepend f (h₀.symm ▸ e) hpf,rfl,h₁,show f (joinPos s h) = _ from join.trans last,?_⟩
    intro i h h'
    induction i using Fin.cases with
    | zero => contradiction
    | succ i =>
      change f i ∉ S
      by_cases he : i = 0
      · subst i; rw [h₀,eq]; exact clean _ (Fin.succ_ne_zero _)
      · exact fun hh => avoid i he (fun he' => h' (congrArg Fin.succ he')) (mem_insert_of_mem hh)

/-- Join the two actual links at the *specified* mediator, with its physical
coordinate certified. This works even if either final end is in `S`. -/
theorem through_tag {j A : ℕ} (hj : 0 < j) {u v b : V} (hne : u ≠ v)
    (hu : Link G j A u b) (hv : Link G j A v b) (S : Finset V) (hbS : b ∉ S)
    (budget : S.card+j ≤ A) : ∃ f : (Path (j+j)).Copy G, f 0 = u ∧ f (Fin.last _) = v ∧
      f (joinPos j j) = b ∧ ∀ i, i ≠ 0 → i ≠ Fin.last _ → f i ∉ S := by
  obtain ⟨p,p₀,p₁,ha⟩ := hu (insert v S) ((card_insert_le ..).trans (by omega))
  have hm : v ∉ Set.range p := by
    rintro ⟨i,hi⟩
    by_cases hz : i = 0
    · subst i; exact hne (p₀.symm.trans hi)
    by_cases h' : i = Fin.last j
    · subst i; exact hv.ends_ne hj (hi.symm.trans p₁)
    exact ha i hz h' (mem_insert.mpr (Or.inl hi))
  obtain ⟨f,h₀,h₁,join,clean⟩ := prefix_link_at p v S hm (fun i h => by
    by_cases hh : i = Fin.last j
    · simpa only [hh,p₁] using hbS
    · exact fun hi => ha i h hh (mem_insert_of_mem hi)) (p₁.symm ▸ hv.symm) (by omega)
  exact ⟨f,h₀.trans p₀,h₁,join.trans p₁,clean⟩

/-- A fresh reserved mediator, and no *other* reserved vertex anywhere in
the interior of the two-link segment. -/
theorem clean_tag_route {j A : ℕ} (hj : 0 < j) {T : Finset V} {u v : V} (hne : u ≠ v)
    (hu : ∀ b ∈ T, Link G j A u b) (hv : ∀ b ∈ T, Link G j A v b)
    (S : Finset V) (ht : S.card < T.card) (budget : S.card+T.card+j ≤ A) :
    ∃ b ∈ T, b ∉ S ∧ ∃ f : (Path (j+j)).Copy G, f 0 = u ∧ f (Fin.last _) = v ∧ f (joinPos j j) = b ∧
      ∀ i, i ≠ 0 → i ≠ Fin.last _ → f i ∉ S ∧ (f i ∈ T → f i = b) := by
  classical
  obtain ⟨b,hb,hbS⟩ := exists_mem_notMem_of_card_lt_card ht
  let S' := S ∪ T.erase b
  have hn : b ∉ S' := by simp [S',hbS]
  have hs : S'.card ≤ S.card+T.card := (card_union_le ..).trans (Nat.add_le_add_left card_erase_le _)
  obtain ⟨f,h₀,h₁,join,away⟩ := through_tag hj hne (hu b hb) (hv b hb) S' hn (by omega)
  refine ⟨b,hb,hbS,f,h₀,h₁,join,fun i hi hi' => ?_⟩
  have h := away i hi hi'
  exact ⟨fun hh => h (mem_union_left _ hh),fun hh => by
    by_contra he; exact h (mem_union_right _ (mem_erase.mpr ⟨he,hh⟩))⟩

/-- Two full links through one fresh member of the common tag list. The
physical packing router books the intermediates of each such segment before
asking for the next one, so no bonds or petals share a mediator. -/
theorem via_tags {j A P : ℕ} (hj : 0 < j) {T : Finset V} (ht : P < T.card)
    {u v : V} (hne : u ≠ v) (hu : ∀ b ∈ T, Link G j A u b) (hv : ∀ b ∈ T, Link G j A v b)
    (budget : P+T.card+j ≤ A) : Link G (j+j) P u v := by
  intro S hS
  obtain ⟨_,_,_,f,h₀,h₁,_,clean⟩ := clean_tag_route hj hne hu hv S (hS.trans_lt ht) (by omega)
  exact ⟨f,h₀,h₁,fun i hi hi' => (clean i hi hi').1⟩

/-- Two-sided actual core; `point` and `sponsor` are sets of physical labels.
The routing does not rely on treating labels on these lists as disjoint. -/
structure Core (G : SimpleGraph V) (L : ℕ) where
  point : Finset V
  sponsor : Finset V
  nonempty : point.Nonempty
  left (u) : u ∈ point → L ≤ (sponsor.filter (G.Adj u)).card
  right (y) : y ∈ sponsor → L ≤ (point.filter (G.Adj y)).card

namespace Core
variable {L : ℕ} (J : Core G L)

def side (h : ℕ) : Finset V := if Even h then J.point else J.sponsor
@[simp] theorem side_zero : J.side 0 = J.point := by simp [side]

theorem step (h : ℕ) {x : V} (hx : x ∈ J.side (h+1)) : L ≤ ((J.side h).filter (G.Adj x)).card := by
  by_cases he : Even h <;> simp [side,Nat.even_add_one,he] at hx ⊢
  · exact J.right _ hx
  · exact J.left _ hx

theorem size_sides (hL : 0 < L) : L ≤ J.point.card ∧ L ≤ J.sponsor.card := by
  obtain ⟨x,hx⟩ := J.nonempty
  have hd := J.left x hx
  obtain ⟨y,hy⟩ := card_pos.mp (hL.trans_le hd)
  exact ⟨(J.right y (mem_filter.mp hy).1).trans (card_filter_le ..),hd.trans (card_filter_le ..)⟩

/-- Spend all extra tail steps on the black side. At each recursion the white
end itself is excluded from the pool of intermediates. -/
theorem tail {s : ℕ} (h P : ℕ) {v : V} (hL : P+h+1 ≤ L)
    (base : ∀ x ∈ J.point, x ≠ v → Link G s (P+h) x v) :
    ∀ x ∈ J.side h, x ≠ v → Link G (s+h) P x v := by
  classical
  induction h generalizing P with
  | zero => simpa using base
  | succ h ih =>
    have tail := ih (P+1) (by omega) (by simpa only [show P+1+h = P+(h+1) by omega] using base)
    intro x hx hn
    let Y := (J.side h).filter (G.Adj x)
    have hc : L ≤ Y.card := J.step h hx
    apply Link.of_neighbors hn (Y.erase v) (by by_cases hv : v ∈ Y
                                               · have := card_erase_add_one hv; omega
                                               · rw [erase_eq_of_notMem hv]; omega)
    intro y hy
    obtain ⟨hne,hm⟩ := mem_erase.mp hy
    obtain ⟨hm,hadj⟩ := mem_filter.mp hm
    exact ⟨hadj,tail y hm hne⟩

end Core

/-- A star with a fresh anchor, and `t` distinct leaves in a prescribed pool.
For terminals only one of these leaves will be used, shared across petals. -/
def Stars (G : SimpleGraph V) (C : Finset V) (t N : ℕ) : Prop :=
  ∀ ban : Finset V, ban.card ≤ N → ∃ a ∉ ban, t ≤ ((C.filter (G.Adj a)) \ ban).card

theorem Core.stars_point {L t N : ℕ} (J : Core G L) (hL : N+t+1 ≤ L) : Stars G J.point t N := by
  intro ban hb
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card ((show ban.card < L by omega).trans_le (J.size_sides (by omega)).2)
  exact ⟨a,han,by have := J.right a ha; have := card_le_card_sdiff_add_card (s := J.point.filter (G.Adj a)) (t := ban); omega⟩

theorem Core.stars_side {L t N : ℕ} (J : Core G L) (h : ℕ) (hL : N+t+1 ≤ L) : Stars G (J.side h) t N := by
  by_cases he : Even h
  · simpa [Core.side,he] using J.stars_point hL
  rw [Core.side,if_neg he]
  intro ban hb
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card ((show ban.card < L by omega).trans_le (J.size_sides (by omega)).1)
  exact ⟨a,han,by have := J.left a ha; have := card_le_card_sdiff_add_card (s := J.sponsor.filter (G.Adj a)) (t := ban); omega⟩

end Erdos571.Upper.ShortRouting
