import Submission.Erdos571.DualSmallPrune

/-! After fixing both poles, multiplicities and star loads follow from the
pointwise tests. The two star arguments use the same interval with offset
`a = 1` (left terminal) or `a = 0` (right terminal). No slotting or thinning
is part of this bound. -/
namespace E571Work.Dual.Small
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] {H : Host V M} {s T : ℕ} {P Q : V}

/-- Data on a retained pole fibre, inherited by every subfamily. -/
structure Fixed (H : Host V M) (s T : ℕ) (P Q : V) (X : Finset (Window V s)) : Prop where
  start : ∀ p ∈ X, p 0 = P
  stop : ∀ p ∈ X, p (Fin.last (s+3)) = Q
  good : ∀ p ∈ X, goodRoute H p
  test : ∀ p ∈ X, Tested H s T p

namespace Fixed
variable {X Y : Finset (Window V s)} (hX : Fixed H s T P Q X)

include hX

lemma mono (h : Y ⊆ X) : Fixed H s T P Q Y :=
  ⟨fun p hp ↦ hX.start p (h hp), fun p hp ↦ hX.stop p (h hp),
   fun p hp ↦ hX.good p (h hp), fun p hp ↦ hX.test p (h hp)⟩

/-- Outside an interval covering all nonpoles, a fixed pole fibre has no
remaining freedom. -/
private lemma exterior {a e : ℕ} (ha : a ≤ 1) (he : s+2 ≤ e) {p q : Window V s}
    (hp : p ∈ X) (hq : q ∈ X) (t : Fin (s+4)) (ht : t.val < a ∨ e < t.val) : p t = q t := by
  rcases ht with hl|hr
  · rw [show t = 0 by apply Fin.ext; change t.val = 0; omega]; exact (hX.start _ hp).trans (hX.start _ hq).symm
  · rw [show t = Fin.last (s+3) by apply Fin.ext; change t.val = s+3; omega]; exact (hX.stop _ hp).trans (hX.stop _ hq).symm

private lemma seg_inj {a j : ℕ} (h : a+j ≤ s+3) (ha : a ≤ 1) (he : s+2 ≤ a+j) :
    Set.InjOn (fun p : Window V s ↦ seg p a j h) ↑X := by
  intro p hp q hq hEq; funext t
  by_cases ht : t.val < a ∨ a+j < t.val
  · exact hX.exterior ha he hp hq t ht
  · exact seg_eq_at hEq t (by omega) (by omega)

omit hX in
private def piece (p : Window V s) (a e : ℕ) (ha : a ≤ e) (he : e ≤ s+3) : Route V (e-a) :=
  seg p a (e-a) (by omega)

private lemma piece_data (hne : X.Nonempty) {a e : ℕ} (ha : a ≤ e) (he : e ≤ s+3) (hlen : e-a ≤ s+1)
    {x y : V} (hx : ∀ p ∈ X, pt p a (by omega) = x) (hy : ∀ p ∈ X, pt p e he = y) :
    Set.MapsTo (fun p : Window V s ↦ piece p a e ha he) (↑X) (↑(routes H (e-a) x y)) ∧ (routes H (e-a) x y).card ≤ T := by
  have hy' (p) (hp : p ∈ X) : pt p (a+(e-a)) (by omega) = y := by simpa only [Nat.add_sub_of_le ha] using hy p hp
  constructor
  · intro p hp; rw [← hx p hp,← hy' p hp]; exact seg_mem H (hX.good _ hp).1 _
  · obtain ⟨p,hp⟩ := hne
    simpa only [hx p hp,hy' p hp] using (hX.test p hp).short a (e-a) (by omega) hlen

private lemma single_bound {a e : ℕ} (ha : a ≤ 1) (he : s+2 ≤ e) (hae : a ≤ e) (h : e ≤ s+3) (hj : e-a ≤ s+1)
    {x y : V} (hx : ∀ p ∈ X, pt p a (by omega) = x) (hy : ∀ p ∈ X, pt p e h = y) : X.card ≤ T := by
  rcases X.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨hmap,hc⟩ := hX.piece_data hne hae h hj hx hy
  exact (card_le_card_of_injOn _ hmap (hX.seg_inj (by omega) ha (by omega))).trans hc

/-- Split at the fixed internal vertex. The complementary pole edge, if
present, contributes no factor. -/
private lemma split_bound {a r e : ℕ} (ha : a ≤ 1) (he : s+2 ≤ e) (har : a ≤ r) (hre : r ≤ e) (h : e ≤ s+3)
    (hj : r-a ≤ s+1) (hj' : e-r ≤ s+1) {x z y : V}
    (hx : ∀ p ∈ X, pt p a (by omega) = x) (hz : ∀ p ∈ X, pt p r (by omega) = z)
    (hy : ∀ p ∈ X, pt p e h = y) : X.card ≤ T*T := by
  rcases X.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨hf,hl⟩ := hX.piece_data hne har (by omega) hj hx hz
  obtain ⟨hg,hr⟩ := hX.piece_data hne hre h hj' hz hy
  have hinj : X.card ≤ ((routes H (r-a) x z) ×ˢ (routes H (e-r) z y)).card := by
    apply card_le_card_of_injOn (fun p ↦ (piece p a r har (by omega),piece p r e hre h))
    · intro p hp; exact mem_product.mpr ⟨hf hp,hg hp⟩
    · intro p hp q hq heq; funext t
      by_cases ht : t.val < a ∨ e < t.val
      · exact hX.exterior ha he hp hq t ht
      by_cases hm : t.val ≤ r
      · exact seg_eq_at (h := by omega) (congrArg Prod.fst heq : piece p a r _ _ = piece q a r _ _) t (by omega) (by omega)
      · exact seg_eq_at (h := by omega) (congrArg Prod.snd heq : piece p r e _ _ = piece q r e _ _) t (by omega) (by omega)
  rw [card_product] at hinj; exact hinj.trans (Nat.mul_le_mul hl hr)

private lemma marked_bound {a : ℕ} (ha : a ≤ 1) {x y : V}
    (hx : ∀ p ∈ X, pt p a (by omega) = x) (hy : ∀ p ∈ X, pt p (a+(s+2)) (by omega) = y)
    (i : Fin (s+2)) (c : M) (hc : ∀ p ∈ X, c ∈ lab H (seg p a (s+2) (by omega)) i) : X.card ≤ T := by
  rcases X.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨p,hp⟩ := hne
  have h := (hX.test p hp).mark a (by omega) i c (hc p hp)
  rw [hx p hp,hy p hp] at h
  apply le_trans _ h
  apply card_le_card_of_injOn (fun p ↦ seg p a (s+2) (by omega)) _ (hX.seg_inj (by omega) ha (by omega))
  intro q hq; apply mem_filter.mpr; refine ⟨?_,hc q hq⟩
  rw [← hx q hq,← hy q hq]; exact seg_mem H (hX.good q hq).1 (by omega)

omit hX [Fintype V] in
private lemma central_lab (a : ℕ) (ha : a ≤ 1) (i : Fin (s+1)) (p : Window V s) :
    lab H (seg p a (s+2) (by omega)) ⟨i.val+1-a,by omega⟩ =
      H.marks (Window.central p i.castSucc) (Window.central p i.succ) := by
  apply congrArg₂ H.marks <;> apply congrArg p <;> apply Fin.ext
  · change a+(i.val+1-a) = i.val+1; omega
  · change a+(i.val+1-a+1) = i.val+1+1; omega

private lemma star_bound {a : ℕ} (ha : a ≤ 1) {x y : V}
    (hx : ∀ p ∈ X, pt p a (by omega) = x) (hy : ∀ p ∈ X, pt p (a+(s+2)) (by omega) = y)
    (c : V ⊕ M) (hc : ∀ p ∈ X, c ∈ Window.coreMarks H p) : X.card ≤ s*(T*T) + (s+1)*T := by
  cases c with
  | inl z =>
    let F (i : Fin s) := X.filter (fun p ↦ Window.inner p i = z)
    have cover (p) (hp : p ∈ X) : ∃ i, p ∈ F i := by
      have h := hc p hp; simp [Window.coreMarks] at h
      obtain ⟨i,hi⟩ := h; exact ⟨i,mem_filter.mpr ⟨hp,hi⟩⟩
    have bound (i : Fin s) : (F i).card ≤ T*T := by
      apply (hX.mono (filter_subset _ _) (Y := F i)).split_bound (a := a) (r := i.val+2) (e := a+(s+2))
        ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (x := x) (z := z) (y := y)
      · intro p hp; exact hx p (mem_filter.mp hp).1
      · intro p hp; exact (mem_filter.mp hp).2
      · intro p hp; exact hy p (mem_filter.mp hp).1
    have h := card_cover_const X F (T*T) cover bound; rw [Fintype.card_fin] at h; omega
  | inr c =>
    let F (i : Fin (s+1)) := X.filter (fun p ↦ c ∈ H.marks (Window.central p i.castSucc) (Window.central p i.succ))
    have cover (p) (hp : p ∈ X) : ∃ i, p ∈ F i := by
      have h := hc p hp; simp [Window.coreMarks] at h
      obtain ⟨i,hi⟩ := h; exact ⟨i,mem_filter.mpr ⟨hp,hi⟩⟩
    have bound (i : Fin (s+1)) : (F i).card ≤ T := by
      apply (hX.mono (filter_subset _ _) (Y := F i)).marked_bound ha (x := x) (y := y)
        (fun p hp ↦ hx p (mem_filter.mp hp).1) (fun p hp ↦ hy p (mem_filter.mp hp).1) ⟨i.val+1-a,by omega⟩ c
      intro p hp; rw [central_lab a ha]; exact (mem_filter.mp hp).2
    have h := card_cover_const X F T cover bound; rw [Fintype.card_fin] at h; omega

omit hX in
/-- A single load constant for all three `Cut` fields. -/
def load (s T : ℕ) := T + (s*(T*T) + (s+1)*T)

lemma toCut (hside : H.side P = true) : Cut H P Q (load s T) X := by
  refine ⟨hX.start,hX.stop,hside,hX.good,?_,?_,?_⟩
  · intro x y
    let Y := X.filter (fun p ↦ Window.left p = x ∧ Window.right p = y)
    apply le_trans (b := T) _ (Nat.le_add_right ..)
    apply (hX.mono (Y := Y) (filter_subset _ _)).single_bound (a := 1) (e := s+2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (x := x) (y := y)
    · intro p hp; exact (mem_filter.mp hp).2.1
    · intro p hp; exact (mem_filter.mp hp).2.2
  · intro x c
    let Y := X.filter (fun p ↦ Window.left p = x ∧ c ∈ Window.coreMarks H p)
    apply le_trans _ (Nat.le_add_left _ T)
    apply (hX.mono (Y := Y) (filter_subset _ _)).star_bound (a := 1) (by omega) (x := x) (y := Q) _ _ c
    · intro p hp; exact (mem_filter.mp hp).2.2
    · intro p hp; exact (mem_filter.mp hp).2.1
    · intro p hp; apply Eq.trans _ (hX.stop p (mem_filter.mp hp).1)
      apply congrArg p; apply Fin.ext; change 1+(s+2) = s+3; omega
  · intro y c
    let Y := X.filter (fun p ↦ Window.right p = y ∧ c ∈ Window.coreMarks H p)
    apply le_trans _ (Nat.le_add_left _ T)
    apply (hX.mono (Y := Y) (filter_subset _ _)).star_bound (a := 0) (by omega) (x := P) (y := y) _ _ c
    · intro p hp; exact (mem_filter.mp hp).2.2
    · intro p hp; exact hX.start p (mem_filter.mp hp).1
    · intro p hp
      apply Eq.trans _ (mem_filter.mp hp).2.1
      apply congrArg p; apply Fin.ext; change 0+(s+2) = s+2; omega

end Fixed
end
end E571Work.Dual.Small
