import Mathlib
/-! Paired circumcircles. -/
namespace Erdos104.TwinBoxes
open Finset
attribute [local instance low] Classical.propDecidable
noncomputable section
structure Layout (E A B C U V : Type*) where
  a : E → A
  b : E → B
  c : E → C
  l : A → U
  r : B → V
def R (J L : ℕ) : ℕ := 8 * (L + 1) * (J + 1)
def weight (J L : ℕ) : ℕ := (4 * L + 1) * (J + 1) ^ 2
def M (J L : ℕ) : ℕ := R J L ^ 2 * weight J L
@[simp] theorem R_pos (J L : ℕ) : 0 < R J L := by unfold R; positivity
@[simp] theorem M_pos (J L : ℕ) : 0 < M J L := by unfold M R weight; positivity
namespace Layout
variable {E A B C U V : Type*} (D : Layout E A B C U V)
def key (e : E) : U × V := (D.l (D.a e), D.r (D.b e))
def occupied (s : Finset E) : Finset (U × V) := s.image D.key
def σ (s : Finset E) (p : U × V) : Finset E := s.filter fun e => D.key e = p
def aNames (s : Finset E) : Finset U := (s.image D.a).image D.l
def bNames (s : Finset E) : Finset V := (s.image D.b).image D.r
def aPart (s : Finset E) (u : U) : Finset A := (s.image D.a).filter fun x => D.l x = u
def bPart (s : Finset E) (v : V) : Finset B := (s.image D.b).filter fun y => D.r y = v
def menu (s : Finset E) : Finset (Finset A) := (D.aNames s).image (D.aPart s)
def visits (s : Finset E) (z : C) : Finset (U × V) := (s.filter fun e => D.c e = z).image D.key
def roles (t : Finset E) : ℕ := (t.image D.a).card + (t.image D.b).card + (t.image D.c).card
variable {D} {s : Finset E} {p q : U × V} {e : E}
@[simp] theorem mem_σ : e ∈ D.σ s p ↔ e ∈ s ∧ D.key e = p := mem_filter
theorem σ_subset (D : Layout E A B C U V) (s : Finset E) (p : U × V) : D.σ s p ⊆ s :=
  filter_subset ..
theorem disjoint_σ (hpq : p ≠ q) : Disjoint (D.σ s p) (D.σ s q) :=
  Finset.disjoint_left.mpr fun _ he₁ he₂ => hpq ((mem_σ.mp he₁).2.symm.trans (mem_σ.mp he₂).2)
theorem users_le_one (D : Layout E A B C U V) (s : Finset E) (X : Finset (U × V)) (e : E) :
    (X.filter fun p => e ∈ D.σ s p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  exact (mem_σ.mp (mem_filter.mp hp).2).2.symm.trans (mem_σ.mp (mem_filter.mp hq).2).2
theorem names_of_occupied (hp : p ∈ D.occupied s) : p.1 ∈ D.aNames s ∧ p.2 ∈ D.bNames s := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hp
  exact ⟨mem_image_of_mem _ (mem_image_of_mem _ he), mem_image_of_mem _ (mem_image_of_mem _ he)⟩
theorem part_mem_menu (hp : p ∈ D.occupied s) : D.aPart s p.1 ∈ D.menu s :=
  mem_image_of_mem _ (names_of_occupied hp).1
theorem a_support (D : Layout E A B C U V) (s : Finset E) (p : U × V) :
    (D.σ s p).image D.a ⊆ D.aPart s p.1 := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  obtain ⟨hs, hk⟩ := mem_σ.mp he
  exact mem_filter.mpr ⟨mem_image_of_mem _ hs, congrArg Prod.fst hk⟩
theorem b_support (D : Layout E A B C U V) (s : Finset E) (p : U × V) :
    (D.σ s p).image D.b ⊆ D.bPart s p.2 := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := mem_image.mp hy
  obtain ⟨hs, hk⟩ := mem_σ.mp he
  exact mem_filter.mpr ⟨mem_image_of_mem _ hs, congrArg Prod.snd hk⟩
theorem sum_box_pins_eq_sum_visits (D : Layout E A B C U V) (s : Finset E) :
    ∑ p ∈ D.occupied s, ((D.σ s p).image D.c).card = ∑ z ∈ s.image D.c, (D.visits s z).card := by
  let rel (p : U × V) (z : C) := ∃ e ∈ s, D.key e = p ∧ D.c e = z
  have ha (p) : (s.image D.c).bipartiteAbove rel p = (D.σ s p).image D.c := by
    ext z
    simp only [mem_bipartiteAbove, rel, mem_image, mem_σ]
    constructor
    · rintro ⟨_, e, he, hk, hc⟩
      exact ⟨e, ⟨he, hk⟩, hc⟩
    · rintro ⟨e, ⟨he, hk⟩, hc⟩
      exact ⟨⟨e, he, hc⟩, e, he, hk, hc⟩
  have hb (z) : (D.occupied s).bipartiteBelow rel z = D.visits s z := by
    ext p
    simp only [mem_bipartiteBelow, occupied, rel, visits, mem_image, mem_filter]
    constructor
    · rintro ⟨_, e, he, hk, hc⟩
      exact ⟨e, ⟨he, hc⟩, hk⟩
    · rintro ⟨e, ⟨he, hc⟩, hk⟩
      exact ⟨⟨e, he, hk⟩, e, he, hk, hc⟩
  simpa only [ha, hb] using sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := D.occupied s) (t := s.image D.c) rel
structure Bounds (D : Layout E A B C U V) (s : Finset E) (n K J L : ℕ) : Prop where
  c_card : (s.image D.c).card ≤ n
  ab_two : ∀ x y, (s.filter fun e => D.a e = x ∧ D.b e = y).card ≤ 2
  a_width : ∀ u ∈ D.aNames s, (D.aPart s u).card ≤ K
  b_width : ∀ v ∈ D.bNames s, (D.bPart s v).card ≤ K
  a_names : (D.aNames s).card * K ≤ J * n
  b_names : (D.bNames s).card * K ≤ J * n
  visits_le : ∀ z ∈ s.image D.c, (D.visits s z).card * K ≤ J * n
  dense : n ^ 2 ≤ L * s.card
variable {n K J L : ℕ}
theorem Bounds.box_budget (h : D.Bounds s n K J L) : (D.occupied s).card * K ^ 2 ≤ (J * n) ^ 2 := by
  have sub : D.occupied s ⊆ D.aNames s ×ˢ D.bNames s := fun _ hp => mem_product.mpr (names_of_occupied hp)
  calc
    _ ≤ (D.aNames s ×ˢ D.bNames s).card * K ^ 2 := Nat.mul_le_mul_right _ (card_le_card sub)
    _ = ((D.aNames s).card * K) * ((D.bNames s).card * K) := by rw [card_product]; ring
    _ ≤ _ := by simpa only [sq] using Nat.mul_le_mul h.a_names h.b_names
theorem Bounds.pin_budget (h : D.Bounds s n K J L) :
    (∑ p ∈ D.occupied s, ((D.σ s p).image D.c).card) * K ≤ J * n ^ 2 := by
  rw [sum_box_pins_eq_sum_visits, Finset.sum_mul]
  calc
    _ ≤ ∑ _z ∈ s.image D.c, J * n := sum_le_sum h.visits_le
    _ = (s.image D.c).card * (J * n) := by simp
    _ ≤ n * (J * n) := Nat.mul_le_mul_right _ h.c_card
    _ = _ := by ring
theorem Bounds.box_mass_le (h : D.Bounds s n K J L) (hp : p ∈ D.occupied s) :
    (D.σ s p).card ≤ 2 * K ^ 2 := by
  let pairs := D.aPart s p.1 ×ˢ D.bPart s p.2
  have hm : (D.σ s p).card ≤ 2 * pairs.card := by
    apply card_le_mul_card_image_of_maps_to (f := fun e => (D.a e, D.b e))
    · exact fun e he => mem_product.mpr ⟨D.a_support s p (mem_image_of_mem _ he),
        D.b_support s p (mem_image_of_mem _ he)⟩
    · rintro ⟨x, y⟩ _
      apply (card_le_card ?_).trans (h.ab_two x y)
      intro e he
      obtain ⟨hs, hab⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_σ.mp hs).1, congrArg Prod.fst hab, congrArg Prod.snd hab⟩
  obtain ⟨hu, hv⟩ := names_of_occupied hp
  apply hm.trans (Nat.mul_le_mul_left 2 ?_)
  simpa only [pairs, card_product, sq] using Nat.mul_le_mul (h.a_width _ hu) (h.b_width _ hv)
def Good (D : Layout E A B C U V) (s : Finset E) (K J L : ℕ) (p : U × V) : Prop :=
  D.roles (D.σ s p) ≤ R J L * K ∧ (R J L * K) ^ 2 ≤ M J L * (D.σ s p).card
def selected (D : Layout E A B C U V) (s : Finset E) (K J L : ℕ) : Finset (U × V) :=
  (D.occupied s).filter (D.Good s K J L)
@[simp] theorem mem_selected : p ∈ D.selected s K J L ↔ p ∈ D.occupied s ∧ D.Good s K J L p :=
  mem_filter
private theorem Bounds.bad_charge (h : D.Bounds s n K J L) (hp : p ∈ D.occupied s)
    (hbad : ¬D.Good s K J L p) : weight J L * (D.σ s p).card ≤
      K ^ 2 + (J + 1) * (((D.σ s p).image D.c).card * K) := by
  let q₀ := 2 * (4 * L + 1) * (J + 1)
  by_cases hc : ((D.σ s p).image D.c).card ≤ q₀ * K
  · obtain ⟨hu, hv⟩ := names_of_occupied hp
    have ha := (card_le_card (D.a_support s p)).trans (h.a_width _ hu)
    have hb := (card_le_card (D.b_support s p)).trans (h.b_width _ hv)
    have hR : 2 + q₀ ≤ R J L := by dsimp [q₀, R]; ring_nf; omega
    have hr : D.roles (D.σ s p) ≤ R J L * K := calc
      _ ≤ K + K + q₀ * K := Nat.add_le_add (Nat.add_le_add ha hb) hc
      _ = (2 + q₀) * K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hR
    have hsparse : weight J L * (D.σ s p).card < K ^ 2 := by
      apply lt_of_not_ge
      intro hm
      apply hbad ⟨hr, ?_⟩
      rw [mul_pow, M, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hm
    exact hsparse.le.trans (Nat.le_add_right ..)
  · calc
      _ ≤ weight J L * (2 * K ^ 2) := Nat.mul_le_mul_left _ (h.box_mass_le hp)
      _ = (J + 1) * ((q₀ * K) * K) := by dsimp [q₀, weight]; ring
      _ ≤ (J + 1) * (((D.σ s p).image D.c).card * K) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_of_not_ge hc))
      _ ≤ _ := Nat.le_add_left ..
theorem Bounds.retained (h : D.Bounds s n K J L) :
    s.card ≤ 2 * ∑ p ∈ D.selected s K J L, (D.σ s p).card := by
  let P := D.occupied s
  let Y := P.filter fun p => ¬D.Good s K J L p
  let m (p : U × V) := (D.σ s p).card
  let d (p : U × V) := ((D.σ s p).image D.c).card
  let w := weight J L
  have sub : Y ⊆ P := filter_subset ..
  have hb : Y.card * K ^ 2 ≤ (J * n) ^ 2 :=
    (Nat.mul_le_mul_right _ (card_le_card sub)).trans h.box_budget
  have hd : (∑ p ∈ Y, d p) * K ≤ J * n ^ 2 :=
    (Nat.mul_le_mul_right _ (sum_le_sum_of_subset sub)).trans h.pin_budget
  have bill : w * (∑ p ∈ Y, m p) ≤ 2 * (J + 1) ^ 2 * n ^ 2 := calc
    _ = ∑ p ∈ Y, w * m p := mul_sum ..
    _ ≤ ∑ p ∈ Y, (K ^ 2 + (J + 1) * (d p * K)) := sum_le_sum fun p hp =>
      h.bad_charge (sub hp) (mem_filter.mp hp).2
    _ = Y.card * K ^ 2 + (J + 1) * ((∑ p ∈ Y, d p) * K) := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul]; simp
    _ ≤ (J * n) ^ 2 + (J + 1) * (J * n ^ 2) := Nat.add_le_add hb (Nat.mul_le_mul_left _ hd)
    _ ≤ ((J + 1) * n) ^ 2 + (J + 1) * ((J + 1) * n ^ 2) := by gcongr <;> omega
    _ = _ := by ring
  have half : 2 * (∑ p ∈ Y, m p) ≤ s.card := by
    apply Nat.le_of_mul_le_mul_left (c := w) _ (by dsimp [w, weight]; positivity)
    calc
      _ = 2 * (w * ∑ p ∈ Y, m p) := by ring
      _ ≤ 2 * (2 * (J + 1) ^ 2 * (L * s.card)) :=
        Nat.mul_le_mul_left 2 (bill.trans (Nat.mul_le_mul_left _ h.dense))
      _ = (4 * L) * ((J + 1) ^ 2 * s.card) := by ring
      _ ≤ (4 * L + 1) * ((J + 1) ^ 2 * s.card) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = w * s.card := by simp only [w, weight, Nat.mul_assoc]
  have ht : (∑ p ∈ D.selected s K J L, m p) + (∑ p ∈ Y, m p) = s.card :=
    (sum_filter_add_sum_filter_not P (D.Good s K J L) m).trans (card_eq_sum_card_image D.key s).symm
  change s.card ≤ 2 * ∑ p ∈ D.selected s K J L, m p
  omega
theorem Bounds.many (h : D.Bounds s n K J L) : n ^ 2 ≤ 4 * L * K ^ 2 * (D.selected s K J L).card := by
  let X := D.selected s K J L
  have cap : ∑ p ∈ X, (D.σ s p).card ≤ X.card * (2 * K ^ 2) := by
    calc
      _ ≤ ∑ _p ∈ X, 2 * K ^ 2 := sum_le_sum fun _ hp => h.box_mass_le (mem_selected.mp hp).1
      _ = _ := by simp
  calc
    _ ≤ L * s.card := h.dense
    _ ≤ L * (2 * ∑ p ∈ X, (D.σ s p).card) := Nat.mul_le_mul_left _ h.retained
    _ ≤ L * (2 * (X.card * (2 * K ^ 2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)
    _ = _ := by change _ = 4 * L * K ^ 2 * X.card; ring
structure Certificate (D : Layout E A B C U V) (s : Finset E) (n K J L : ℕ) (X : Finset (U × V)) : Prop where
  occupied : X ⊆ D.occupied s
  pairwise_disjoint : (X : Set (U × V)).PairwiseDisjoint (D.σ s)
  roles_le : ∀ p ∈ X, D.roles (D.σ s p) ≤ R J L * K
  dense : ∀ p ∈ X, (R J L * K) ^ 2 ≤ M J L * (D.σ s p).card
  many : n ^ 2 ≤ 4 * L * K ^ 2 * X.card
  retained : s.card ≤ 2 * ∑ p ∈ X, (D.σ s p).card
  menu_width : ∀ W ∈ D.menu s, W.card ≤ K
  menu_budget : K * (D.menu s).card ≤ J * n
theorem Bounds.select (h : D.Bounds s n K J L) : D.Certificate s n K J L (D.selected s K J L) where
  occupied := filter_subset ..
  pairwise_disjoint := fun _ _ _ _ hne => disjoint_σ hne
  roles_le := fun _ hp => (mem_selected.mp hp).2.1
  dense := fun _ hp => (mem_selected.mp hp).2.2
  many := h.many
  retained := h.retained
  menu_width := by
    intro W hW
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hW
    exact h.a_width u hu
  menu_budget := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ card_image_le).trans h.a_names
theorem Bounds.exists_boxes (h : D.Bounds s n K J L) : ∃ X, D.Certificate s n K J L X :=
  ⟨_, h.select⟩
namespace Certificate
variable {X : Finset (U × V)} (H : D.Certificate s n K J L X)
include H
theorem role_cards (hp : p ∈ X) : ((D.σ s p).image D.a).card ≤ R J L * K ∧
    ((D.σ s p).image D.b).card ≤ R J L * K ∧ ((D.σ s p).image D.c).card ≤ R J L * K := by
  have hr := H.roles_le p hp
  unfold roles at hr
  omega
theorem list_mem (hp : p ∈ X) : D.aPart s p.1 ∈ D.menu s := part_mem_menu (H.occupied hp)
end Certificate
end Layout
end
end Erdos104.TwinBoxes
