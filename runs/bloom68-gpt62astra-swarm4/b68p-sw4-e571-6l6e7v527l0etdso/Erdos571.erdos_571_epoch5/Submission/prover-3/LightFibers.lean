import Submission.Routes

/-! # Endpoint averaging and multiplicities of light routes -/

namespace Erdos571.LightFib

open Finset Function Erdos571.Routes

variable {V : Type*} {l : ℕ} {G : SimpleGraph V}

/-- The first branch vertex, immediately after the left anchor. -/
def lp (p : Route V (l + 3)) : V := p ⟨1, by omega⟩

/-- The second branch vertex, immediately before the right anchor. -/
def rp (p : Route V (l + 3)) : V := p ⟨l + 2, by omega⟩

/-- The `i`th vertex strictly between the two branch vertices. -/
def wp (p : Route V (l + 3)) (i : Fin l) : V := p ⟨i.val + 2, by have := i.isLt; omega⟩

/-- Some ordered pair of anchors supports at least the average number of routes. -/
theorem exists_anchors [Fintype V] [Nonempty V] {j : ℕ} (T : Finset (Route V j)) :
    ∃ x y : V, T.card ≤ Fintype.card V * Fintype.card V * (fiber T x y).card := by
  classical
  obtain ⟨⟨x, y⟩, _, hmax⟩ := (univ : Finset (V × V)).exists_max_image
    (fun a => (fiber T a.1 a.2).card) univ_nonempty
  refine ⟨x, y, ?_⟩
  have h := card_le_mul_card_image_of_maps_to (s := T) (t := univ)
    (f := fun p : Route V j => (first p, last p)) (fun _ _ => mem_univ _)
    (fiber T x y).card (by
      rintro ⟨u, v⟩ huv
      simpa only [fiber, Prod.mk.injEq] using hmax (u, v) huv)
  simpa only [card_univ, Fintype.card_prod, Nat.mul_comm (fiber T x y).card] using h

/-- For a positive number of valid routes, the averaging pair must have distinct anchors. -/
theorem exists_distinct_anchors [Fintype V] {T : Finset (Route V (l + 3))}
    (hvalid : ∀ p ∈ T, Valid G p) (hpos : 0 < T.card) :
    ∃ x y : V, x ≠ y ∧ T.card ≤ Fintype.card V * Fintype.card V * (fiber T x y).card := by
  obtain ⟨a, _⟩ := card_pos.mp hpos
  let _ : Nonempty V := ⟨first a⟩
  obtain ⟨x, y, h⟩ := exists_anchors T
  have hf : 0 < (fiber T x y).card := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf, Nat.mul_zero] at h
    omega
  obtain ⟨p, hp⟩ := card_pos.mp hf
  obtain ⟨hpT, hx, hy⟩ := (mem_fiber ..).mp hp
  refine ⟨x, y, ?_, h⟩
  intro hxy
  have hidx := congrArg Fin.val ((hvalid p hpT).1 (hx.trans (hxy.trans hy.symm)))
  change 0 = l + 3 at hidx
  omega

section Labels

variable {p : Route V (l + 3)}

theorem first_adj_lp (hp : Valid G p) : G.Adj (first p) (lp p) := hp.2 0

theorem rp_adj_last (hp : Valid G p) : G.Adj (rp p) (last p) := hp.2 (Fin.last (l + 2))

theorem lp_ne_rp (hp : Valid G p) : lp p ≠ rp p := by
  intro e
  have h := congrArg Fin.val (hp.1 e)
  change 1 = l + 2 at h
  omega

theorem wp_ne_lp (hp : Valid G p) (i : Fin l) : wp p i ≠ lp p := by
  intro e
  have h := congrArg Fin.val (hp.1 e)
  change i.val + 2 = 1 at h
  omega

theorem wp_ne_rp (hp : Valid G p) (i : Fin l) : wp p i ≠ rp p := by
  intro e
  have h := congrArg Fin.val (hp.1 e)
  change i.val + 2 = l + 2 at h
  have := i.isLt
  omega

theorem wp_injective (hp : Valid G p) : Injective (wp p) := by
  intro i j e
  have h := congrArg Fin.val (hp.1 e)
  change i.val + 2 = j.val + 2 at h
  exact Fin.ext (by omega)

end Labels

/-- Equality of segments determines the original route throughout their closed interval. -/
private theorem eq_at_of_seg_eq {j o d : ℕ} {h : o + d ≤ j} {p q : Route V j}
    (he : seg p o d h = seg q o d h) (t : Fin (j + 1)) (ho : o ≤ t.val) (hd : t.val ≤ o + d) :
    p t = q t := by
  have ht : o + (t.val - o) = t.val := by omega
  simpa only [seg_apply, ht] using congrFun he (⟨t.val - o, by omega⟩ : Fin (d + 1))

private lemma last_seg {j : ℕ} (p : Route V j) (o d : ℕ) (h : o + d ≤ j) :
    last (seg p o d h) = p ⟨o + d, by omega⟩ := rfl

section Multiplicity

variable [DecidableEq V] {T : Finset (Route V (l + 3))}
    {F : (i : ℕ) → Finset (Route V i)} {B : ℕ}

/-- Once the anchors are fixed, a route is determined by its central segment.
This segment belongs to the bounded length-`l+1` fiber from `u` to `v`. -/
theorem card_filter_lp_rp
    (hval : ∀ p ∈ T, Valid G p ∧ Light F (l + 1) p)
    (hbound : ∀ i, 1 ≤ i → i ≤ l + 1 → Bounded (F i) B) (x y u v : V) :
    ((fiber T x y).filter fun p => lp p = u ∧ rp p = v).card ≤ B := by
  calc
    _ ≤ (fiber (F (l + 1)) u v).card := by
      apply card_le_card_of_injOn (fun p : Route V (l + 3) => seg p 1 (l + 1) (by omega))
      · intro p hp
        obtain ⟨ha, hu, hv⟩ := mem_filter.mp hp
        have hT := ((mem_fiber ..).mp ha).1
        refine (mem_fiber ..).mpr ⟨(hval p hT).2 _ (by omega) le_rfl 1 _, hu, ?_⟩
        simpa only [last_seg, show 1 + (l + 1) = l + 2 by omega, rp] using hv
      · intro p hp q hq he
        have ep := ((mem_fiber ..).mp (mem_filter.mp hp).1).2
        have eq := ((mem_fiber ..).mp (mem_filter.mp hq).1).2
        funext t
        by_cases h0 : t.val = 0
        · rw [show t = 0 from Fin.ext h0]
          exact ep.1.trans eq.1.symm
        by_cases hj : t.val = l + 3
        · rw [show t = Fin.last (l + 3) from Fin.ext hj]
          exact ep.2.trans eq.2.symm
        exact eq_at_of_seg_eq he t (by omega) (by have := t.isLt; omega)
    _ ≤ B := hbound _ (by omega) le_rfl u v

/-- Cut at the prescribed interior vertex. Both pieces are light, have lengths at most
`l+1`, and together determine the whole route. -/
theorem card_filter_wp
    (hval : ∀ p ∈ T, Valid G p ∧ Light F (l + 1) p)
    (hbound : ∀ i, 1 ≤ i → i ≤ l + 1 → Bounded (F i) B) (x y : V) (i : Fin l) (z : V) :
    ((fiber T x y).filter fun p => wp p i = z).card ≤ B ^ 2 := by
  let a := i.val + 2
  let b := l + 1 - i.val
  have hi := i.isLt
  have ha : 1 ≤ a ∧ a ≤ l + 1 := by dsimp [a]; omega
  have hb : 1 ≤ b ∧ b ≤ l + 1 := by dsimp [b]; omega
  have hab : a + b = l + 3 := by dsimp [a, b]; omega
  let leftSeg (p : Route V (l + 3)) := seg p 0 a (by omega)
  let rightSeg (p : Route V (l + 3)) := seg p a b hab.le
  calc
    _ ≤ (fiber (F a) x z ×ˢ fiber (F b) z y).card := by
      apply card_le_card_of_injOn (fun p => (leftSeg p, rightSeg p))
      · intro p hp
        obtain ⟨hxy, hz⟩ := mem_filter.mp hp
        obtain ⟨hT, hx, hy⟩ := (mem_fiber ..).mp hxy
        have hlight := (hval p hT).2
        refine mem_product.mpr ⟨(mem_fiber ..).mpr ⟨hlight _ ha.1 ha.2 0 (by omega), hx, ?_⟩,
          (mem_fiber ..).mpr ⟨hlight _ hb.1 hb.2 a hab.le, hz, ?_⟩⟩
        · simpa only [leftSeg, last_seg, Nat.zero_add, a, wp] using hz
        · simpa only [rightSeg, last, seg, Fin.last, hab] using hy
      · intro p _ q _ he
        have hl : leftSeg p = leftSeg q := congrArg Prod.fst he
        have hr : rightSeg p = rightSeg q := congrArg Prod.snd he
        funext t
        by_cases ht : t.val ≤ a
        · exact eq_at_of_seg_eq hl t (by omega) (by omega)
        · exact eq_at_of_seg_eq hr t (by omega) (by have := t.isLt; omega)
    _ ≤ B ^ 2 := by
      rw [card_product, sq]
      exact Nat.mul_le_mul (hbound _ ha.1 ha.2 x z) (hbound _ hb.1 hb.2 z y)

end Multiplicity

end Erdos571.LightFib
