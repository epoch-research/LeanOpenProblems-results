import Submission.RankCurve20

/-! # Sparse and rich hits in a rank grid

A point is named by a box and a local slot. In a box with at least three hits
of a word, record three distinct local slots. At a fixed queried point, these
slots recover the three actual hits, hence the word. This charges the rich
part to (query point, three slots), without counting all triples of queries
in the full grid.
-/

noncomputable section
namespace Erdos104.VerticalLine20
open Finset

/-- The finite uniqueness hypothesis for rich cells. -/
def ThreeDetermine {Ω P : Type*} (W : Finset Ω) (H : Ω → Finset P) : Prop :=
  ∀ w ∈ W, ∀ v ∈ W, ∀ a b c : P, a ≠ b → a ≠ c → b ≠ c →
    a ∈ H w → b ∈ H w → c ∈ H w → a ∈ H v → b ∈ H v → c ∈ H v → w = v

section Abstract
variable {Ω P B L : Type*} [Fintype P] [Fintype L] [DecidableEq B]

omit [Fintype P] in
open Classical in
private lemma rich_card {W : Finset Ω} {H : Ω → Finset P} {box : P → B} {slot : P → L}
    (hslot : ∀ a b, box a = box b → slot a = slot b → a = b)
    (hthree : ThreeDetermine W H) (p : P) :
    (W.filter fun w => p ∈ H w ∧ 2 < ((H w).filter fun q => box q = box p).card).card ≤
      Fintype.card L ^ 3 := by
  let cell (w : Ω) := (H w).filter fun q => box q = box p
  let R := W.filter fun w => p ∈ H w ∧ 2 < (cell w).card
  have witness (w : R) := two_lt_card_iff.mp (mem_filter.mp w.property).2.2
  choose a b c ha hb hc hab hac hbc using witness
  let code (w : R) := (slot (a w), slot (b w), slot (c w))
  have hinj : Function.Injective code := by
    intro w v he
    obtain ⟨e₁,e₂,e₃⟩ : slot (a w) = slot (a v) ∧ slot (b w) = slot (b v) ∧ slot (c w) = slot (c v) :=
      Prod.ext_iff.mp he |>.imp_right Prod.ext_iff.mp
    have identify {x y : P} (hx : x ∈ cell w) (hy : y ∈ cell v) (e : slot x = slot y) : x = y :=
      hslot _ _ ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
    apply Subtype.ext
    exact hthree _ (mem_filter.mp w.property).1 _ (mem_filter.mp v.property).1 _ _ _
      (hab w) (hac w) (hbc w) (mem_filter.mp (ha w)).1 (mem_filter.mp (hb w)).1 (mem_filter.mp (hc w)).1
      (identify (ha w) (ha v) e₁ ▸ (mem_filter.mp (ha v)).1)
      (identify (hb w) (hb v) e₂ ▸ (mem_filter.mp (hb v)).1)
      (identify (hc w) (hc v) e₃ ▸ (mem_filter.mp (hc v)).1)
  change R.card ≤ _
  simpa [pow_succ, mul_assoc] using Fintype.card_le_of_injective code hinj

/-- A finite sparse and rich cell count. `V` bounds the number of occupied boxes
*per word*, not the total number of grid boxes. -/
theorem grid_count (W : Finset Ω) (H : Ω → Finset P) (box : P → B) (slot : P → L)
    (hslot : ∀ a b, box a = box b → slot a = slot b → a = b)
    {V : ℕ} (hocc : ∀ w ∈ W, ((H w).image box).card ≤ V) (hthree : ThreeDetermine W H) :
    ∑ w ∈ W, (H w).card ≤ W.card * (2*V) + Fintype.card P * Fintype.card L ^ 3 := by
  classical
  let cell (w : Ω) (j : B) := (H w).filter fun q => box q = j
  let small (w : Ω) := (H w).filter fun p => (cell w (box p)).card ≤ 2
  let large (w : Ω) := (H w).filter fun p => 2 < (cell w (box p)).card
  have hsmall (w) (hw : w ∈ W) : (small w).card ≤ 2*V := by
    apply (card_le_mul_card_image_of_maps_to (f := box) (t := (H w).image box)
      (fun p hp => mem_image_of_mem _ (mem_filter.mp hp).1) 2 ?_).trans (Nat.mul_le_mul_left _ (hocc w hw))
    intro j _
    let F := (small w).filter fun p => box p = j
    change F.card ≤ 2
    rcases F.eq_empty_or_nonempty with hf | ⟨p,hp⟩
    · simp [hf]
    have hj := (mem_filter.mp hp).2
    have h := (mem_filter.mp (mem_filter.mp hp).1).2
    change (cell w (box p)).card ≤ 2 at h
    rw [hj] at h
    exact (card_le_card (t := cell w j) (fun q hq => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)).trans h
  have hlarge : ∑ w ∈ W, (large w).card ≤ Fintype.card P * Fintype.card L ^ 3 := by
    let R (w : Ω) (p : P) := p ∈ H w ∧ 2 < (cell w (box p)).card
    have hrow (w : Ω) : (univ.bipartiteAbove R w) = large w := by ext p; simp [large,R]
    have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := univ) R
    simp_rw [hrow] at he
    rw [he]
    exact (univ.sum_le_card_nsmul _ _ (fun p _ => rich_card hslot hthree p)).trans_eq (by simp)
  have split (w : Ω) : (H w).card = (small w).card + (large w).card := by
    simpa [small, large] using (card_filter_add_card_filter_not (s := H w)
      (fun p => (cell w (box p)).card ≤ 2)).symm
  simp_rw [split, sum_add_distrib]
  exact Nat.add_le_add (W.sum_le_card_nsmul _ _ hsmall) hlarge

end Abstract

/-- In each rank box, a point has a local name consisting of its two residues. -/
def rankSlot {m n k : ℕ} (hk : 0 < k) (p : Fin m × Fin n) : Fin k × Fin k :=
  (⟨p.1.val % k, Nat.mod_lt _ hk⟩, ⟨p.2.val % k, Nat.mod_lt _ hk⟩)

theorem eq_of_rankBox_slot {m n k : ℕ} (hk : 0 < k) (p q : Fin m × Fin n)
    (hb : RankCurve20.rankBox k k p = RankCurve20.rankBox k k q) (hs : rankSlot hk p = rankSlot hk q) :
    p = q := by
  have ident {i j : ℕ} (h : i/k=j/k) (e : i%k=j%k) : i = j := by
    have hi := Nat.div_add_mod i k
    rw [h,e,Nat.div_add_mod] at hi; exact hi.symm
  exact Prod.ext (Fin.ext (ident (congrArg Prod.fst hb) (congrArg (fun x => x.1.val) hs)))
    (Fin.ext (ident (congrArg Prod.snd hb) (congrArg (fun x => x.2.val) hs)))

end Erdos104.VerticalLine20
