import Submission.PortGreedy
import Submission.PortDRC

/-!
# Planting from high codegree inside one cell

Inside the cell we extract distinct even centers with many common qualifying
neighbors. The lines through just one center suffice to plant each old star:
every point of the common pool is incident to many of those lines.
-/

namespace E713.Ports

open Finset
open scoped Classical

universe u

/-- Retain the rows of relative degree at least `1 / (2*a)`, then use tuple
extraction with only equal pairs forbidden. All density bounds have their
denominators cleared. -/
private theorem cell_tuple (Y : Type*) {V : Type*} [Fintype Y] [Fintype V]
    (S : Finset V) (Q : V → V → Prop) (a : ℕ) (hy : 2 ≤ Fintype.card Y)
    (ha : 0 < a) (hs : 0 < S.card)
    (hd : S.card ^ 2 ≤ a * ((S ×ˢ S).filter (fun p => Q p.1 p.2)).card)
    (hdiag : 4 * (2 * a) ^ Fintype.card Y * (Fintype.card Y + 1) ^ 2 ≤ S.card) :
    ∃ (y : Y ↪ V) (P : Finset V),
      S.card ≤ (2 * a * (2 * (2 * a) ^ Fintype.card Y)) * P.card ∧
      ∀ x ∈ P, ∀ i, Q x (y i) := by
  let c := 2 * a
  let d (x : V) := (S.filter (Q x)).card
  let good (x : V) := S.card ≤ c * d x
  let rows := S.filter good
  have hcount : ((S ×ˢ S).filter (fun p => Q p.1 p.2)).card = ∑ x ∈ S, d x := by
    simp only [d, card_filter, sum_product]
  rw [hcount] at hd
  have hhi : ∑ x ∈ rows, c * d x ≤ rows.card * (c * S.card) :=
    rows.sum_le_card_nsmul _ _ (fun x _ => Nat.mul_le_mul_left c (card_filter_le _ _))
  have hlo : ∑ x ∈ S.filter (fun x => ¬ good x), c * d x ≤ S.card * S.card := calc
    _ ≤ (S.filter (fun x => ¬ good x)).card * S.card :=
      sum_le_card_nsmul _ _ _ (fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le)
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)
  have hsum := Nat.add_le_add hhi hlo
  rw [show rows = S.filter good from rfl, sum_filter_add_sum_filter_not, ← mul_sum] at hsum
  have hmany : S.card ≤ c * rows.card := by
    apply Nat.le_of_mul_le_mul_right _ hs
    change 2 * a * _ ≤ rows.card * (2 * a * S.card) + _ at hsum
    dsimp only [c]
    nlinarith only [hsum, hd]
  obtain ⟨y, _, _, hcommon⟩ := exists_port_tuple Y rows S Q Eq c hy hs
    (Nat.mul_pos (by decide) ha) (fun _ hx => (mem_filter.mp hx).2) (fun _ _ => rfl) (by
      calc
        _ ≤ _ * S.diag.card := Nat.mul_le_mul_left _ (card_le_card fun p hp =>
          mem_diag.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
        _ ≤ _ := by simpa only [diag_card, pow_two S.card] using Nat.mul_le_mul_right S.card hdiag)
  let P := rows.filter (fun x => ∀ i, Q x (y i))
  refine ⟨y, P, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  rw [Nat.mul_assoc (2 * a) (2 * (2 * a) ^ Fintype.card Y)]
  exact hmany.trans (Nat.mul_le_mul_left c hcommon)

/-- Write `s` for the cell size and `e` for the number of qualifying ordered
pairs. The cell is both dense enough for tuple extraction and large enough
that the degree cap is at most a fixed multiple of `s`. -/
private theorem cell_bounds (s e n D C B H : ℕ) (hlarge : B * H ^ 2 + 1 ≤ n)
    (hD : D ^ 2 ≤ C * n) (hsD : s ≤ D) (hn : n ≤ B * e) (he : e ≤ s ^ 2) :
    H < s ∧ s ^ 2 ≤ (C * B) * e ∧ D ≤ (C * B) * s := by
  have hde : D ^ 2 ≤ (C * B) * e := hD.trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C hn)
  refine ⟨?_, (Nat.pow_le_pow_left hsD 2).trans hde, ?_⟩
  · by_contra! h
    have := hn.trans (Nat.mul_le_mul_left B (he.trans (Nat.pow_le_pow_left h 2)))
    omega
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow]
    exact hde.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide) (C * B)) he)

/-- Each row has many incidences to the lines through `v`, even after removing
`F`. Double counting on just these lines forces one with enough neighbors to
survive removing `F` on the point side as well. -/
private theorem cell_star {V : Type*} [Fintype V] (R : V → V → Prop) (P : Finset V) (v : V)
    (q f t K : ℕ) (hP : 0 < P.card) (hscale : (lineNbr R v).card ≤ t * P.card)
    (hK : f + t * (q + f) < K) (hjoint : ∀ x ∈ P, K ≤ cdeg R x v)
    (hloop : ∀ x, ¬ R x x) (F : Finset V) (hF : F.card ≤ f) :
    ∃ l ∉ F, q ≤ (P.filter (fun x => x ∉ F ∧ x ≠ l ∧ R x l)).card := by
  let L := lineNbr R v \ F
  have hL : L.card ≤ t * P.card :=
    (card_le_card (show L ⊆ lineNbr R v from sdiff_subset)).trans hscale
  have hrow (x : V) (hx : x ∈ P) : t * (q + f) + 1 ≤ (L.bipartiteAbove R x).card := calc
    _ ≤ (joint R x v).card - F.card := by
      have hj : K ≤ (joint R x v).card := hjoint x hx
      omega
    _ ≤ (joint R x v \ F).card := le_card_sdiff ..
    _ ≤ _ := by
      apply card_le_card
      intro l hl
      obtain ⟨hj, hlf⟩ := mem_sdiff.mp hl
      obtain ⟨hxl, hvl⟩ := mem_joint.mp hj
      exact (mem_bipartiteAbove R).mpr ⟨mem_sdiff.mpr ⟨mem_lineNbr.mpr hvl, hlf⟩, hxl⟩
  obtain ⟨l, hl, hq⟩ : ∃ l ∈ L, q + f ≤ (P.bipartiteBelow R l).card := by
    by_contra hnone
    have hcount := card_mul_le_card_mul R hrow (n := q + f) (fun l hl =>
      (lt_of_not_ge (fun h => hnone ⟨l, hl, h⟩)).le)
    have hcap := hcount.trans (Nat.mul_le_mul_right _ hL)
    nlinarith only [hcap, hP]
  refine ⟨l, (mem_sdiff.mp hl).2, ?_⟩
  calc
    q ≤ (P.bipartiteBelow R l).card - F.card := by omega
    _ ≤ (P.bipartiteBelow R l \ F).card := le_card_sdiff ..
    _ ≤ _ := by
      apply card_le_card
      intro x hx
      obtain ⟨hx, hxf⟩ := mem_sdiff.mp hx
      obtain ⟨hxP, hxl⟩ := (mem_bipartiteBelow R).mp hx
      exact mem_filter.mpr ⟨hxP, hxf, fun he => hloop l (he ▸ hxl), hxl⟩

/-- A positive local density of ordered distinct pairs of sufficiently high
codegree in a single cell of size at most `D` forces a placement. -/
theorem local_plant {Y X A E : Type*} [Fintype Y] [Fintype X] [Fintype A] [Fintype E]
    (T : Layout Y X A E) (k C B : ℕ) (hy : 2 ≤ Fintype.card Y) (hc : 0 < C) (hb : 0 < B) :
    ∃ K N : ℕ, k ≤ K ∧ ∀ {V : Type u} [Fintype V] (R : V → V → Prop) (D : ℕ) (S : Finset V),
      N ≤ Fintype.card V → D ^ 2 ≤ C * Fintype.card V →
      (∀ x, (lineNbr R x).card ≤ D ∧ (pointNbr R x).card ≤ D) → (∀ x, ¬ R x x) →
      S.card ≤ D → Fintype.card V ≤ B * ((S ×ˢ S).filter
        (fun p => p.1 ≠ p.2 ∧ K ≤ cdeg R p.1 p.2)).card → Nonempty (Placement T k R) := by
  let m := Fintype.card Y
  let q := Fintype.card X
  let f := Fintype.card (Label Y X A E k)
  let a := C * B
  let c := 2 * a
  let H := 4 * c ^ m * (m + 1) ^ 2
  -- `b` bounds the ratio of the cell size to the common pool size;
  -- `t` then bounds the ratio of `D` to the common pool size.
  let b := c * (2 * c ^ m)
  let t := a * b
  let K := k + f + t * (q + f) + 1
  refine ⟨K, B * H ^ 2 + 1, by dsimp only [K]; omega, ?_⟩
  intro V _ R D S hlarge hD hdeg hloop hsD hqual
  let Q (x z : V) := x ≠ z ∧ K ≤ cdeg R x z
  let pairs := (S ×ˢ S).filter (fun p => Q p.1 p.2)
  have hn : Fintype.card V ≤ B * pairs.card := by convert! hqual
  have he : pairs.card ≤ S.card ^ 2 := calc
    _ ≤ (S ×ˢ S).card := card_filter_le _ _
    _ = _ := by rw [card_product, pow_two]
  obtain ⟨hS, hdense, hDcell⟩ := cell_bounds S.card pairs.card (Fintype.card V) D C B H
    hlarge hD hsD hn he
  have hs : 0 < S.card := (Nat.zero_le H).trans_lt hS
  obtain ⟨y, P, hsize, hcommon⟩ := cell_tuple Y S Q a hy (Nat.mul_pos hc hb) hs
    (by convert! hdense) hS.le
  change S.card ≤ b * P.card at hsize
  have ht : D ≤ t * P.card := hDcell.trans (by
    change a * S.card ≤ (a * b) * P.card
    rw [Nat.mul_assoc a b P.card]; exact Nat.mul_le_mul_left a hsize)
  have hP : 0 < P.card := Nat.pos_of_mul_pos_left (hs.trans_le hsize)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
  have hf : f ≤ K := by dsimp only [K]; omega
  obtain ⟨p, _, _⟩ := exists_placement_local T k R y P
    (fun x hx e => hf.trans ((hcommon x hx (T.even e)).2))
    (cell_star R P (y i) q f t K hP ((hdeg (y i)).1.trans ht)
      (by dsimp only [K]; omega) (fun x hx => (hcommon x hx i).2) hloop)
  exact ⟨p⟩

end E713.Ports
