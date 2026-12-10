import Submission.E713.PPNOverlap
import Submission.E713.PPNTuran

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Incidence counting in marked books. We include the diagonal in the row
pairs we charge, which only makes the upper bound stronger. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PPN
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s : ℕ} {B : Finset (Book V)}

def owners (B : Finset (Book V)) (z y : V) := (atRow B z).filter fun a ↦ y ∈ a.rows
abbrev freq (B : Finset (Book V)) (z y : V) := (owners B z y).card

def heavyRows (B : Finset (Book V)) (L : ℕ) (z : V) := univ.filter fun y ↦ L < freq B z y

def badPairs (B : Finset (Book V)) (L : ℕ) (a : Book V) :=
  (a.rows ×ˢ a.rows).filter fun p ↦ L < freq B p.1 p.2

/-- At a fixed row, charge the second moment of high multiplicities to small
intersections. Each ordered pair of books receives at most 1000 charges. -/
theorem overlap_moment (P : Packing G s B) (free : J.Free G) (z : V) :
    ∑ y ∈ univ.filter (fun y ↦ 256 ≤ freq B z y), (freq B z y)^2 ≤ 254000 * (atRow B z).card ^ 2 := by
  let R := atRow B z
  let T := R ×ˢ R
  let Y := univ.filter fun y ↦ 256 ≤ freq B z y
  let hit (y : V) (p : Book V × Book V) := y ∈ p.1.rows ∩ p.2.rows ∧ (p.1.rows ∩ p.2.rows).card < 1000
  have lower (y : V) (hy : y ∈ Y) : (freq B z y)^2 ≤ 254 * (T.bipartiteAbove hit y).card := by
    let S := owners B z y
    have sub : S ⊆ R := filter_subset ..
    apply missing_pairs S (overlap S) (overlap_free P free sub) _ _ (mem_filter.mp hy).2
    intro a b hn ha
    have hsmall : (a.val.rows ∩ b.val.rows).card < 1000 := lt_of_not_ge fun hh ↦ ha ⟨hn,hh⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub a.property,sub b.property⟩,
      mem_inter.mpr ⟨(mem_filter.mp a.property).2,(mem_filter.mp b.property).2⟩,hsmall⟩
  have upper (p : Book V × Book V) : (Y.bipartiteBelow hit p).card ≤ 1000 := by
    by_cases h : (p.1.rows ∩ p.2.rows).card < 1000
    · exact (card_le_card (t := p.1.rows ∩ p.2.rows) (fun _ hy ↦ ((mem_filter.mp hy).2 : hit _ p).1)).trans h.le
    · suffices Y.bipartiteBelow hit p = ∅ by simp [this]
      exact eq_empty_iff_forall_notMem.mpr fun _ hy ↦ h ((mem_filter.mp hy).2 : hit _ p).2
  calc
    _ ≤ ∑ y ∈ Y, 254 * (T.bipartiteAbove hit y).card := sum_le_sum lower
    _ = 254 * ∑ p ∈ T, (Y.bipartiteBelow hit p).card := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ 254 * ∑ _ ∈ T, 1000 := Nat.mul_le_mul_left _ (sum_le_sum fun p _ ↦ upper p)
    _ = _ := by simp [T,R,sq]; ring

theorem heavy_row (P : Packing G s B) (free : J.Free G) {L : ℕ} (hL : 256 ≤ L) (z : V) :
    L * ∑ y ∈ heavyRows B L z, freq B z y ≤ 254000 * (atRow B z).card ^ 2 := by
  calc
    _ = ∑ y ∈ heavyRows B L z, L * freq B z y := mul_sum ..
    _ ≤ ∑ y ∈ heavyRows B L z, (freq B z y)^2 := by
      apply sum_le_sum; intro y hy
      rw [sq]; exact Nat.mul_le_mul_right _ (mem_filter.mp hy).2.le
    _ ≤ ∑ y ∈ univ.filter (fun y ↦ 256 ≤ freq B z y), (freq B z y)^2 :=
      sum_le_sum_of_subset (fun _ hy ↦ mem_filter.mpr ⟨mem_univ _,hL.trans (mem_filter.mp hy).2.le⟩)
    _ ≤ _ := overlap_moment P free z

private lemma bad_sum (B : Finset (Book V)) (L : ℕ) :
    ∑ a ∈ B, (badPairs B L a).card = ∑ z, ∑ y ∈ heavyRows B L z, freq B z y := by
  let hit (a : Book V) (p : V × V) := p.1 ∈ a.rows ∧ p.2 ∈ a.rows ∧ L < freq B p.1 p.2
  have above (a : Book V) : univ.bipartiteAbove hit a = badPairs B L a := by
    ext p; simp [bipartiteAbove,badPairs,hit,and_assoc]
  have below (p : V × V) : (B.bipartiteBelow hit p).card = if L < freq B p.1 p.2 then freq B p.1 p.2 else 0 := by
    by_cases h : L < freq B p.1 p.2
    · rw [if_pos h]; congr 1; ext b; simp [bipartiteBelow,owners,atRow,hit,h,and_assoc]
    · simp [bipartiteBelow,hit,h]
  simp_rw [← above, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hit, below]
  rw [Fintype.sum_prod_type]
  simp [heavyRows,sum_filter]

private lemma row_sum (P : Packing G s B) : ∑ z, (atRow B z).card = B.card * s := by
  let hit (z : V) (a : Book V) := z ∈ a.rows
  have above (z : V) : atRow B z = B.bipartiteAbove hit z := rfl
  have below (a : Book V) : univ.bipartiteBelow hit a = a.rows := by ext; simp [bipartiteBelow,hit]
  simp_rw [above,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hit,below]
  exact sum_const_nat fun a ha ↦ (P.valid a ha).size

/-- The global estimate keeps the actual first moment `B.card * s`, rather
than using the much weaker bound `n * Dmax G` for that moment. -/
theorem heavy_bound (P : Packing G s B) (free : J.Free G) {L : ℕ} (hL : 256 ≤ L) :
    L * ∑ a ∈ B, (badPairs B L a).card ≤ 254000 * Dmax G * (B.card * s) := by
  rw [bad_sum, mul_sum, ← row_sum P, mul_sum]
  apply sum_le_sum; intro z _
  exact (heavy_row P free hL z).trans (by rw [sq,mul_assoc]; gcongr; exact P.row_bound z)

end Erdos713Partial.Prism.PPN
