import Submission.E713.PPNHeavy
import Submission.E713.PFLPacking

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Pack wedges on the complete set of marked pairs in each book. Since the
three pairs of every selected wedge are reserved, discarding all wedges with
a heavy pair costs at most one wedge per heavy ordered-pair occurrence. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PPN
open PFL (Triple Wedge Packed)
variable {V : Type} [Fintype V]

private theorem pack_full (a : Book V) : ∃ W, Packed a.rows.offDiag W ∧
    a.rows.offDiag.card - a.rows.card ≤ 12 * W.card := by
  apply PFL.exists_packing a.rows a.rows.offDiag (Subset.rfl)
  intro x y h
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h
  exact mem_offDiag.mpr ⟨hy,hx,hne.symm⟩

def family (a : Book V) := (pack_full a).choose
lemma packed (a : Book V) : Packed a.rows.offDiag (family a) := (pack_full a).choose_spec.1

def Light (B : Finset (Book V)) (L : ℕ) (t : Triple V) : Prop := ∀ p ∈ t.foot, freq B p.1 p.2 ≤ L

def good (B : Finset (Book V)) (L : ℕ) (a : Book V) := (family a).filter (Light B L)

private theorem local_count (B : Finset (Book V)) (L : ℕ) (a : Book V) (h : 4 ≤ a.rows.card) :
    a.rows.card^2 ≤ 24 * ((good B L a).card + (badPairs B L a).card) := by
  let bad := (family a).filter fun t ↦ ¬ Light B L t
  have hbad : bad.card ≤ (badPairs B L a).card := by
    apply card_le_card_of_forall_subsingleton (fun (t : Triple V) p ↦ p ∈ t.foot)
    · intro t ht
      obtain ⟨ht,hn⟩ := mem_filter.mp ht
      change ¬ ∀ p ∈ t.foot, freq B p.1 p.2 ≤ L at hn
      push Not at hn
      obtain ⟨p,hp,he⟩ := hn
      have sub := ((packed a).wedge t ht).points_subset (Subset.rfl)
      obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hp
      exact ⟨p,mem_filter.mpr ⟨mem_product.mpr ⟨sub hu,sub hv⟩,he⟩,hp⟩
    · intro p _ t ht u hu
      obtain ⟨ht,hpt⟩ := ht
      obtain ⟨hu,hpu⟩ := hu
      exact (packed a).sep.elim (mem_filter.mp ht).1 (mem_filter.mp hu).1 (not_disjoint_iff.mpr ⟨p,hpt,hpu⟩)
  have split : (good B L a).card + bad.card = (family a).card := card_filter_add_card_filter_not _
  have hall := (pack_full a).choose_spec.2
  change a.rows.offDiag.card - a.rows.card ≤ 12 * (family a).card at hall
  rw [offDiag_card] at hall
  have hlo : 4*a.rows.card ≤ a.rows.card*a.rows.card := Nat.mul_le_mul_right _ h
  rw [sq]; omega

def rawSet (B : Finset (Book V)) (L : ℕ) :=
  (univ : Finset (Book V × Triple V)).filter fun i ↦ i.1 ∈ B ∧ i.2 ∈ good B L i.1
abbrev Raw (B : Finset (Book V)) (L : ℕ) := ↥(rawSet B L)

lemma mem_rawSet (B : Finset (Book V)) (L : ℕ) (i : Book V × Triple V) :
    i ∈ rawSet B L ↔ i.1 ∈ B ∧ i.2 ∈ good B L i.1 := by simp [rawSet]

/-- A single bound on the total number of discarded occurrences is enough;
there is no need to pass to a new regular subfamily of books. -/
theorem raw_lower {G : SimpleGraph V} {s : ℕ} {B : Finset (Book V)} (P : Packing G s B)
    (free : J.Free G) (hs : 4 ≤ s) {d : ℕ} (hd : 0 < d) (hD : Dmax G ≤ d*s) :
    B.card * s^2 ≤ 48 * Nat.card (Raw B (254000000*d)) := by
  let L := 254000000*d
  let bad := ∑ a ∈ B, (badPairs B L a).card
  have hh := heavy_bound P free (show 256 ≤ L by dsimp [L]; omega)
  have small : 1000 * bad ≤ B.card * s^2 := by
    apply Nat.le_of_mul_le_mul_left (c := 254000*d) _ (by positivity)
    calc
      _ = L * bad := by dsimp only [L]; ring
      _ ≤ 254000 * Dmax G * (B.card*s) := hh
      _ ≤ 254000 * (d*s) * (B.card*s) := by gcongr
      _ = _ := by ring
  have numRaw : Nat.card (Raw B L) = ∑ a ∈ B, (good B L a).card := by
    simpa [Nat.card_eq_fintype_card,Raw] using
      sum_finset_product (rawSet B L) B (good B L) (mem_rawSet B L) (f := fun _ ↦ (1:ℕ))
  have total : B.card*s^2 ≤ 24 * (Nat.card (Raw B L) + bad) := calc
    _ = ∑ _ ∈ B, s^2 := by simp
    _ ≤ ∑ a ∈ B, 24*((good B L a).card + (badPairs B L a).card) := by
      apply sum_le_sum; intro a ha; rw [← (P.valid a ha).size] at hs ⊢
      exact local_count B L a hs
    _ = _ := by rw [← mul_sum,sum_add_distrib,← numRaw]
  change B.card*s^2 ≤ 48*Nat.card (Raw B L); omega

namespace Raw
variable {B : Finset (Book V)} {L : ℕ} (i : Raw B L)
abbrev book := i.val.1
abbrev t := i.val.2
lemma member : i.book ∈ B := ((mem_rawSet ..).mp i.property).1
lemma chosen : i.t ∈ family i.book := (mem_filter.mp ((mem_rawSet ..).mp i.property).2).1
lemma light : Light B L i.t := (mem_filter.mp ((mem_rawSet ..).mp i.property).2).2
lemma wedge : Wedge i.book.rows.offDiag i.t := (packed i.book).wedge _ i.chosen
lemma marks : i.t.points ⊆ i.book.rows := i.wedge.points_subset Subset.rfl
lemma xz_ne : i.t.x ≠ i.t.z := (mem_offDiag.mp i.wedge.xz).2.2
lemma yz_ne : i.t.y ≠ i.t.z := (mem_offDiag.mp i.wedge.yz).2.2
lemma xy_mem : (i.t.x,i.t.y) ∈ i.t.foot := mem_offDiag.mpr ⟨by simp [Triple.points],by simp [Triple.points],i.wedge.ne⟩
lemma xz_mem : (i.t.x,i.t.z) ∈ i.t.foot := mem_offDiag.mpr ⟨by simp [Triple.points],by simp [Triple.points],i.xz_ne⟩
lemma yz_mem : (i.t.y,i.t.z) ∈ i.t.foot := mem_offDiag.mpr ⟨by simp [Triple.points],by simp [Triple.points],i.yz_ne⟩

lemma eq_of_pair {i j : Raw B L} (hb : i.book = j.book) {p : V × V}
    (hi : p ∈ i.t.foot) (hj : p ∈ j.t.foot) : i = j := by
  apply Subtype.ext; apply Prod.ext hb
  have ht : j.t ∈ family i.book := hb ▸ j.chosen
  exact (packed i.book).sep.elim i.chosen ht (not_disjoint_iff.mpr ⟨p,hi,hj⟩)

end Raw
end Erdos713Partial.Prism.PPN
