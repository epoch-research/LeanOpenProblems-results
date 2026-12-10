import Submission.Existence.Main.CapCup
import Submission.Existence.CupChain
import Submission.Existence.ConvexCup

/-! # A finite upper bound in the happy-ending theorem

Adapted from prover-2's shared existence proof.
-/
open scoped EuclideanGeometry List
open EuclideanGeometry
namespace Erdos107.Existence

section Lists
variable {α β : Type*}

theorem chain3'_map_iff (r : β → β → β → Prop) (f : α → β) (l : List α) :
    (l.map f).Chain3' r ↔ l.Chain3' (fun a b c => r (f a) (f b) (f c)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c l =>
        simpa only [List.map_cons, List.chain3'_cons] using and_congr_right' ih

theorem chain3'_mono_of_isChain {r : α → α → Prop} {s t : α → α → α → Prop}
    {l : List α} (hx : l.IsChain r) (hc : l.Chain3' s)
    (h : ∀ a b c, r a b → r b c → s a b c → t a b c) : l.Chain3' t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c l =>
        exact List.chain3'_cons.mpr ⟨h a b c hx.rel hx.tail.rel
          (List.chain3'_cons.mp hc).1, ih hx.tail hc.tail⟩

theorem orient_pos_of_mapped_cupChain_get {l : List α} (f : α → ℝ²)
    (hx : l.IsChain (fun a b => f a 0 < f b 0))
    (hc : l.Chain3' (fun a b c => 0 < orient (f a) (f b) (f c)))
    {i j k : Fin l.length} (hij : i < j) (hjk : j < k) :
    0 < orient (f (l.get i)) (f (l.get j)) (f (l.get k)) := by
  have hx' : (l.map f).IsChain (fun a b => a 0 < b 0) :=
    (List.isChain_map f).mpr hx
  have hc' : (l.map f).Chain3' (fun a b c => 0 < orient a b c) :=
    (chain3'_map_iff _ f l).mpr hc
  have hidx : [i, j, k].Pairwise (· < ·) := by simp [hij, hjk, lt_trans hij hjk]
  have hsub : [l.get i, l.get j, l.get k] <+ l := by
    simpa only [List.map_cons, List.map_nil, Fin.getElem_fin, List.get_eq_getElem] using
      List.map_getElem_sublist hidx
  exact orient_pos_of_cupChain_sublist hx' hc' (by simpa using hsub.map f)
end Lists

def reflectY (p : ℝ²) : ℝ² := WithLp.toLp 2 ![p 0, -p 1]
@[simp] theorem reflectY_zero (p : ℝ²) : reflectY p 0 = p 0 := rfl
@[simp] theorem reflectY_one (p : ℝ²) : reflectY p 1 = -p 1 := rfl
@[simp] theorem orient_reflectY (a b c : ℝ²) :
    orient (reflectY a) (reflectY b) (reflectY c) = -orient a b c := by
  dsimp [orient, reflectY]
  ring

theorem hasConvexNGon_of_sequence {n : ℕ} {S : Set ℝ²} (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hS : Set.range p ⊆ S)
    (hc : ConvexIndep (Set.range p)) : HasConvexNGon n S := by
  classical
  refine ⟨Finset.univ.image p, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hS
  · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hc

/-- The classical cup-cap upper bound for the happy-ending problem. -/
theorem hasConvexNGon_of_card_gt_choose {n : ℕ} (hn : 2 ≤ n) (pts : Finset ℝ²)
    (hnt : NonTrilinear (pts : Set ℝ²))
    (hcard : Nat.choose ((n - 2) + (n - 2)) (n - 2) < pts.card) :
    HasConvexNGon n (pts : Set ℝ²) := by
  classical
  obtain ⟨t, ht⟩ := exists_shearX_injective pts
  let : LinearOrder pts := LinearOrder.lift' (fun p : pts => shearX t p) ht
  let C : Config pts := {
    Cup3 := fun a b c => 0 < orient a b c
    DecidableCup3 := fun _ _ _ => Classical.propDecidable _ }
  have hn' : (n - 2) + 2 = n := Nat.sub_add_cancel hn
  have finish : ∀ l : List pts, l.length = n → l.IsChain (· < ·) →
      ((∀ i j k : Fin l.length, i < j → j < k →
        0 < orient (l.get i) (l.get j) (l.get k)) ∨
       (∀ i j k : Fin l.length, i < j → j < k →
        orient (l.get i) (l.get j) (l.get k) < 0)) →
      HasConvexNGon n (pts : Set ℝ²) := by
    intro l hlen hsorted hsign
    let p : Fin l.length → ℝ² := fun i => l.get i
    have hp : Function.Injective p :=
      Subtype.val_injective.comp (List.nodup_iff_injective_get.mp hsorted.pairwise.nodup)
    have hS : Set.range p ⊆ (pts : Set ℝ²) := by
      rintro x ⟨i, rfl⟩
      exact (l.get i).property
    have hconv : ConvexIndep (Set.range p) := by
      rcases hsign with hsign | hsign
      · exact convexIndep_range_of_orient_pos (by omega) p hp hsign
      · exact convexIndep_range_of_orient_neg (by omega) p hp hsign
    simpa only [hlen] using hasConvexNGon_of_sequence p hp hS hconv
  have hcard' : Nat.choose ((n - 2) + (n - 2)) (n - 2) <
      (Finset.univ : Finset pts).card := by simpa using hcard
  rcases C.cap_cup (n - 2) (n - 2) Finset.univ hcard' with hcap | hcup
  · obtain ⟨l, hl, _⟩ := hcap
    apply finish l (hl.2.trans hn') hl.1.1
    right
    have hneg : l.Chain3' (fun a b c : pts => orient a b c < 0) := by
      refine chain3'_mono_of_isChain hl.1.1 hl.1.2 ?_
      intro a b c hab hbc hc
      have hab' : (a : ℝ²) ≠ b := fun h => (ne_of_lt hab) (Subtype.ext h)
      have hbc' : (b : ℝ²) ≠ c := fun h => (ne_of_lt hbc) (Subtype.ext h)
      have hac' : (a : ℝ²) ≠ c := fun h => (ne_of_lt (lt_trans hab hbc)) (Subtype.ext h)
      have hz := orient_ne_zero_of_not_collinear
        (hnt a.property b.property c.property hab' hbc' hac')
      change ¬0 < orient a b c at hc
      exact lt_of_le_of_ne (le_of_not_gt hc) hz
    have hx : l.IsChain (fun a b : pts =>
        reflectY (shear t a) 0 < reflectY (shear t b) 0) := hl.1.1
    have hc : l.Chain3' (fun a b c : pts =>
        0 < orient (reflectY (shear t a)) (reflectY (shear t b))
          (reflectY (shear t c))) := by
      simpa only [orient_reflectY, orient_shear, neg_pos] using hneg
    intro i j k hij hjk
    simpa only [orient_reflectY, orient_shear, neg_pos] using
      orient_pos_of_mapped_cupChain_get (fun a : pts => reflectY (shear t a)) hx hc hij hjk
  · obtain ⟨l, hl, _⟩ := hcup
    apply finish l (hl.2.trans hn') hl.1.1
    left
    have hx : l.IsChain (fun a b : pts => shear t a 0 < shear t b 0) := hl.1.1
    have hc : l.Chain3' (fun a b c : pts =>
        0 < orient (shear t a) (shear t b) (shear t c)) := by
      simpa only [orient_shear] using hl.1.2
    intro i j k hij hjk
    simpa only [orient_shear] using
      orient_pos_of_mapped_cupChain_get (fun a : pts => shear t a) hx hc hij hjk
end Erdos107.Existence
