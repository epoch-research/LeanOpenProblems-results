import Submission.GuardedRowBase

/-! # Repeat summation for a two-active row

Freeze the first x-repeat. Away from the target repeat the middle carry is the
same for every raw root and all first y-repeats are free. Apply the seed's
flatness *after* summing in the integer label class. The one boundary slice is
counted separately; it has at most `4R` tickets per label pair. -/

noncomputable section
namespace Erdos66.GuardedCell
open Finset Radix
variable {p K R L EB : ℕ} {ED : ℝ} [Fact p.Prime]

namespace Query
variable (Q : Query p K R) (S : RawMask.Seed p K L EB ED)

/-- Tickets with prescribed first x-repeat. -/
def repeatSlice (a : Fin R) := (Q.tickets S).filter fun w => w.2.1 = a

lemma tickets_card_eq_slices : (Q.tickets S).card = ∑ a : Fin R, (Q.repeatSlice S a).card :=
  card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)

lemma repeatSlice_card_le (a : Fin R) : (Q.repeatSlice S a).card ≤ 4*R := by
  have I : Set.InjOn (fun w : Ticket R => (w.1,w.2.2)) ↑(Q.repeatSlice S a) := by
    intro w hw v hv e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (Prod.ext ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm) e₂)
  simpa using card_le_card_of_injOn _ (t := (univ : Finset ((Bit × Bit) × Fin R))) (fun _ _ => mem_univ _) I

/-- Away from the boundary, one forced middle carry, each actual raw root once,
and `R` choices of the first y-repeat. No outgoing physical carry is fixed. -/
lemma repeatSlice_card_eq {a : Fin R} (ha : a ≠ Q.T.hx) :
    (Q.repeatSlice S a).card = (Q.roots S (bump Q.T.hx a 0)).card * R := by
  classical
  let g := bump Q.T.hx a 0
  have G (w : Ticket R) (hw : w ∈ Q.repeatSlice S a) : w.1.1 = g := by
    obtain ⟨ht,hx⟩ := mem_filter.mp hw
    rw [←((Q.mem_tickets S).1 ht).2, hx]; exact bump_fixed ha _ _
  have slot (w : Ticket R) (hw : w ∈ Q.repeatSlice S a) : w.1.2.val < (Q.roots S g).card := by
    rw [← G w hw]; exact ((Q.mem_tickets S).1 (mem_filter.mp hw).1).1
  let back (v : Fin (Q.roots S g).card × Fin R) : Ticket R :=
    ((g,⟨v.1.val,lt_of_lt_of_le v.1.isLt (S.few _ _ _ _)⟩),a,v.2)
  calc
    _ = (univ : Finset (Fin (Q.roots S g).card × Fin R)).card := by
      refine card_bij' (fun w hw => ((⟨w.1.2.val,slot w hw⟩ : Fin _), w.2.2))
        (fun v _ => back v) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro v _
        exact mem_filter.mpr ⟨(Q.mem_tickets S).2 ⟨v.1.isLt,bump_fixed ha _ _⟩,rfl⟩
      · intro w hw
        exact Prod.ext (Prod.ext (G w hw).symm rfl) (Prod.ext (mem_filter.mp hw).2.symm rfl)
      · intro _ _; rfl
    _ = _ := by simp [g]

end Query

variable (S : RawMask.Seed p K L EB ED) (T : Dig p R) (c : Bit)

/-- For a fixed middle carry, the normalized raw-root row is centered at
`#(pairs K H) * R²`. This is the ideal, before admitting individual repeats. -/
theorem rawClass_flat (H : ℕ) (g : Bit) :
    |(∑ ij ∈ RawMask.pairs K H, (((Query.mk ij.1 ij.2 T c).roots S g).card : ℝ) * (R:ℝ)^2) -
      ((RawMask.pairs K H).card : ℝ) * (R:ℝ)^2| ≤ (R:ℝ)^2 * ED := by
  have h := S.flat H (T.x-(c.val:ZMod p)) (T.y-(g.val:ZMod p))
  rw [←sum_mul, ←sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ (R:ℝ)^2 by positivity), mul_comm _ ED]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa [sum_sub_distrib, Query.roots, Query.X, Query.Y] using h

/-- Discrepancy of the *actual* ticket mass in one non-modular tag sum. -/
theorem tickets_sum_flat (H : ℕ) :
    |∑ ij ∈ RawMask.pairs K H, ((((Query.mk ij.1 ij.2 T c).tickets S).card : ℝ) - (R:ℝ)^2)| ≤
      (R:ℝ)^2 * ED + ((RawMask.pairs K H).card : ℝ) * (3*R) := by
  classical
  let P := RawMask.pairs K H
  let q (ij : Fin K × Fin K) := Query.mk ij.1 ij.2 T c
  let D (a : Fin R) (ij : Fin K × Fin K) : ℝ := ((q ij).repeatSlice S a).card - (R:ℝ)
  have row (ij : Fin K × Fin K) : ∑ a, D a ij = ((q ij).tickets S).card - (R:ℝ)^2 := by
    have C : (∑ a, (((q ij).repeatSlice S a).card : ℝ)) = (((q ij).tickets S).card : ℝ) := by
      exact_mod_cast ((q ij).tickets_card_eq_slices S).symm
    simp [D, sum_sub_distrib, C, sq]
  have good (a : Fin R) (ha : a ≠ T.hx) : |∑ ij ∈ P, D a ij| ≤ ED * R := by
    let g := bump T.hx a 0
    have E (ij : Fin K × Fin K) : D a ij = ((((q ij).roots S g).card : ℝ)-1)*R := by
      dsimp only [D]; rw [(q ij).repeatSlice_card_eq S ha]; push_cast; dsimp only [g,q]; ring
    simp_rw [E]; rw [←sum_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ R from Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (S.flat H (T.x-(c.val:ZMod p)) (T.y-(g.val:ZMod p))) (Nat.cast_nonneg _)
  have bound (a : Fin R) : |∑ ij ∈ P, D a ij| ≤ (P.card:ℝ) * (3*R) := by
    apply (abs_sum_le_sum_abs _ P).trans
    apply (sum_le_card_nsmul P _ (3*(R:ℝ)) ?_).trans_eq (by simp)
    intro ij _
    have hs : (((q ij).repeatSlice S a).card : ℝ) ≤ 4*R := by exact_mod_cast (q ij).repeatSlice_card_le S a
    have hn := Nat.cast_nonneg (α := ℝ) ((q ij).repeatSlice S a).card
    have hr := Nat.cast_nonneg (α := ℝ) R
    dsimp [D]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hED : 0 ≤ ED := (abs_nonneg _).trans (S.flat H 0 0)
  calc
    _ = |∑ a, ∑ ij ∈ P, D a ij| := by rw [sum_comm (s := univ) (t := P)]; simp_rw [row]; rfl
    _ ≤ ∑ a, |∑ ij ∈ P, D a ij| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin R, (ED * R + if a = T.hx then (P.card:ℝ)*(3*R) else 0) := by
      apply sum_le_sum
      intro a _; split_ifs with ha
      · exact (bound a).trans (le_add_of_nonneg_left (mul_nonneg hED (Nat.cast_nonneg _)))
      · simpa using good a ha
    _ = _ := by simp [sum_add_distrib, P]; ring

variable (F : Family) (lo hi stage : ℕ → ℕ)

/-- Integer label class estimate for the real cardinals of physical fibers. -/
theorem fiberSum_flat (f H : ℕ) (T : Dig (F.p f) (F.R f)) (c : Bit) :
    let A := layout F lo hi stage
    |∑ ij ∈ RawMask.pairs (F.K f) H, (((A.fiber f ij.1 ij.2 T.pack c).card : ℝ) - (F.R f : ℝ)^2)| ≤
      (F.R f : ℝ)^2 * F.ED f + ((RawMask.pairs (F.K f) H).card : ℝ) * (3*F.R f) := by
  intro A
  have E (ij : Fin (F.K f) × Fin (F.K f)) : (A.fiber f ij.1 ij.2 T.pack c).card =
      ((Query.mk ij.1 ij.2 T c).tickets (F.seed f)).card := by
    rw [fiber_eq]; simp only [tag_val]
    exact card_image_of_injOn ((Query.mk ij.1 ij.2 T c).values_inj _ (F.hR f))
  simp_rw [E]; exact tickets_sum_flat (F.seed f) T c H

/-- Two active masks, summed over the actual `K` tag mates. Both target digits
and incoming bits are arbitrary in their legitimate ranges. -/
theorem rowCount_both (f h z b1 b2 : ℕ) (hh : h < F.K f) (hz : z < (layout F lo hi stage).M f)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    let A := layout F lo hi stage
    |(rowCount (A.K f) (A.M f) (A.allowed f) (A.allowed f) h z b1 b2 : ℝ) - (F.K f : ℝ)*(F.R f : ℝ)^2| ≤
      2*(F.R f : ℝ)^2*F.ED f + 3*(F.K f : ℝ)*(F.R f : ℝ) := by
  classical
  intro A
  let u : Fin (F.K f) := ⟨h,hh⟩; let T := unpack (F.p f) _ (F.hR f) z
  let b : Bit := ⟨b1,by omega⟩; let c : Bit := ⟨b2,by omega⟩
  let H := (baseLabel u b).val
  let D (ij : Fin (F.K f) × Fin (F.K f)) : ℝ := (A.fiber f ij.1 ij.2 T.pack c).card - (F.R f : ℝ)^2
  have zT : T.pack = z := pack_unpack _ hz
  have C : ((RawMask.pairs (F.K f) H).card : ℝ) + ((RawMask.pairs (F.K f) (H+F.K f)).card : ℝ) = F.K f := by
    exact_mod_cast (card_union_of_disjoint (labelClasses_disjoint u b)).symm.trans
      ((congrArg Finset.card (tagPairs_eq_union u b).symm).trans (tagPairs_card u b))
  calc
    _ = |∑ ij ∈ tagPairs u b, D ij| := by
      have E := rowCount_eq_fiberSum A f u b T.pack c
      change rowCount (A.K f) (A.M f) _ _ h T.pack b1 b2 = _ at E
      rw [←zT,E]; simp [D, sum_sub_distrib, tagPairs_card]; rfl
    _ = |(∑ ij ∈ RawMask.pairs (F.K f) H, D ij) + ∑ ij ∈ RawMask.pairs (F.K f) (H+F.K f), D ij| := by
      rw [tagPairs_eq_union, sum_union (labelClasses_disjoint u b)]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (fiberSum_flat F lo hi stage f H T c)
      (fiberSum_flat F lo hi stage f (H+F.K f) T c)) |>.trans_eq (by linear_combination (3*(F.R f : ℝ))*C)

end Erdos66.GuardedCell
