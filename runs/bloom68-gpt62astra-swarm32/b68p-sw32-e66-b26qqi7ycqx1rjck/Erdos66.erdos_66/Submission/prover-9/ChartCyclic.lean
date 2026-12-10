import Submission.ChartMean
import Submission.IndexedMean

/-! # The periodic sequence realized by a pair of chart stages

In the overlap of two fixed summand stages, the normalized fake row agrees with a
single nonnegative periodic sequence. Its full-period normalized mean has cumulative
error only over the common active slots. The same holds for the contribution from
sums whose keys share a raw label at one or more common slots.
-/

namespace Erdos66.ChartMean
open Finset Function Roll

variable (c : Chart) (raw : ℕ → ℕ → ℕ)

noncomputable def slots (i j d : ℕ) (u : Fin d) : DigitMean.Slot := stageSlot c raw i j u

noncomputable def frame (i j d : ℕ) : List DigitMean.Slot := List.ofFn (slots c raw i j d)

@[simp] theorem frame_period (i j d : ℕ) : DigitMean.period (frame c raw i j d) = c.place d := by
  rw [frame, DigitMean.period_ofFn]; apply Fin.prod_univ_eq_prod_range (fun t => (c.slot t).r)

@[simp] theorem slot_digit (i j a d : ℕ) (t : Fin d) :
    DigitMean.digAt (slots c raw i j d) (a : ℤ) t = c.digit a t := by
  rw [DigitMean.digAt_nat]; congr 2
  exact DigitMean.place_eq_prod_range _ (fun _ => rfl) _

theorem wt_frame (i j a b d : ℕ) (hi : c.hi i ≤ d) (hj : c.hi j ≤ d) :
    DigitMean.wt (frame c raw i j d) a b = valueAt c i a * valueAt c j b := by
  rw [frame, DigitMean.wt_ofFn]; simp only [slot_digit]
  exact (Fin.prod_univ_eq_prod_range (fun t => (stageSlot c raw i j t).total (c.digit a t) (c.digit b t)) d).trans
    (prod_total c raw i j a b d hi hj)

theorem clean_frame (i j a b d : ℕ) (hi : c.hi i ≤ d) (hj : c.hi j ≤ d) :
    DigitMean.clean (frame c raw i j d) a b =
      @ite _ (heavyKey c raw (c.keyAt i a) (c.keyAt j b)) (Classical.propDecidable _) 0
        (valueAt c i a * valueAt c j b) := by
  rw [frame, DigitMean.clean_ofFn]; simp only [slot_digit]
  exact (Fin.prod_univ_eq_prod_range (fun t => (stageSlot c raw i j t).total (c.digit a t) (c.digit b t) -
    (stageSlot c raw i j t).marked (c.digit a t) (c.digit b t)) d).trans (prod_clean c raw i j a b d hi hj)

private theorem mark_le_total (i j d : ℕ) (s : DigitMean.Slot) (hs : s ∈ frame c raw i j d)
    (x y : ℕ) : s.marked x y ≤ s.total x y := by
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hs
  dsimp only [slots, stageSlot]
  split_ifs
  · rfl
  · exact (slots c raw i j d t).total_nonneg _ _

omit c raw in
private theorem clean_add_periods (L : List DigitMean.Slot) (a b k j : ℤ) :
    DigitMean.clean L (a+DigitMean.period L*k) (b+DigitMean.period L*j) = DigitMean.clean L a b := by
  induction L generalizing a b k j with
  | nil => rfl
  | cons h t ih =>
    have hq : (h.base : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr h.positive.ne'
    have hd (x m : ℤ) : DigitMean.digit h.base (x+DigitMean.period (h::t)*m) = DigitMean.digit h.base x := by
      simp [DigitMean.digit, DigitMean.period, mul_assoc, Int.add_mul_emod_self_left]
    have hdiv (x m : ℤ) : (x+DigitMean.period (h::t)*m)/h.base=x/h.base+DigitMean.period t*m := by
      simp [DigitMean.period, mul_assoc, Int.add_mul_ediv_left _ _ hq]
    simp only [DigitMean.clean, hd, hdiv, ih]

/-- Candidate full-period row. With `mark=true`, it counts only the union of raw collisions,
not their multiplicity. The reflection uses an integer difference to retain periodicity. -/
noncomputable def cycFn (i j d n : ℕ) (mark : Bool) (a : ℕ) : ℝ :=
  let L := frame c raw i j d
  DigitMean.wt L a ((n:ℤ)-a) - if mark then DigitMean.clean L a ((n:ℤ)-a) else 0

theorem cycFn_periodic (i j d n : ℕ) (m : Bool) : Periodic (cycFn c raw i j d n m) (c.place d) := by
  let L := frame c raw i j d
  have h1 := (DigitMean.periodic_summand L (n : ℤ)).1
  have h2 (a : ℤ) := clean_add_periods L a ((n:ℤ)-a) 1 (-1)
  simp only [mul_one, mul_neg, ←sub_eq_add_neg, sub_sub] at h2
  intro a; rw [←frame_period c raw i j d]
  simp only [cycFn, Nat.cast_add]; cases m <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact congrArg₂ (· - ·) (h1 a) rfl
  · exact congrArg₂ (· - ·) (h1 a) (h2 a)

theorem cycFn_nonneg (i j d n : ℕ) (m : Bool) (a : ℕ) : 0 ≤ cycFn c raw i j d n m a := by
  cases m <;> simp only [cycFn, Bool.false_eq_true, if_false, sub_zero, if_true, sub_nonneg]
  · exact DigitMean.wt_nonneg ..
  · exact (DigitMean.marked_weight_bounds _ (mark_le_total c raw i j d) _ _).2.1

open scoped Classical in
noncomputable def realPair (i j a b : ℕ) (mark : Bool) : ℝ :=
  if mark = true ∧ ¬heavyKey c raw (c.keyAt i a) (c.keyAt j b) then 0 else valueAt c i a * valueAt c j b

theorem cycFn_eq (i j d n a : ℕ) (m : Bool) (ha : a ≤ n) (hi : c.hi i ≤ d) (hj : c.hi j ≤ d) :
    cycFn c raw i j d n m a = realPair c raw i j a (n-a) m := by
  classical
  have hsub : (n:ℤ) - a = ↑(n-a : ℕ) := (Int.ofNat_sub ha).symm
  simp only [cycFn, realPair, hsub, wt_frame c raw _ _ _ _ _ hi hj, clean_frame c raw _ _ _ _ _ hi hj]
  by_cases h : heavyKey c raw (c.keyAt i a) (c.keyAt j (n-a)) <;> cases m <;> simp [h]

omit raw in
private theorem prod_norm (i j d : ℕ) (hi : c.hi i ≤ d) (z : ℕ → ℝ) :
    (∏ u : Fin d, ((if (u:ℕ) ∈ common c i j then z u else 1)*(c.slot u).r)) =
      (∏ t ∈ common c i j, z t) * c.place d := by
  have hs : common c i j ⊆ range d := fun _ ht => mem_range.mpr ((mem_Ico.mp (mem_inter.mp ht).1).2.trans_le hi)
  rw [Fin.prod_univ_eq_prod_range (fun u => (if u ∈ common c i j then z u else 1)*(c.slot u).r),
    prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr hs, Chart.place, Nat.cast_prod]

omit raw in
private theorem sum_rare (i j d : ℕ) (hi : c.hi i ≤ d) (z : ℕ → ℝ) :
    (∑ u : Fin d, rare c i j u z) = ∑ t ∈ common c i j, z t := by
  have hs : common c i j ⊆ range d := fun _ ht => mem_range.mpr ((mem_Ico.mp (mem_inter.mp ht).1).2.trans_le hi)
  unfold rare; rw [Fin.sum_univ_eq_sum_range (fun u => if u ∈ common c i j then z u else 0),
    sum_ite_mem, inter_eq_right.mpr hs]

/-- Relative full-period mean of `cycFn`. -/
noncomputable def avg (i j d n : ℕ) (mark : Bool) : ℝ :=
  (∑ a ∈ range (c.place d), cycFn c raw i j d n mark a)/c.place d

theorem Laws.avg_bounds {ε θ : ℕ → ℝ} (H : Laws c raw ε θ) (he : ∀ t, ε t ∈ Set.Icc 0 1)
    (ht : ∀ t, 0 ≤ θ t) (i j d n : ℕ) (hi : c.hi i ≤ d) :
    (∏ t ∈ common c i j, (1-ε t)) ≤ avg c raw i j d n false ∧
     avg c raw i j d n false ≤ ∏ t ∈ common c i j, (1+ε t) := by
  let s := slots c raw i j d
  have hb (t : Fin d) (v : ℤ) := H.slot_bounds c (fun t => (he t).1) ht i j t v
  have hlo (t : Fin d) : 0 ≤ lower c i j t ε := by
    unfold lower; apply mul_nonneg _ (Nat.cast_nonneg _); split_ifs
    · exact sub_nonneg.mpr (he t).2
    · exact zero_le_one
  obtain ⟨a,b⟩ := DigitMean.row_bounds_ofFn s (fun t => lower c i j t ε) (fun t => upper c i j t ε) hlo
    (fun t v => ⟨(hb t v).1,(hb t v).2.1⟩) n
  unfold lower at a; unfold upper at b
  rw [prod_norm c i j d hi (fun t => 1-ε t)] at a
  rw [prod_norm c i j d hi (fun t => 1+ε t)] at b
  have hP : 0 < (c.place d:ℝ) := by exact_mod_cast c.place_pos d
  have heq : avg c raw i j d n false = DigitMean.row (frame c raw i j d) n /c.place d := by
    simp [avg, cycFn, DigitMean.row, frame_period]
  rw [heq]; exact ⟨(le_div_iff₀ hP).mpr a,(div_le_iff₀ hP).mpr b⟩

theorem Laws.avg_marked {ε θ : ℕ → ℝ} (H : Laws c raw ε θ) (he : ∀ t, 0 ≤ ε t)
    (ht : ∀ t, 0 ≤ θ t) (i j d n : ℕ) (hi : c.hi i ≤ d) :
    avg c raw i j d n true ≤ (∑ t ∈ common c i j, θ t) * (∏ t ∈ common c i j, (1+ε t)) := by
  let s := slots c raw i j d
  have hb (t : Fin d) (v : ℤ) := H.slot_bounds c he ht i j t v
  have hd (t : Fin d) : 0 ≤ rare c i j t θ := by unfold rare; split_ifs <;> simp [ht]
  have a := DigitMean.any_mark_ofFn s (fun t => upper c i j t ε) (fun t => rare c i j t θ)
    (fun t v => (hb t v).2) hd (fun t => mark_le_total c raw i j d _ (List.mem_ofFn.mpr ⟨t,rfl⟩)) n
  unfold upper at a
  rw [sum_rare c i j d hi,prod_norm c i j d hi (fun t => 1+ε t), ←mul_assoc] at a
  have hP : 0 < (c.place d:ℝ) := by exact_mod_cast c.place_pos d
  apply (div_le_iff₀ hP).mpr
  have heq : List.ofFn s = frame c raw i j d := rfl
  simpa only [heq, DigitMean.row, frame_period, cycFn, if_true,sum_sub_distrib] using a

end Erdos66.ChartMean
