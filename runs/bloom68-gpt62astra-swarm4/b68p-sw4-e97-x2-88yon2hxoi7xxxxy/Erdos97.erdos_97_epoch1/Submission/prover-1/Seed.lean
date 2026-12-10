import Submission.Core

/-!
# A balanced finite seed

A label has four possible digits at each of sixteen positions. A row is represented by
its initial label and a block tag; it exposes every digit except the one at the position
(tag, checksum). Both full and punctured words use the same positional weights.
-/

namespace E97

open Filter

private abbrev Cell := Fin 4 × Fin 4
private abbrev Padded := Cell → Fin 5
private abbrev Label := Cell → Fin 4
private abbrev Row := Fin 4 × Label

/-- Digit zero represents a hole. The four actual digits are all nonzero. -/
private noncomputable def digitVal (d : Fin 5) : ℝ := ![0, -10, -1, 1, 10] d

private theorem digit_gap (a b : Fin 5) (h : a ≠ b) :
    digitVal b ^ 2 - digitVal a ^ 2 < 2 * (digitVal b - digitVal a)^2 := by
  fin_cases a <;> fin_cases b <;> norm_num [digitVal] at *

private noncomputable def moment (s : Finset Cell) (w : Cell → ℝ) (d : Padded) (n : ℕ) : ℝ :=
  ∑ i ∈ s, (w i * digitVal (d i))^n

private theorem moment_insert {p : Cell} {s : Finset Cell} (hp : p ∉ s)
    (w : Cell → ℝ) (m : ℝ) (d : Padded) (n : ℕ) :
    moment (insert p s) (Function.update w p m) d n =
      (m * digitVal (d p))^n + moment s w d n := by
  simp only [moment, Finset.sum_insert hp, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hp)])

/-- A positive leading coefficient suffices; the coefficients need not be bounded in advance. -/
private theorem eventual_quad (a b c : ℝ) (ha : 0 < a) :
    ∀ᶠ m : ℝ in atTop, 0 < a * m^2 + b * m + c := by
  filter_upwards [eventually_gt_atTop ((1-b)/a), eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (-c)] with m h hm hc
  have h' := (div_lt_iff₀ ha).mp h
  have hh : 0 < a * m + b - 1 := by linarith only [h']
  nlinarith only [mul_pos hh hm, hc]

/-- One inequality for each *ordered* pair gives both signs of the gap. -/
private theorem build_weights (s : Finset Cell) :
    ∃ w : Cell → ℝ, (∀ i, 0 < w i) ∧ ∀ a b : Padded, (∃ i ∈ s, a i ≠ b i) →
      moment s w b 2 - moment s w a 2 < 2 * (moment s w b 1 - moment s w a 1)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => one_pos, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨w, hw, hgap⟩ := ih
    have ev : ∀ᶠ m : ℝ in atTop, ∀ a b : Padded, a p ≠ b p →
        moment (insert p s) (Function.update w p m) b 2 -
          moment (insert p s) (Function.update w p m) a 2 <
        2 * (moment (insert p s) (Function.update w p m) b 1 -
          moment (insert p s) (Function.update w p m) a 1)^2 := by
      apply eventually_all.mpr
      intro a
      apply eventually_all.mpr
      intro b
      by_cases h : a p = b p
      · exact .of_forall (fun _ hn => (hn h).elim)
      let dx := moment s w b 1 - moment s w a 1
      let du := moment s w b 2 - moment s w a 2
      let d := digitVal (b p) - digitVal (a p)
      have ev' := eventual_quad (2*d^2 - (digitVal (b p)^2 - digitVal (a p)^2))
        (4*d*dx) (2*dx^2 - du) (sub_pos.mpr (digit_gap _ _ h))
      filter_upwards [ev'] with m hm _
      simp only [moment_insert hp, pow_one]
      dsimp only [dx, du, d] at hm
      nlinarith only [hm]
    obtain ⟨m, hm, hbig⟩ := ((eventually_gt_atTop (0:ℝ)).and ev).exists
    refine ⟨Function.update w p m, ?_, ?_⟩
    · intro i
      by_cases hi : i = p
      · simpa [hi] using hm
      · simpa [Function.update_of_ne hi] using hw i
    · intro a b hab
      by_cases he : a p = b p
      · obtain ⟨i, hi, hd⟩ := hab
        rcases Finset.mem_insert.mp hi with rfl | hs
        · exact (hd he).elim
        · simpa only [moment_insert hp, he, add_sub_add_left_eq_sub] using hgap a b ⟨i, hs, hd⟩
      · exact hbig a b he

private noncomputable def weight : Cell → ℝ := (build_weights Finset.univ).choose

private theorem word_gap (a b : Padded) (hab : a ≠ b) :
    moment Finset.univ weight b 2 - moment Finset.univ weight a 2 <
      2 * (moment Finset.univ weight b 1 - moment Finset.univ weight a 1)^2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  exact (build_weights Finset.univ).choose_spec.2 a b ⟨i, Finset.mem_univ _, hi⟩

private def full (j : Label) : Padded := fun i => (j i).succ

private def hole (r : Row) : Cell := (r.1, ∑ i, r.2 i)

private def visible (r : Row) : Padded := Function.update (full r.2) (hole r) 0

private def fits (r : Row) (j : Label) : Prop := ∀ i, i ≠ hole r → j i = r.2 i

private theorem full_injective : Function.Injective full := by
  intro j k h
  exact funext fun i => Fin.succ_inj.mp (congrFun h i)

private theorem visible_zero_iff (r : Row) (i : Cell) : visible r i = 0 ↔ i = hole r := by
  by_cases hi : i = hole r <;> simp [visible, full, hi]

/-- The zero digit identifies the hole, including the checksum. The checksum then recovers
its original digit from the sum of all the visible ones (in the additive group `Fin 4`). -/
private theorem visible_injective : Function.Injective visible := by
  intro r s h
  have hh : hole r = hole s := (visible_zero_iff s _).mp (by
    rw [← h]; exact (visible_zero_iff r _).mpr rfl)
  have off : ∀ i, i ≠ hole r → r.2 i = s.2 i := by
    intro i hi
    have hi' : i ≠ hole s := hh ▸ hi
    simpa only [visible, Function.update_of_ne hi, Function.update_of_ne hi', full, Fin.succ_inj]
      using congrFun h i
  have hk := congrArg Prod.fst hh
  change r.1 = s.1 at hk
  apply Prod.ext hk
  funext i
  by_cases hi : i = hole r
  · subst i
    have hc := congrArg Prod.snd hh
    change (∑ i, r.2 i) = ∑ i, s.2 i at hc
    have he : (∑ i ∈ Finset.univ.erase (hole r), r.2 i) =
        ∑ i ∈ Finset.univ.erase (hole r), s.2 i :=
      Finset.sum_congr rfl (fun i hi => off i (Finset.ne_of_mem_erase hi))
    rw [← Finset.sum_erase_add _ r.2 (Finset.mem_univ (hole r)),
      ← Finset.sum_erase_add _ s.2 (Finset.mem_univ (hole r)), he] at hc
    exact add_left_cancel hc
  · exact off i hi

private theorem moment_diff (a b : Padded) (p : Cell) (h : ∀ i, i ≠ p → a i = b i) (n : ℕ) :
    moment Finset.univ weight a n - moment Finset.univ weight b n =
      (weight p * digitVal (a p))^n - (weight p * digitVal (b p))^n := by
  unfold moment
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single p (fun i _ hi => by rw [h i hi, sub_self])
    (fun hn => (hn (Finset.mem_univ _)).elim)

private theorem completion_law (r : Row) (j : Label) (hj : fits r j) :
    (moment Finset.univ weight (full j) 1 - moment Finset.univ weight (visible r) 1)^2 =
      moment Finset.univ weight (full j) 2 + -moment Finset.univ weight (visible r) 2 := by
  have off (i : Cell) (hi : i ≠ hole r) : full j i = visible r i := by
    simp only [visible, Function.update_of_ne hi, full, hj i hi]
  have h₁ := moment_diff _ _ _ off 1
  have h₂ := moment_diff _ _ _ off 2
  have hz : digitVal (visible r (hole r)) = 0 := by rw [(visible_zero_iff r _).mpr rfl]; rfl
  simp only [hz, mul_zero, pow_one, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at h₁ h₂
  rw [h₁, ← sub_eq_add_neg, h₂]

/-- The sixteen-position, quaternary seed with checksum-balanced punctures. -/
noncomputable def concreteSeed : Seed := by
  classical
  refine {
    L := Label, R := Row, finL := inferInstance, finR := inferInstance,
    nonemptyL := inferInstance, ok := fits,
    X := fun j => moment Finset.univ weight (full j) 1,
    Y := fun r => moment Finset.univ weight (visible r) 1,
    U := fun j => moment Finset.univ weight (full j) 2,
    V := fun r => -moment Finset.univ weight (visible r) 2,
    law := completion_law,
    sepL := fun j k h => word_gap (full j) (full k) (full_injective.ne h),
    sepR := ?_, many := ?_, init := Prod.snd,
    validInit := fun _ _ _ => rfl, balanced := ?_ }
  · intro r s h
    rw [neg_sub_neg, sub_sq_comm]
    exact word_gap (visible s) (visible r) (visible_injective.ne h.symm)
  · intro r
    refine ⟨fun k => Function.update r.2 (hole r) k, ?_, ?_⟩
    · intro k l h
      simpa only [Function.update_self] using congrFun h (hole r)
    · intro k i hi
      exact Function.update_of_ne hi _ _
  · intro j
    exact ⟨fun k => (k, j), fun _ _ h => congrArg Prod.fst h, fun _ => rfl⟩

end E97
