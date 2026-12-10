import Submission.ProtectionTypes
import Submission.RowCondition
import Submission.SparseDamage

/-! # Gluing the three kinds of protected progressions

Restrict each row independently to its jointly good tables.  On a fixed progression
this costs at most a factor two in probability.  Before conditioning, a long row
makes the good monochrome event empty; baseline witnesses require damage by either
table; and after fixing a good first table, the remaining witnesses require damage
by the second table alone.
-/

namespace Erdos138.Protection
open Finset
open RowCondition (prob)
open scoped BigOperators

variable {A Z : Type} {k L M : ℕ} (X : Layout A Z k)

/-- Include goodness only on this progression, so the event is a cylinder. -/
private def rawBad [DecidableEq Z] (base : Z → Bool)
    (GoodH : (z : Z) → X.HT L z → Prop) (GoodJ : (z : Z) → X.Row L M z → Prop)
    (a : A) (b : Bool) (w : ∀ z, X.Row L M z) : Prop :=
  (∀ z ∈ X.visited a, GoodH z (w z).1 ∧ GoodJ z (w z)) ∧ ∀ t, X.col base w a t = b

private theorem rawBad_congr [DecidableEq Z] (base : Z → Bool)
    (GoodH : (z : Z) → X.HT L z → Prop) (GoodJ : (z : Z) → X.Row L M z → Prop)
    (a : A) (b : Bool) (f g : ∀ z, X.Row L M z)
    (he : ∀ z ∈ X.visited a, f z = g z) :
    rawBad X base GoodH GoodJ a b f ↔ rawBad X base GoodH GoodJ a b g := by
  have hc (t : Fin k) : X.col base f a t = X.col base g a t := by
    simp only [Layout.col, Layout.stage, he _ (mem_image_of_mem (X.lab a) (mem_univ t))]
  constructor
  · rintro ⟨h, m⟩
    exact ⟨fun z hz => he z hz ▸ h z hz, fun t => (hc t).symm.trans (m t)⟩
  · rintro ⟨h, m⟩
    exact ⟨fun z hz => (he z hz).symm ▸ h z hz, fun t => (hc t).trans (m t)⟩

variable [Fintype Z] [DecidableEq Z] [∀ z, Fintype (X.HKey z)] [∀ z, Fintype (X.JKey z)]

open Classical in
private theorem baseline_bound (base : Z → Bool) (a : A) (b : Bool)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hmin : 4 < min L M) (S : Finset (Fin k))
    (hs : (k : ℝ) / 40 ≤ S.card) (hoff : ∀ t ∈ S, base (X.lab a t) ≠ b)
    (hf : SmallFibers S (X.htag a)) (hg : SmallFibers S (X.jtag a)) :
    prob (fun w : ∀ z, X.Row L M z => ∀ t, X.col base w a t = b) ≤
      (2 / Real.sqrt ((min L M : ℕ) : ℝ)) ^ ((k : ℝ) / 40) := by
  let u : Fin L := ⟨0, hL⟩
  let v : Fin M := ⟨0, hM⟩
  let p : ℝ := ((min L M : ℕ) : ℝ)⁻¹
  have hm : (4 : ℝ) < (min L M : ℕ) := by exact_mod_cast hmin
  have hn : (0 : ℝ) < (min L M : ℕ) := by linarith
  have heq : 2 * Real.sqrt p = 2 / Real.sqrt ((min L M : ℕ) : ℝ) := by
    simp only [p, Real.sqrt_inv, div_eq_mul_inv]
  have hp1 : 2 * Real.sqrt p ≤ 1 := by
    rw [heq, div_le_one (Real.sqrt_pos.mpr hn), Real.le_sqrt (by norm_num) hn.le]
    linarith
  have hdh : (Fintype.card (Fin L) : ℝ)⁻¹ ≤ p := by
    rw [Fintype.card_fin]
    exact inv_anti₀ hn (by exact_mod_cast min_le_left L M)
  have hdj : (Fintype.card (Fin M) : ℝ)⁻¹ ≤ p := by
    rw [Fintype.card_fin]
    exact inv_anti₀ hn (by exact_mod_cast min_le_right L M)
  calc
    _ ≤ prob (fun w : ∀ z, X.Row L M z => ∀ t ∈ S,
            (w (X.lab a t)).1 (X.hk a t) = u ∨ (w (X.lab a t)).2 (X.jk a t) = v) := by
      apply RowCondition.prob_mono
      intro w hw t ht
      by_cases hh : (w (X.lab a t)).1 (X.hk a t) = u
      · exact Or.inl hh
      · right
        by_contra hj
        have hhn : ((w (X.lab a t)).1 (X.hk a t)).val ≠ 0 := fun h => hh (Fin.ext h)
        have hjn : ((w (X.lab a t)).2 (X.jk a t)).val ≠ 0 := fun h => hj (Fin.ext h)
        exact hoff t ht (by simpa [Layout.col, Layout.stage, Layout.bit, hhn, hjn] using hw t)
    _ ≤ (2 * Real.sqrt p) ^ ((k : ℝ) / 40) :=
      SparseDamage.erase_two_rows (H := X.HKey) (J := X.JKey) S (X.lab a) (X.hk a) (X.jk a) u v
        (fun y => hf y _) (fun y => hg y _) (inv_pos.mpr hn) hp1 hdh hdj hs
    _ = _ := by rw [heq]

open Classical in
private theorem afterH_bound (base : Z → Bool) (GoodH : (z : Z) → X.HT L z → Prop)
    (GoodJ : (z : Z) → X.Row L M z → Prop) (a : A) (b : Bool) (hM : 1 ≤ M)
    (sites : ∀ h : ∀ z, X.HT L z, (∀ z ∈ X.visited a, GoodH z (h z)) →
      ∃ S : Finset (Fin k), (k : ℝ) / (20 * (L : ℝ)) ≤ S.card ∧
        (∀ t ∈ S, X.stage base h a t ≠ b) ∧ SmallFibers S (X.jtag a)) :
    prob (rawBad X base GoodH GoodJ a b) ≤ (1 / (M : ℝ)) ^ ((k : ℝ) / (40 * (L : ℝ))) := by
  let HG (h : ∀ z, X.HT L z) := ∀ z ∈ X.visited a, GoodH z (h z)
  let B (h : ∀ z, X.HT L z) (j : ∀ z, X.JT M z) := ∀ t, X.col base (fun z => (h z, j z)) a t = b
  let e := SparseDamage.rowEquiv (X.HT L) (X.JT M)
  let Q (x : (∀ z, X.HT L z) × (∀ z, X.JT M z)) := HG x.1 ∧ B x.1 x.2
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let v : Fin M := ⟨0, hM⟩
  calc
    _ ≤ prob (fun w => Q (e w)) :=
      RowCondition.prob_mono (fun w hw => ⟨fun z hz => (hw.1 z hz).1, hw.2⟩)
    _ = prob Q := SparseDamage.prob_equiv e Q
    _ ≤ _ := by
      apply RowCondition.prob_bad_pair HG B _ (by positivity)
      intro h hh
      obtain ⟨S, hs, hoff, hg⟩ := sites h hh
      calc
        _ ≤ prob (fun j : ∀ z, X.JT M z => ∀ t ∈ S, j (X.lab a t) (X.jk a t) = v) := by
          apply RowCondition.prob_mono
          intro j hj t ht
          by_contra hn
          have hn' : (j (X.lab a t) (X.jk a t)).val ≠ 0 := fun he => hn (Fin.ext he)
          have hc := hj t
          change xor (X.stage base h a t) (Layout.bit (j (X.lab a t) (X.jk a t))) = b at hc
          exact hoff t ht (by simpa [Layout.bit, hn'] using hc)
        _ ≤ _ := by
          apply SparseDamage.erase_one_rows (J := X.JKey) S (X.lab a) (X.jk a) v (fun y => hg y _)
          · positivity
          · rw [one_div]; exact inv_le_one_of_one_le₀ hMR
          · simp [one_div]
          · calc
              (k : ℝ) / (40 * (L : ℝ)) = ((k : ℝ) / (20 * (L : ℝ))) / 2 := by ring
              _ ≤ _ := by linarith

open Classical in
private theorem raw_bound (base : Z → Bool) (GoodH : (z : Z) → X.HT L z → Prop)
    (GoodJ : (z : Z) → X.Row L M z → Prop) (a : A) (b : Bool)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hmin : 4 < min L M) (h : Protected X base GoodH GoodJ a) :
    prob (rawBad X base GoodH GoodJ a b) ≤
      (2 / Real.sqrt ((min L M : ℕ) : ℝ)) ^ ((k : ℝ) / 40) + (1 / (M : ℝ)) ^ ((k : ℝ) / (40 * (L : ℝ))) := by
  cases h with
  | longRow long =>
    have he : rawBad X base GoodH GoodJ a b = fun _ => False := by
      funext w
      exact propext ⟨fun hw => long w hw.1 b hw.2, False.elim⟩
    rw [he]
    simp only [prob, filter_false, card_empty, Nat.cast_zero, zero_div]
    positivity
  | baseline sites =>
    obtain ⟨S, hs, hoff, hf, hg⟩ := sites b
    exact (RowCondition.prob_mono (fun w hw => hw.2)).trans
      ((baseline_bound X base a b hL hM hmin S hs hoff hf hg).trans (le_add_of_nonneg_right (by positivity)))
  | afterH sites =>
    exact (afterH_bound X base GoodH GoodJ a b hM (fun h hh => sites h hh b)).trans
      (le_add_of_nonneg_left (by positivity))

open Classical in
/-- Finite gluing of all protected progressions with uniform raw tables at each row.
All probability budgets in the statement are *unconditioned*: the factor for
restricting to good rows, and the union over both target colors, are paid here. -/
theorem exists_avoiding [Fintype A] (base : Z → Bool) (GoodH : (z : Z) → X.HT L z → Prop)
    (GoodJ : (z : Z) → X.Row L M z → Prop) (hk : 0 < k) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hmin : 4 < min L M)
    (hgood : ∀ z, 1 - 1 / (4 * (k : ℝ)) ≤ prob (fun r : X.Row L M z => GoodH z r.1 ∧ GoodJ z r))
    (hprotect : ∀ a, Protected X base GoodH GoodJ a)
    (hP : (Fintype.card A : ℝ) * 8 * (2 / Real.sqrt ((min L M : ℕ) : ℝ)) ^ ((k : ℝ) / 40) < 1)
    (hJ : (Fintype.card A : ℝ) * 8 * (1 / (M : ℝ)) ^ ((k : ℝ) / (40 * (L : ℝ))) < 1) :
    ∃ w : ∀ z, X.Row L M z, ∀ a b, ¬∀ t, X.col base w a t = b := by
  let T (z : Z) := univ.filter (fun r : X.Row L M z => GoodH z r.1 ∧ GoodJ z r)
  have hmem (z : Z) (r : X.Row L M z) : r ∈ T z ↔ GoodH z r.1 ∧ GoodJ z r := by simp [T]
  have hacc (z : Z) : 1 - 1 / (4 * (k : ℝ)) ≤ prob (fun r => r ∈ T z) := by
    simp_rw [hmem]
    exact hgood z
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hne (z : Z) : (T z).Nonempty := by
    by_contra h
    have ht := not_nonempty_iff_eq_empty.mp h
    have hz := hacc z
    rw [RowCondition.prob_mem, ht] at hz
    simp only [card_empty, Nat.cast_zero, zero_div] at hz
    have hlt : 1 / (4 * (k : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hsmall (a : A) : ∑ z ∈ X.visited a, (1 - prob (fun r => r ∈ T z)) ≤ 1 / 2 := by
    have hcard : (X.visited a).card ≤ k := card_image_le.trans_eq (by simp)
    calc
      _ ≤ ∑ _z ∈ X.visited a, 1 / (4 * (k : ℝ)) := sum_le_sum (fun z _ => by linarith [hacc z])
      _ = ((X.visited a).card : ℝ) * (1 / (4 * (k : ℝ))) := by simp
      _ ≤ (k : ℝ) * (1 / (4 * (k : ℝ))) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 1 / 4 := by field_simp
      _ ≤ _ := by norm_num
  let P := (2 / Real.sqrt ((min L M : ℕ) : ℝ)) ^ ((k : ℝ) / 40)
  let J := (1 / (M : ℝ)) ^ ((k : ℝ) / (40 * (L : ℝ)))
  change (Fintype.card A : ℝ) * 8 * P < 1 at hP
  change (Fintype.card A : ℝ) * 8 * J < 1 at hJ
  let E (i : A × Bool) (w : ∀ z, T z) := rawBad X base GoodH GoodJ i.1 i.2 (fun z => (w z).val)
  have hE (i : A × Bool) : prob (E i) ≤ 2 * (P + J) :=
    (RowCondition.prob_condition_le_two T hne _ _ (rawBad_congr X base GoodH GoodJ i.1 i.2)
      (hsmall i.1)).trans (mul_le_mul_of_nonneg_left
        (raw_bound X base GoodH GoodJ i.1 i.2 hL hM hmin (hprotect i.1)) (by norm_num))
  have htotal : ∑ i, prob (E i) < 1 := calc
    _ ≤ ∑ _i : A × Bool, 2 * (P + J) := sum_le_sum (fun i _ => hE i)
    _ = (Fintype.card A : ℝ) * 2 * (2 * (P + J)) := by simp [Fintype.card_prod]
    _ < 1 := by linarith
  let : Nonempty (∀ z, ↥(T z)) := ⟨fun z => Classical.choice (hne z).to_subtype⟩
  obtain ⟨w, hw⟩ := RowCondition.exists_avoiding E htotal
  exact ⟨fun z => (w z).val, fun a b h => hw (a, b) ⟨fun z _ => (hmem z _).mp (w z).property, h⟩⟩

end Erdos138.Protection
