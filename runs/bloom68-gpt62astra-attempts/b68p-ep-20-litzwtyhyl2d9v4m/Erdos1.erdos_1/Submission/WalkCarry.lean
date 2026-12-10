import Submission.WalkBase

/-!
# Exact carries for a good walk

Translate the slots by minus the target value. The closing condition then says
that the integer observation is zero. Successive observations certify that each
gate has an integral output; on a bounded input word these outputs lie between
the parents.
-/

namespace SumDistinctWalk

variable {k : ℕ}

private abbrev gain (g : Gate k) (t : List (Gate k)) : ℕ :=
  coeff t g.castSucc + coeff t g.succ

/-- Exactly one slot of `g` sees the preceding odd coefficient in the reverse pass. -/
private theorem gain_mod_two (t : List (Gate k)) (g : Gate k) (hl : Good (g :: t)) :
    gain g t % 2 = 1 := by
  induction t generalizing g with
  | nil =>
    change g = 0 at hl
    subst g
    simp [gain, coeff]
  | cons h t ih =>
    obtain ⟨hadj, hgood⟩ : Adj g h ∧ Good (h :: t) := hl
    have ht := ih h hgood
    unfold gain at ht ⊢
    unfold Adj at hadj
    simp only [coeff, put, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-- In a sum of slot contributions only the two changed summands need correcting. -/
private theorem sum_change_pair (g : Gate k) (f h : Slot k → ℤ)
    (hoff : ∀ i, i ≠ g.castSucc → i ≠ g.succ → f i = h i) :
    (∑ i, f i) = (∑ i, h i) + (f g.castSucc - h g.castSucc) + (f g.succ - h g.succ) := by
  have hne := g.castSucc_lt_succ.ne
  have aux (i : Slot k) : f i = h i + (if i = g.castSucc then f i - h i else 0) +
      (if i = g.succ then f i - h i else 0) := by
    by_cases hi : i = g.castSucc
    · subst i; simp [hne]
    by_cases hi' : i = g.succ
    · subst i; simp [hne.symm]
    simp [hi, hi', hoff i hi hi']
  calc
    (∑ i, f i) = _ := Finset.sum_congr rfl (fun i _ => aux i)
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem sum_put (g : Gate k) (x : Slot k → ℤ) (z : ℤ) :
    (∑ i, put g x z i) = (∑ i, x i) + (2*z - x g.castSucc - x g.succ) := by
  refine (sum_change_pair g (put g x z) x ?_).trans ?_
  · intro i hi hi'; simp [put, hi, hi']
  · simp [put]; ring

private def obs (t : List (Gate k)) (x : Slot k → ℤ) (e : Fin t.length → ℤ) : ℤ :=
  (∑ i, (coeff t i : ℤ) * x i) + ∑ j, (weight t j : ℤ) * e j

private theorem coeff_sum_cons (g : Gate k) (t : List (Gate k)) (x : Slot k → ℤ) (z : ℤ) :
    (∑ i, (coeff (g :: t) i : ℤ) * x i) =
      2 * (∑ i, (coeff t i : ℤ) * put g x z i) +
      (gain g t : ℤ) * (x g.castSucc + x g.succ - 2*z) := by
  refine (sum_change_pair g (fun i => (coeff (g :: t) i : ℤ) * x i)
    (fun i => 2 * ((coeff t i : ℤ) * put g x z i)) ?_).trans ?_
  · intro i hi hi'; simp [coeff, put, hi, hi', mul_assoc]
  · rw [← Finset.mul_sum]
    simp [coeff, gain, put]
    ring

private theorem weight_sum_cons (g : Gate k) (t : List (Gate k))
    (e : Fin (g :: t).length → ℤ) :
    (∑ j, (weight (g :: t) j : ℤ) * e j) = (gain g t : ℤ) * e 0 +
      2 * (∑ j : Fin t.length, (weight t j : ℤ) * e j.succ) := by
  change (∑ j : Fin (t.length + 1), (weight (g :: t) j : ℤ) * e j) = _
  rw [Fin.sum_univ_succ]
  simp [weight, gain, Finset.mul_sum, mul_assoc]

/-- Evaluate the head gate at any trial output `z`. The residual term measures
exactly the failure of the update equation. -/
private theorem obs_cons (g : Gate k) (t : List (Gate k)) (x : Slot k → ℤ)
    (e : Fin (g :: t).length → ℤ) (z : ℤ) :
    obs (g :: t) x e = 2 * obs t (put g x z) (fun j => e j.succ) +
      (gain g t : ℤ) * (x g.castSucc + x g.succ + e 0 - 2*z) := by
  unfold obs
  rw [coeff_sum_cons g t x z, weight_sum_cons]
  ring

/-- At zero observation the odd gain forces exact division by two. -/
private theorem peel {g : Gate k} {t : List (Gate k)} (hl : Good (g :: t))
    (x : Slot k → ℤ) (e : Fin (g :: t).length → ℤ) (hobs : obs (g :: t) x e = 0) :
    ∃ z : ℤ, x g.castSucc + x g.succ + e 0 = 2*z ∧
      obs t (put g x z) (fun j => e j.succ) = 0 := by
  have hstep := obs_cons g t x e 0
  rw [hobs, mul_zero, sub_zero] at hstep
  have hd : (2 : ℤ) ∣ (gain g t : ℤ) * (x g.castSucc + x g.succ + e 0) := by omega
  have hn : ¬ (2 : ℤ) ∣ (gain g t : ℤ) := by
    have := gain_mod_two t g hl
    omega
  obtain ⟨z, hz⟩ := (Int.prime_two.dvd_mul.mp hd).resolve_left hn
  refine ⟨z, hz, ?_⟩
  have hzstep := obs_cons g t x e z
  rw [hobs, hz, sub_self, mul_zero, add_zero] at hzstep
  omega

/-- Two copies of an intermediate value preserve the order of the slots. -/
private theorem monotone_put (g : Gate k) {x : Slot k → ℤ} (hx : Monotone x) {z : ℤ}
    (hl : x g.castSucc ≤ z) (hr : z ≤ x g.succ) : Monotone (put g x z) := by
  intro i j hij
  unfold put
  split_ifs with hi hj hj
  · exact le_rfl
  · refine hr.trans (hx ?_)
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hi hj
    change i.val ≤ j.val at hij
    change g.val + 1 ≤ j.val
    omega
  · refine (hx ?_).trans hl
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hi hj
    change i.val ≤ j.val at hij
    change i.val ≤ g.val
    omega
  · exact hx hij

/-- Decode a zero observation from a nondecreasing, nonpositive row. The final
row is zero, so the word cancels the initial sum of the row. If the initial row
was already zero, no nonzero gate input can have been used. -/
private theorem decode (l : List (Gate k)) (hl : Good l) (x : Slot k → ℤ)
    (e : Fin l.length → ℤ) (hx : Monotone x) (hn : ∀ i, x i ≤ 0)
    (he : ∀ j, -1 ≤ e j ∧ e j ≤ 1) (hobs : obs l x e = 0) :
    (∑ i, x i) + (∑ j, e j) = 0 ∧ ((∀ i, x i = 0) → ∀ j, e j = 0) := by
  induction l generalizing x with
  | nil =>
    have hfirst : x 0 = 0 := by simpa [obs, coeff, Fin.sum_univ_succ] using hobs
    have hall (i : Slot k) : x i = 0 := by
      have := hx (Fin.zero_le i)
      have := hn i
      omega
    exact ⟨by simp [hall], fun _ j => j.elim0⟩
  | cons g t ih =>
    obtain ⟨z, hz, htobs⟩ := peel hl x e hobs
    have hord := hx g.castSucc_le_succ
    obtain ⟨helo, hehi⟩ := he 0
    have hlz : x g.castSucc ≤ z := by omega
    have hzr : z ≤ x g.succ := by omega
    have htn (i : Slot k) : put g x z i ≤ 0 := by
      unfold put
      split
      · exact hzr.trans (hn _)
      · exact hn _
    have hgood : Good t := by
      cases t with
      | nil => trivial
      | cons h t => exact hl.2
    obtain ⟨hsum, hzero⟩ := ih hgood (put g x z) (fun j => e j.succ)
      (monotone_put g hx hlz hzr) htn (fun j => he j.succ) htobs
    constructor
    · have hrow := sum_put g x z
      have hword : (∑ j, e j) = e 0 + ∑ j : Fin t.length, e j.succ := Fin.sum_univ_succ e
      omega
    · intro hxzero
      have hz0 : z = 0 := by
        have := hxzero g.castSucc
        have := hxzero g.succ
        omega
      have he0 : e 0 = 0 := by simpa [hxzero, hz0] using hz
      have htzero (i : Slot k) : put g x z i = 0 := by simp [put, hxzero, hz0]
      exact Fin.cases he0 (hzero htzero)

private theorem carry_nonneg {l : List (Gate k)} (hl : Good l) {a : ℤ} (ha : 0 ≤ a)
    {e : Fin l.length → ℤ} (he : ∀ j, -1 ≤ e j ∧ e j ≤ 1)
    (hclose : (∑ j, (weight l j : ℤ) * e j) = (coeff l 0 : ℤ) * a) :
    (∑ j, e j) = a ∧ (a = 0 → ∀ j, e j = 0) := by
  let x : Slot k → ℤ := fun i => if i = 0 then -a else 0
  have hx : Monotone x := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      simp only [x, if_true]
      split <;> omega
    · have hj : j ≠ 0 := fun hj => hi (le_antisymm (hj ▸ hij) (Fin.zero_le _))
      simp [x, hi, hj]
  have hn (i : Slot k) : x i ≤ 0 := by dsimp only [x]; split_ifs <;> omega
  have hobs : obs l x e = 0 := by simp [obs, x, mul_ite, hclose]
  obtain ⟨hsum, hzero⟩ := decode l hl x e hx hn he hobs
  constructor
  · have hinit : (∑ i, x i) = -a := by simp [x]
    omega
  · intro ha0
    exact hzero (by simp [x, ha0])

theorem charge_of_good {k : ℕ} {l : List (Gate k)} (hl : Good l) : Charge (coeff l 0) (weight l) := by
  intro e a he hclose
  rcases le_or_gt 0 a with ha | ha
  · exact carry_nonneg hl ha he hclose
  · have he' (j : Fin l.length) : -1 ≤ -e j ∧ -e j ≤ 1 := by have := he j; omega
    have hc : (∑ j, (weight l j : ℤ) * (-e j)) = (coeff l 0 : ℤ) * (-a) := by
      simp [Finset.sum_neg_distrib, hclose]
    have hs := (carry_nonneg hl (a := -a) (e := fun j => -e j) (by omega) he' hc).1
    exact ⟨by simpa [Finset.sum_neg_distrib] using hs, by omega⟩

end SumDistinctWalk
