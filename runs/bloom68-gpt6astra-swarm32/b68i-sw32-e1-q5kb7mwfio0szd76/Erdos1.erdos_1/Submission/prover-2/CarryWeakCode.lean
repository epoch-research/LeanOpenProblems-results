import FormalConjecturesUtil

/-!
# Carry successors give fixed-grade modular codes

An abstract lemma for a finite binary-weight construction. Neither theorem from
`Submission.Spec` is imported or used. A successor that adds `q`, possibly
subtracting `L`, and raises grade on non-wrapping steps makes the pair
(weight modulo `q`, grade) injective, provided weight modulo `L` is injective.
-/

namespace CarryWeakCode

/-- Telescoping the carry equation, retaining the total number of wraps and
its zero-wrap implication for the grade. No finiteness hypothesis is needed. -/
theorem iterate_carry {X : Type*} (wt grade : X → ℕ) (next : X → X)
    (wrap : X → Bool) (L q : ℕ)
    (hstep : ∀ x, wt (next x) + L * (wrap x).toNat = wt x + q)
    (hgrade : ∀ x, wrap x = false → grade (next x) = grade x + 1)
    (k : ℕ) (x : X) :
    ∃ r : ℕ, wt (next^[k] x) + L * r = wt x + k * q ∧
      (r = 0 → grade (next^[k] x) = grade x + k) := by
  induction k with
  | zero =>
      exact ⟨0, by simp, by simp⟩
  | succ k ih =>
      obtain ⟨r, hr, hg⟩ := ih
      refine ⟨r + (wrap (next^[k] x)).toNat, ?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        have hs := hstep (next^[k] x)
        nlinarith
      · intro hz
        have hr0 : r = 0 := by omega
        have hw0 : (wrap (next^[k] x)).toNat = 0 := by omega
        have hw : wrap (next^[k] x) = false := Bool.toNat_eq_zero.mp hw0
        rw [Function.iterate_succ_apply', hgrade _ hw, hg hr0]
        omega

/-- Ordered form of the modular-code conclusion. -/
theorem eq_of_mod_eq_grade_eq_of_le {X : Type*}
    (wt grade : X → ℕ) (next : X → X) (wrap : X → Bool) (L q : ℕ)
    (hL : 0 < L)
    (hstep : ∀ x, wt (next x) + L * (wrap x).toNat = wt x + q)
    (hgrade : ∀ x, wrap x = false → grade (next x) = grade x + 1)
    (hinj : Function.Injective (fun x => wt x % L))
    {x y : X} (hmod : wt x % q = wt y % q)
    (heqgrade : grade x = grade y) (hle : wt x ≤ wt y) : x = y := by
  have hd : wt x / q ≤ wt y / q := Nat.div_le_div_right hle
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  have hweights : wt y = wt x + k * q := by
    have hx := Nat.mod_add_div (wt x) q
    have hy := Nat.mod_add_div (wt y) q
    rw [hk] at hy
    nlinarith
  obtain ⟨r, hr, hg⟩ := iterate_carry wt grade next wrap L q hstep hgrade k x
  have hmodL : wt (next^[k] x) % L = wt y % L := by
    rw [← hweights] at hr
    have hm := congrArg (fun z : ℕ => z % L) hr
    simpa only [Nat.add_mul_mod_self_left] using hm
  have hiter : next^[k] x = y := hinj hmodL
  have hr0 : r = 0 := by
    rw [hiter, ← hweights] at hr
    have hmul : L * r = 0 := by omega
    exact (Nat.mul_eq_zero.mp hmul).resolve_left (Nat.ne_of_gt hL)
  have hg' := hg hr0
  rw [hiter] at hg'
  have hk0 : k = 0 := by omega
  simpa only [hk0, Function.iterate_zero, id_eq] using hiter

/-- The carry successor makes (weight modulo `q`, grade) injective. -/
theorem injective_mod_grade {X : Type*} (wt grade : X → ℕ) (next : X → X)
    (wrap : X → Bool) (L q : ℕ) (hL : 0 < L)
    (hstep : ∀ x, wt (next x) + L * (wrap x).toNat = wt x + q)
    (hgrade : ∀ x, wrap x = false → grade (next x) = grade x + 1)
    (hinj : Function.Injective (fun x => wt x % L)) :
    Function.Injective (fun x => (wt x % q, grade x)) := by
  intro x y h
  have hm : wt x % q = wt y % q := congrArg Prod.fst h
  have hg : grade x = grade y := congrArg Prod.snd h
  rcases le_total (wt x) (wt y) with hle | hle
  · exact eq_of_mod_eq_grade_eq_of_le wt grade next wrap L q hL hstep hgrade hinj hm hg hle
  · exact (eq_of_mod_eq_grade_eq_of_le wt grade next wrap L q hL hstep hgrade hinj
      hm.symm hg.symm hle).symm

/-- Boolean-mask to finite-subset interface for weak modular codes. -/
theorem finset_weak_of_bool_weak {I : Type*} [Fintype I]
    (w : I → ℕ) (q : ℕ)
    (hinj : Function.Injective (fun x : I → Bool =>
      ((∑ i, if x i then w i else 0) % q, ∑ i, if x i then 1 else 0))) :
    ∀ s t : Finset I, s.card = t.card → (s.sum w) % q = (t.sum w) % q → s = t := by
  classical
  intro s t hc hs
  let x : I → Bool := fun i => decide (i ∈ s)
  let y : I → Bool := fun i => decide (i ∈ t)
  have hwx : (∑ i, if x i then w i else 0) = s.sum w := by simp [x]
  have hwy : (∑ i, if y i then w i else 0) = t.sum w := by simp [y]
  have hgx : (∑ i, if x i then 1 else 0 : ℕ) = s.card := by simp [x]
  have hgy : (∑ i, if y i then 1 else 0 : ℕ) = t.card := by simp [y]
  have hxy : x = y := hinj (by simp only [hwx, hwy, hgx, hgy, hs, hc])
  ext i
  have hi := congrFun hxy i
  simpa [x, y] using hi

/-- Reducing each coordinate modulo `q` does not change the modular code. -/
theorem finset_weak_mod_weights {I : Type*} (w : I → ℕ) (q : ℕ)
    (h : ∀ s t : Finset I, s.card = t.card →
      (s.sum w) % q = (t.sum w) % q → s = t) :
    ∀ s t : Finset I, s.card = t.card →
      (s.sum (fun i => w i % q)) % q = (t.sum (fun i => w i % q)) % q → s = t := by
  intro s t hc hs
  apply h s t hc
  exact (Finset.sum_nat_mod s q w).trans (hs.trans (Finset.sum_nat_mod t q w).symm)

end CarryWeakCode
