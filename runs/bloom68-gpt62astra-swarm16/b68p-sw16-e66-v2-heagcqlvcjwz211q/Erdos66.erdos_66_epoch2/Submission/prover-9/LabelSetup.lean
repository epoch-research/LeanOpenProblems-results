import Submission.LegendreLabels
import Submission.Signs

/-! # Curvature labels for a greedy sign word

Use the first `T` labels of the `(T+1)`-label progression for the greedy word;
prescribe a negative sign at its last label to obtain a nonsquare in the same
residue class of primes. The cutoff is above *twice* the largest label, so
neither an individual label nor a sum of two labels can wrap to zero.
-/

namespace Erdos66.LabelSetup

/-- The field label at index `i`. Indices `< T` are the word, and `T` is the dummy. -/
def a (T p i : ℕ) : ZMod p := (Labels.val (T+1) i : ZMod p)

/-- Ordinary antidiagonals have constant field sums, without any range or primality hypotheses. -/
theorem a_sum_eq {T p : ℕ} (i j i' j' : ℕ) (h : i+j = i'+j') :
    a T p i + a T p j = a T p i' + a T p j' := by
  let k := T+1
  have hs : (Labels.val k i + 1) + (Labels.val k j + 1) =
      (Labels.val k i' + 1) + (Labels.val k j' + 1) := by
    simp only [Labels.val_add_one, ← Nat.mul_add]
    rw [show (i+1)+(j+1) = (i'+1)+(j'+1) by omega]
  have he : Labels.val k i + Labels.val k j = Labels.val k i' + Labels.val k j' := by omega
  simpa only [a, k, Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) he

private theorem val_strictMono (k : ℕ) : StrictMono (Labels.val k) := by
  intro i j hij
  have hs : 0 < Labels.step k := by unfold Labels.step; positivity
  have h := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij) hs
  apply Nat.lt_of_succ_lt_succ
  simpa only [Nat.succ_eq_add_one, Labels.val_add_one] using h

/-- Every ordinary sum of two of the `T+1` labels lies strictly below this cutoff. -/
def cutoff (T : ℕ) : ℕ := 2 * Labels.val (T+1) T + 1

private theorem val_le_last {T i : ℕ} (hi : i < T+1) :
    Labels.val (T+1) i ≤ Labels.val (T+1) T :=
  (val_strictMono (T+1)).monotone (Nat.le_of_lt_succ hi)

private theorem val_lt {T p i : ℕ} (hp : cutoff T ≤ p) (hi : i < T+1) :
    Labels.val (T+1) i < p := by
  unfold cutoff at hp
  have := val_le_last hi
  omega

private theorem cast_ne_zero {p n : ℕ} (hpos : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 :=
  fun h ↦ Nat.not_dvd_of_pos_of_lt hpos hlt ((ZMod.natCast_eq_zero_iff n p).mp h)

theorem a_ne_zero {T p : ℕ} (hp : cutoff T ≤ p) (i : ℕ) (hi : i < T+1) : a T p i ≠ 0 :=
  cast_ne_zero (Labels.val_one_le _ _) (val_lt hp hi)

theorem a_add_ne_zero {T p : ℕ} (hp : cutoff T ≤ p) (i : ℕ) (hi : i < T+1)
    (j : ℕ) (hj : j < T+1) : a T p i + a T p j ≠ 0 := by
  rw [a, a, ← Nat.cast_add]
  apply cast_ne_zero
  · exact Nat.add_pos_left (Labels.val_one_le (T+1) i) _
  · unfold cutoff at hp
    have hi' := val_le_last hi
    have hj' := val_le_last hj
    omega

theorem a_inj {T p : ℕ} (hp : cutoff T ≤ p) (i : ℕ) (hi : i < T+1)
    (j : ℕ) (hj : j < T+1) (he : a T p i = a T p j) : i = j := by
  apply (val_strictMono (T+1)).injective
  exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp he).eq_of_lt_of_lt (val_lt hp hi) (val_lt hp hj)

/-- The conclusions at one prime of the class. Nonvanishing and injectivity include the dummy. -/
structure AtPrime (T p : ℕ) [Fact p.Prime] (σ : ℕ → ℤ) : Prop where
  mod_four : p % 4 = 1
  odd : p % 2 = 1
  ne_zero : ∀ i < T+1, a T p i ≠ 0
  add_ne_zero : ∀ i < T+1, ∀ j < T+1, a T p i + a T p j ≠ 0
  inj : ∀ i < T+1, ∀ j < T+1, a T p i = a T p j → i = j
  chi : ∀ i < T, quadraticChar (ZMod p) (a T p i) = σ i
  dummy : ¬ IsSquare (a T p T)

theorem AtPrime.isOdd {T p : ℕ} [Fact p.Prime] {σ : ℕ → ℤ} (A : AtPrime T p σ) : Odd p :=
  Nat.odd_iff.mpr A.odd

theorem AtPrime.char_ne_two {T p : ℕ} [Fact p.Prime] {σ : ℕ → ℤ} (A : AtPrime T p σ) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  have := A.odd
  omega

/-- One sign word, its reduced residue class, and a threshold valid for all primes of the class. -/
structure Word (T : ℕ) where
  Q : ℕ
  u : ℕ
  P0 : ℕ
  σ : ℕ → ℤ
  Q_ne : Q ≠ 0
  u_ne : u ≠ 0
  coprime : u.Coprime Q
  sign : ∀ i, σ i = 1 ∨ σ i = -1
  bound : ∀ h, (Signs.full σ T h)^4 ≤ 81 * (1 + (2 : ℤ)*T^2*(1+6*T))
  atPrime : ∀ {p : ℕ} [Fact p.Prime], P0 ≤ p → p ≡ u [MOD Q] → AtPrime T p σ

private theorem exists_at_cutoff (T : ℕ) : ∃ w : Word T, w.P0 = cutoff T := by
  obtain ⟨σ, hσ, hb⟩ := Signs.exists_bound T
  let pos (i : ℕ) := decide (i < T ∧ σ i = 1)
  obtain ⟨Q, u, hQ, hu, hclass⟩ := Labels.exists_class_word (T+1) pos
  refine ⟨⟨Q, u+Q, cutoff T, σ, hQ, by omega, Nat.coprime_add_self_left.mpr hu, hσ, hb, ?_⟩, rfl⟩
  intro p _ hp0 hpu
  obtain ⟨hp4, hleg⟩ := hclass p Fact.out (Nat.modEq_add_modulus_iff.mp hpu)
  have hχ (i : ℕ) (hi : i < T+1) : quadraticChar (ZMod p) (a T p i) =
      (if pos i then 1 else -1) := by
    simpa only [legendreSym, Int.cast_natCast, a] using hleg i hi
  refine ⟨hp4, Nat.odd_of_mod_four_eq_one hp4, a_ne_zero hp0, a_add_ne_zero hp0,
    a_inj hp0, ?_, ?_⟩
  · intro i hi
    rcases hσ i with he | he <;> simpa [pos, hi, he] using hχ i (by omega)
  · apply quadraticChar_neg_one_iff_not_isSquare.mp
    simpa [pos] using hχ T (by omega)

/-- A choice of sign word and prime class for any length, including length zero. -/
noncomputable def word (T : ℕ) : Word T := (exists_at_cutoff T).choose

theorem word_P0 (T : ℕ) : (word T).P0 = cutoff T := (exists_at_cutoff T).choose_spec

theorem exists_word (T : ℕ) : Nonempty (Word T) := ⟨word T⟩

/-- There are eligible primes above every requested bound. -/
theorem Word.exists_prime {T : ℕ} (w : Word T) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ w.P0 ≤ p ∧ p ≡ w.u [MOD w.Q] := by
  obtain ⟨p, hlt, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq (max N w.P0) w.Q_ne w.coprime
  exact ⟨p, hp, (le_max_left ..).trans_lt hlt, (le_max_right ..).trans hlt.le, he⟩

end Erdos66.LabelSetup
