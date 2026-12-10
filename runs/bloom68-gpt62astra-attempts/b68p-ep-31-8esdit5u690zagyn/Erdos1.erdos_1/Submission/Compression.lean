import Submission.Tree

/-! Small harmonic lifts of the canonical tree weights. -/

namespace Erdos1Tree

/-- The root-to-size estimate, with its denominator cleared. -/
private theorem q_rate (h : ℕ) : ((h : ℤ) + 4) * q h ≤ 2 * (M h : ℤ) := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hd : 0 ≤ 2 * (M h : ℤ) - q h := by linarith [(q_bounds h).1, (q_bounds h).2]
    rw [Nat.cast_succ, q_succ, M_succ]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right ih hd, sq_nonneg (q h)]

private theorem q_rate_of_le {n h : ℕ} (hn : n ≤ h) : (n : ℤ) * q h ≤ 2 * (M h : ℤ) := by
  refine le_trans ?_ (q_rate h)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ h + 4 by omega)) (q_bounds h).1.le

/-- A harmonic lift with prescribed root and a common constraint on all labels. -/
private def LiftWith {h : ℕ} (a : V h → ℤ) (b t : ℤ) (P : ℤ → Prop) : Prop :=
  ∃ f : V h → ℤ, Harmonic h f ∧ f (root h) = t ∧
    (∀ i, f i ≡ a i [ZMOD b]) ∧ ∀ i, P (f i)

private theorem lift_join {h : ℕ} {a : V (h + 1) → ℤ} {b t u v : ℤ} {P : ℤ → Prop}
    (ht : t ≡ a (root (h + 1)) [ZMOD b]) (hP : P t) (huv : u + v = 2 * t)
    (hl : LiftWith (fun i : V h => a (left i)) b u P)
    (hr : LiftWith (fun i : V h => a (right i)) b v P) : LiftWith a b t P := by
  obtain ⟨l, hl, hlu, hlc, hlP⟩ := hl
  obtain ⟨r, hr, hrv, hrc, hrP⟩ := hr
  refine ⟨join t l r, ⟨?_, hl, hr⟩, rfl, ?_, ?_⟩
  · change l (root h) + r (root h) = 2 * t
    rwa [hlu, hrv]
  · rintro (⟨⟩ | (i | i))
    · exact ht
    · exact hlc i
    · exact hrc i
  · rintro (⟨⟩ | (i | i))
    · exact hP
    · exact hlP i
    · exact hrP i

/-- Below a cut root, round each right increment modulo `b` and use its negative on
the left. The absolute value grows by at most `b` per level. -/
private theorem rounded_lift {h : ℕ} {a : V h → ℤ} (ha : Harmonic h a)
    {b t : ℤ} (hb : 0 < b) (ht : t ≡ a (root h) [ZMOD b]) {P : ℤ → Prop}
    (hP : ∀ z : ℤ, |z| ≤ |t| + (h : ℤ) * b → P z) : LiftWith a b t P := by
  induction h generalizing t with
  | zero =>
    refine ⟨fun _ => t, trivial, rfl, ?_, fun _ => hP _ (by simp)⟩
    intro i
    cases i
    exact ht
  | succ h ih =>
    obtain ⟨heq, haL, haR⟩ := ha
    let e := (a (right (root h)) - a (root (h + 1))) % b
    have he : e ≡ a (right (root h)) - a (root (h + 1)) [ZMOD b] := Int.mod_modEq _ _
    have heabs : |e| ≤ b := by
      rw [abs_of_nonneg (Int.emod_nonneg _ hb.ne')]
      exact (Int.emod_lt_of_pos _ hb).le
    have hL : t - e ≡ a (left (root h)) [ZMOD b] := by
      calc
        t - e ≡ a (root (h + 1)) - (a (right (root h)) - a (root (h + 1))) [ZMOD b] := ht.sub he
        _ = _ := by linarith only [heq]
    have hR : t + e ≡ a (right (root h)) [ZMOD b] := by
      simpa only [add_sub_cancel] using ht.add he
    have hbnd : 0 ≤ (h : ℤ) * b := mul_nonneg (Int.natCast_nonneg h) hb.le
    rw [Nat.cast_succ, add_mul, one_mul] at hP
    apply lift_join ht (hP _ (by omega)) (u := t - e) (v := t + e) (by ring)
    · apply ih haL hL
      intro z hz
      exact hP z (by linarith only [hz, abs_sub t e, heabs])
    · apply ih haR hR
      intro z hz
      exact hP z (by linarith only [hz, abs_add_le t e, heabs])

/-- Above the cut, the current subtree is `s * w h` with `s * M h ≤ A`. Thus
`k` times each retained root is at most `2 * A`. Below the cut the rounding
costs at most `k * b`, or `k² * b` in the same units. -/
private theorem cut_lift {k h : ℕ} (hk : k ≤ h) {s A b : ℤ} (hs : 0 ≤ s)
    (hcap : s * (M h : ℤ) ≤ A) (hb : 0 < b) :
    LiftWith (fun i => s * w h i) b (s * q h)
      (fun z => (k : ℤ) * |z| ≤ 2 * A + (k : ℤ) ^ 2 * b) := by
  have root_bound {j : ℕ} (hj : k ≤ j) {c : ℤ} (hc : 0 ≤ c) (hcA : c * (M j : ℤ) ≤ A) :
      (k : ℤ) * |c * q j| ≤ 2 * A := by
    rw [abs_of_nonneg (mul_nonneg hc (q_bounds j).1.le), mul_left_comm]
    calc
      c * ((k : ℤ) * q j) ≤ c * (2 * (M j : ℤ)) := mul_le_mul_of_nonneg_left (q_rate_of_le hj) hc
      _ = 2 * (c * (M j : ℤ)) := mul_left_comm ..
      _ ≤ _ := by gcongr
  induction h, hk using Nat.le_induction generalizing s with
  | base =>
    apply rounded_lift (harmonic_mul s (harmonic_w k)) hb (by simp)
    intro z hz
    linarith only [mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg k), root_bound (le_refl k) hs hcap]
  | succ h hkh ih =>
    let l := s * (2 * ((M h : ℤ) - q h))
    let r := s * (2 * (M h : ℤ))
    have hl : 0 ≤ l := mul_nonneg hs (mul_nonneg (by decide) (sub_nonneg.mpr (q_bounds h).2.le))
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hlr : l ≤ r := by
      dsimp [l, r]
      gcongr
      linarith [(q_bounds h).1]
    have hR : r * (M h : ℤ) ≤ A := by
      calc
        r * (M h : ℤ) = s * (M (h + 1) : ℤ) := by rw [M_succ]; push_cast; dsimp [r]; ring
        _ ≤ A := hcap
    have hL := (mul_le_mul_of_nonneg_right hlr (Int.natCast_nonneg (M h))).trans hR
    refine lift_join (u := l * q h) (v := r * q h) (by simp) ?_ ?_ ?_ ?_
    · exact (root_bound (Nat.le_succ_of_le hkh) hs hcap).trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hb.le))
    · dsimp [l, r]
      rw [q_succ]; ring
    · simpa only [w_left, l, mul_assoc] using ih hl hL
    · simpa only [w_right, r, mul_assoc] using ih hr hR

/-- A harmonic lift of the canonical congruence classes, with all labels small
relative to the number of bit configurations. -/
theorem small_lift (C : ℝ) (hC : 0 < C) :
    ∃ (h : ℕ) (f : V h → ℤ), Harmonic h f ∧ f (root h) = q h ∧
      (∀ i, f i ≡ w h i [ZMOD q h]) ∧ (∀ i, ((|f i| : ℤ) : ℝ) ≤ C * (M h : ℝ)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / C)
  have hk0 : 0 < (k : ℝ) := (by positivity : 0 < 4 / C).trans hk
  have hkC : 4 ≤ (k : ℝ) * C := ((div_lt_iff₀ hC).mp hk).le
  -- With this height both the retained roots and the rounding error cost at most `2 * M H / k`.
  let H := k ^ 2 + k
  obtain ⟨f, hf, hroot, hcong, hbound⟩ :=
    cut_lift (show k ≤ H from Nat.le_add_left ..) (s := 1) (A := (M H : ℤ))
      (by decide) (by simp) (q_bounds H).1
  refine ⟨H, f, hf, by simpa using hroot, by simpa only [one_mul] using hcong, ?_⟩
  intro i
  have herr : (k : ℤ) ^ 2 * q H ≤ 2 * (M H : ℤ) := by
    simpa only [Nat.cast_pow] using q_rate_of_le (show k ^ 2 ≤ H from Nat.le_add_right ..)
  have hsize : (k : ℤ) * |f i| ≤ 4 * (M H : ℤ) := by linarith only [hbound i, herr]
  apply (mul_le_mul_iff_right₀ hk0).mp
  calc
    _ ≤ 4 * (M H : ℝ) := by exact_mod_cast hsize
    _ ≤ ((k : ℝ) * C) * (M H : ℝ) := mul_le_mul_of_nonneg_right hkC (Nat.cast_nonneg _)
    _ = _ := mul_assoc ..

end Erdos1Tree
