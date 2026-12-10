import FormalConjecturesUtil

/-!
# A quadratic identity from common slopes

For a family of bounded vectors indexed by `Fin k`, a collision of the level map
supplies a common direction. After clearing its denominator, the vectors on each
level are affine in the index, so their squared norms have a common quadratic term.
-/

namespace Erdos138.Radix

open Finset

/-- A collision supplies a nonzero direction; if the levels are singletons, any
nonzero bounded direction works. -/
private theorem exists_direction {k m b : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (X : Fin k → Fin m → ℕ) (hX : ∀ (t : Fin k) (i : Fin m), X t i < b)
    (hinj : Function.Injective X) (F : Fin k → ℕ)
    (hslopes : ∀ t u v w : Fin k, F t = F u → F v = F w → ∀ i : Fin m,
      ((v.val : ℤ) - w.val) * ((X t i : ℤ) - X u i) =
        ((t.val : ℤ) - u.val) * ((X v i : ℤ) - X w i)) :
    ∃ (H : ℕ) (V : Fin m → ℤ), 0 < H ∧ H ≤ k ∧
      (∀ i : Fin m, |V i| ≤ (b : ℤ)) ∧ (∃ i : Fin m, V i ≠ 0) ∧
      ∀ t u : Fin k, F t = F u → ∀ i : Fin m,
        (H : ℤ) * ((X t i : ℤ) - X u i) = V i * ((t.val : ℤ) - u.val) := by
  classical
  by_cases hc : ∃ p q : Fin k, q < p ∧ F p = F q
  · obtain ⟨p, q, hqp, hF⟩ := hc
    have hpq : q.val < p.val := hqp
    refine ⟨p.val - q.val, fun i ↦ (X p i : ℤ) - X q i, Nat.sub_pos_of_lt hpq,
      (Nat.sub_le _ _).trans p.isLt.le, ?_, ?_, ?_⟩
    · intro i
      have hp := hX p i
      have hq := hX q i
      change |(X p i : ℤ) - X q i| ≤ (b : ℤ)
      exact abs_le.mpr ⟨by omega, by omega⟩
    · by_contra! he
      apply (ne_of_gt hqp)
      apply hinj
      funext i
      have hi := he i
      omega
    · intro t u htu i
      rw [Nat.cast_sub hpq.le]
      exact (hslopes t u p q htu hF i).trans (mul_comm _ _)
  · have hunique (t u : Fin k) (htu : F t = F u) : t = u := by
      rcases lt_trichotomy t u with h | h | h
      · exact (hc ⟨u, t, h, htu.symm⟩).elim
      · exact h
      · exact (hc ⟨t, u, h, htu⟩).elim
    refine ⟨1, fun _ ↦ 1, by decide, by omega, ?_, ⟨⟨0, by omega⟩, one_ne_zero⟩, ?_⟩
    · intro i
      simpa only [abs_one] using (show (1 : ℤ) ≤ b by exact_mod_cast hb)
    · intro t u htu i
      simp [hunique t u htu]

/-- Choose one representative per occupied level to obtain the affine intercepts. -/
private theorem exists_intercepts {k m b H : ℕ} (hk : 0 < k) (hH : H ≤ k)
    (X : Fin k → Fin m → ℕ) (hX : ∀ (t : Fin k) (i : Fin m), X t i < b)
    (F : Fin k → ℕ) (V : Fin m → ℤ) (hV : ∀ i : Fin m, |V i| ≤ (b : ℤ))
    (hdir : ∀ t u : Fin k, F t = F u → ∀ i : Fin m,
      (H : ℤ) * ((X t i : ℤ) - X u i) = V i * ((t.val : ℤ) - u.val)) :
    ∃ W : ℕ → Fin m → ℤ,
      (∀ (s : ℕ) (i : Fin m), |W s i| ≤ 2 * ((k : ℤ) + 1) * b) ∧
      ∀ (t : Fin k) (i : Fin m), (H : ℤ) * X t i = V i * t.val + W (F t) i := by
  classical
  let rep (s : ℕ) : Fin k := if h : ∃ u : Fin k, F u = s then h.choose else ⟨0, hk⟩
  have hrep (t : Fin k) : F (rep (F t)) = F t := by
    have h : ∃ u : Fin k, F u = F t := ⟨t, rfl⟩
    simpa only [rep, dif_pos h] using h.choose_spec
  let W (s : ℕ) (i : Fin m) : ℤ := (H : ℤ) * X (rep s) i - V i * (rep s).val
  refine ⟨W, ?_, ?_⟩
  · intro s i
    have hH' : (H : ℤ) ≤ k := by exact_mod_cast hH
    have hx : (X (rep s) i : ℤ) ≤ b := by exact_mod_cast (hX (rep s) i).le
    have hr : ((rep s).val : ℤ) ≤ k := by exact_mod_cast (rep s).isLt.le
    calc
      |W s i| ≤ |(H : ℤ) * X (rep s) i| + |V i * (rep s).val| := abs_sub _ _
      _ = (H : ℤ) * X (rep s) i + |V i| * (rep s).val := by
        rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg H) (Int.natCast_nonneg _)),
          abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      _ ≤ (k : ℤ) * b + b * k := add_le_add
        (mul_le_mul hH' hx (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (mul_le_mul (hV i) hr (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      _ ≤ 2 * ((k : ℤ) + 1) * b := by linarith only [Int.natCast_nonneg b]
  · intro t i
    dsimp only [W]
    linear_combination hdir t (rep (F t)) (hrep t).symm i

private theorem abs_sum_bound {m : ℕ} (f : Fin m → ℤ) (C : ℤ)
    (hf : ∀ i : Fin m, |f i| ≤ C) : |∑ i : Fin m, f i| ≤ (m : ℤ) * C := by
  calc
    _ ≤ ∑ i : Fin m, |f i| := abs_sum_le_sum_abs f univ
    _ ≤ _ := by
      simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using
        sum_le_card_nsmul univ (fun i ↦ |f i|) C (fun i _ ↦ hf i)

/-- Common slopes on the fibers of `F` give a quadratic formula for the squared
norm, with a positive leading coefficient independent of the fiber. -/
theorem quadratic_from_slopes (k m b : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (X : Fin k → Fin m → ℕ) (hX : ∀ (t : Fin k) (i : Fin m), X t i < b)
    (hinj : Function.Injective X) (F : Fin k → ℕ)
    (hslopes : ∀ t u v w : Fin k, F t = F u → F v = F w → ∀ i : Fin m,
      ((v.val : ℤ) - w.val) * ((X t i : ℤ) - X u i) =
        ((t.val : ℤ) - u.val) * ((X v i : ℤ) - X w i)) :
    ∃ H U : ℕ, ∃ B D : ℕ → ℤ,
      0 < H ∧ H ≤ k ∧ 0 < U ∧ U ≤ m * b ^ 2 ∧
      (∀ s : ℕ, |B s| ≤ ((10 * (k + 1) ^ 2 * m * b ^ 2 : ℕ) : ℤ)) ∧
      (∀ s : ℕ, |D s| ≤ ((10 * (k + 1) ^ 2 * m * b ^ 2 : ℕ) : ℤ)) ∧
      ∀ t : Fin k, (H : ℤ) ^ 2 * ((∑ i : Fin m, (X t i) ^ 2 : ℕ) : ℤ) =
        (U : ℤ) * (t.val : ℤ) ^ 2 + B (F t) * t.val + D (F t) := by
  classical
  obtain ⟨H, V, hHpos, hHle, hV, hne, hdir⟩ := exists_direction hk hm hb X hX hinj F hslopes
  obtain ⟨W, hW, hline⟩ := exists_intercepts (by omega) hHle X hX F V hV hdir
  let U : ℕ := ∑ i : Fin m, (V i).natAbs ^ 2
  let B (s : ℕ) : ℤ := ∑ i : Fin m, 2 * V i * W s i
  let D (s : ℕ) : ℤ := ∑ i : Fin m, (W s i) ^ 2
  have hUeq : (U : ℤ) = ∑ i : Fin m, (V i) ^ 2 := by
    simp only [U, Nat.cast_sum, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hUpos : 0 < U := by
    obtain ⟨i, hi⟩ := hne
    exact sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨i, mem_univ i, pow_pos (Int.natAbs_pos.mpr hi) 2⟩
  have hUle : U ≤ m * b ^ 2 := by
    calc
      U ≤ ∑ _i : Fin m, b ^ 2 := by
        apply sum_le_sum
        intro i _
        apply Nat.pow_le_pow_left
        have hi : ((V i).natAbs : ℤ) ≤ b := (Int.natCast_natAbs _).le.trans (hV i)
        exact_mod_cast hi
      _ = m * b ^ 2 := by simp
  -- The uniform bound `L` covers both factors of every coefficient summand.
  let L : ℤ := 2 * ((k : ℤ) + 1) * b
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have h2V (i : Fin m) : |2 * V i| ≤ L := by
    calc
      |2 * V i| = 2 * |V i| := by rw [abs_mul]; norm_num
      _ ≤ 2 * (b : ℤ) := mul_le_mul_of_nonneg_left (hV i) (by decide)
      _ ≤ L := by
        dsimp only [L]
        linarith only [mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg b)]
  have hC : (m : ℤ) * L ^ 2 ≤ ((10 * (k + 1) ^ 2 * m * b ^ 2 : ℕ) : ℤ) := by
    dsimp only [L]
    push_cast
    calc
      _ = 4 * (((k : ℤ) + 1) ^ 2 * m * (b : ℤ) ^ 2) := by ring
      _ ≤ 10 * (((k : ℤ) + 1) ^ 2 * m * (b : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by decide) (by positivity)
      _ = _ := by ring
  refine ⟨H, U, B, D, hHpos, hHle, hUpos, hUle, ?_, ?_, ?_⟩
  · intro s
    refine (abs_sum_bound (fun i ↦ 2 * V i * W s i) (L ^ 2) ?_).trans hC
    intro i
    rw [abs_mul, sq]
    exact mul_le_mul (h2V i) (hW s i) (abs_nonneg _) hL
  · intro s
    refine (abs_sum_bound (fun i ↦ (W s i) ^ 2) (L ^ 2) ?_).trans hC
    intro i
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hW s i) 2
  · intro t
    simp only [B, D, hUeq, Nat.cast_sum, Nat.cast_pow, mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    calc
      (H : ℤ) ^ 2 * (X t i : ℤ) ^ 2 = ((H : ℤ) * X t i) ^ 2 := (mul_pow _ _ _).symm
      _ = _ := by rw [hline t i]; ring

end Erdos138.Radix
