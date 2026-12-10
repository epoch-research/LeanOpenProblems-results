import FormalConjecturesUtil

/-!
# Transferring an extremal lower bound from geometric scales

`Erdos571.lower_rpow_of_prime_powers` extends an eventual lower bound at
`2 * (p ^ k) ^ b` to all sufficiently large host sizes. The padding step is
`Erdos571.monotone_extremalNumber_of_no_isolates`.
-/

open Filter SimpleGraph

namespace Erdos571

/-- Adding isolated vertices to a host preserves `H`-freeness when `H` has no isolates. -/
theorem free_map_of_no_isolates {V U W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : ∀ v, ∃ w, H.Adj v w) (e : V ↪ U) (hG : H.Free G) : H.Free (G.map e) := by
  rintro ⟨f⟩
  -- Every vertex of the copy is incident to a mapped edge, hence belongs to `range e`.
  have hpre (v : W) : ∃ u, e u = f v := by
    obtain ⟨w, hvw⟩ := hH v
    obtain ⟨u, _, _, hu, _⟩ := (map_adj e G _ _).mp (f.toHom.map_adj hvw)
    exact ⟨u, hu⟩
  choose g hg using hpre
  refine hG ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro v w hvw
    apply (map_adj_apply (f := e)).mp
    simpa only [hg, Copy.toHom_apply] using f.toHom.map_adj hvw
  · intro v w hvw
    apply f.injective
    exact (hg v).symm.trans ((congrArg e hvw).trans (hg w))

/-- For an isolate-free forbidden graph the extremal number is monotone in the host size. -/
theorem monotone_extremalNumber_of_no_isolates {W : Type*} (H : SimpleGraph W)
    (hH : ∀ v, ∃ w, H.Adj v w) : Monotone (fun n => extremalNumber n H) := by
  classical
  intro n m hnm
  change extremalNumber n H ≤ extremalNumber m H
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hG
  let e := Fin.castLEEmb hnm
  calc
    G.edgeFinset.card = (G.map e).edgeFinset.card := by convert! (card_edgeFinset_map e G).symm
    _ ≤ extremalNumber (Fintype.card (Fin m)) H :=
      card_edgeFinset_le_extremalNumber (free_map_of_no_isolates hH e hG)
    _ = _ := by rw [Fintype.card_fin]

/-- Eventually every `n` lies between the scale at some `k ≥ K` and its successor. -/
private theorem eventually_between_scales {p b : ℕ} (hb : 0 < b) (hp : 1 < p) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ k ≥ K, 2 * (p ^ k) ^ b ≤ n ∧ n < (2 * p ^ b) * (p ^ k) ^ b := by
  let B := p ^ b
  have hB : 1 < B := one_lt_pow₀ hp hb.ne'
  refine eventually_atTop.2 ⟨2 * B ^ K, fun n hn => ?_⟩
  have hK : B ^ K ≤ n / 2 :=
    (Nat.le_div_iff_mul_le (by decide)).2 (by simpa only [Nat.mul_comm 2] using hn)
  let k := Nat.log B (n / 2)
  have heq : (p ^ k) ^ b = B ^ k := pow_right_comm p k b
  refine ⟨k, Nat.le_log_of_pow_le hB hK, ?_, ?_⟩
  · rw [heq, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp
      (Nat.pow_log_le_self B ((pow_pos (Nat.zero_lt_of_lt hB) K).trans_le hK).ne')
  · calc
      n < B ^ (k + 1) * 2 :=
        (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_pow_succ_log_self hB _)
      _ = (2 * p ^ b) * (p ^ k) ^ b := by
        rw [heq, pow_succ]
        dsimp [B]
        ac_rfl

/-- A lower bound for the extremal number at the sizes `2 * (p ^ k) ^ b` gives
an asymptotic lower bound with exponent `2 - a / b` at all sizes. The base `p`
need not be prime, and the forbidden graph only needs to be isolate-free. -/
theorem lower_rpow_of_prime_powers {a b p : ℕ} (ha : a ≤ b) (hb : 0 < b) (hp : 1 < p)
    {W : Type*} (H : SimpleGraph W) (hH : ∀ v, ∃ w, H.Adj v w)
    (h : ∀ᶠ k : ℕ in atTop, (p ^ k) ^ (2 * b - a) ≤ extremalNumber (2 * (p ^ k) ^ b) H) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  let s : ℝ := 2 - (a : ℝ) / b
  let C : ℝ := (2 * p ^ b : ℕ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hs : 0 ≤ s := by
    have hab : (a : ℝ) / b ≤ 1 := (div_le_one₀ hbR).2 (by exact_mod_cast ha)
    exact sub_nonneg.mpr (hab.trans (by norm_num))
  have hbs : (b : ℝ) * s = ((2 * b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ 2 * b), Nat.cast_mul, Nat.cast_ofNat]
    dsimp [s]
    field_simp [hbR.ne']
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  refine Asymptotics.isBigO_iff.2 ⟨C ^ s, ?_⟩
  filter_upwards [eventually_between_scales hb hp K] with n hn
  obtain ⟨k, hk, hlo, hhi⟩ := hn
  let q := p ^ k
  have hqn : q ^ (2 * b - a) ≤ extremalNumber n H :=
    (hK k hk).trans (monotone_extremalNumber_of_no_isolates H hH hlo)
  have hnq : (n : ℝ) ≤ C * (q : ℝ) ^ b := by
    dsimp [C, q]
    exact_mod_cast hhi.le
  change ‖(n : ℝ) ^ s‖ ≤ C ^ s * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ s ≤ (C * (q : ℝ) ^ b) ^ s := Real.rpow_le_rpow (Nat.cast_nonneg n) hnq hs
    _ = C ^ s * (q : ℝ) ^ (2 * b - a) := by
      rw [Real.mul_rpow hC (pow_nonneg (Nat.cast_nonneg q) _),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg q), hbs, Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hqn) (Real.rpow_nonneg hC _)

end Erdos571
