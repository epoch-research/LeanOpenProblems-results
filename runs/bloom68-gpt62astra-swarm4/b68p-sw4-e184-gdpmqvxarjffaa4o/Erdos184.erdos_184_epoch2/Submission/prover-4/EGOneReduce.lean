import Submission.EGBase

/-! # Reducing the guest residual to a prescribed scale

Rounding an upper bound for the residual density up to a natural number only changes
its constant factor. Thus a fixed number `k` of degree reductions replaces the exponent
`1` by `r ^ k`, at total cost at most `k * C * n`.
-/

namespace EG.One

/-- One degree reduction, with the same ambient vertex bound for all subgraphs. -/
abbrev RedStep (V : Type*) [DecidableEq V] (C : ℕ) (r : ℝ) : Prop :=
  ∀ (E : Finset (Sym2 V)) (n d : ℕ), simple E → (verts E).card ≤ n → E.card ≤ n * d →
    ∃ F ⊆ E, cost (E \ F) ≤ C * n ∧ (F.card : ℝ) ≤ (C : ℝ) * n * (1 + (d : ℝ)) ^ r

/-- The general degree-reduction hypothesis, independent of its construction. -/
abbrev Red (V : Type*) [DecidableEq V] : Prop :=
  ∃ (C : ℕ) (r : ℝ), 0 < r ∧ r < 1 ∧ RedStep V C r

variable {V : Type*} [DecidableEq V]

/-- Rounding the input density `B * x` up costs at most the constant `B + 2`. -/
private theorem ceil_step (B : ℕ) {x r : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1 + (⌈(B : ℝ) * x⌉₊ : ℝ)) ^ r ≤ ((B : ℝ) + 2) * x ^ r := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hd := (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg B) hx₀)).le
  calc
    (1 + (⌈(B : ℝ) * x⌉₊ : ℝ)) ^ r ≤ (((B : ℝ) + 2) * x) ^ r :=
      Real.rpow_le_rpow (by positivity) (by linarith) hr
    _ = ((B : ℝ) + 2) ^ r * x ^ r := Real.mul_rpow (by positivity) hx₀
    _ ≤ ((B : ℝ) + 2) * x ^ r := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) B]) hr')
      (Real.rpow_nonneg hx₀ _)

/-- Fixed iteration count: the constant `B` is chosen before the graph or its size. -/
private theorem iterate_reduction {C : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (step : RedStep V C r) (k : ℕ) :
    ∃ B : ℕ, ∀ (E : Finset (Sym2 V)) (n : ℕ), simple E → (verts E).card ≤ n →
      E.card ≤ n * n → ∃ F ⊆ E, cost (E \ F) ≤ k * C * n ∧
        (F.card : ℝ) ≤ (n : ℝ) * ((B : ℝ) * ((n : ℝ) + 1) ^ (r ^ k)) := by
  induction k with
  | zero =>
    refine ⟨1, fun E n _ _ he ↦ ⟨E, by rfl, ?_, ?_⟩⟩
    · simpa using (cost_le_card (∅ : Finset (Sym2 V)))
    · have he' : (E.card : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast he
      simpa using he'.trans (mul_le_mul_of_nonneg_left
        (show (n : ℝ) ≤ n + 1 by linarith) (Nat.cast_nonneg n))
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨C * (B + 2), ?_⟩
    intro E n hs hv he
    obtain ⟨G, hGE, hGc, hGsize⟩ := hB E n hs hv he
    let x := ((n : ℝ) + 1) ^ (r ^ k)
    let d := ⌈(B : ℝ) * x⌉₊
    have hx : 1 ≤ x := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (pow_nonneg hr.le _)
    have hGd : G.card ≤ n * d := by
      have h : (G.card : ℝ) ≤ (n : ℝ) * d := hGsize.trans
        (mul_le_mul_of_nonneg_left (Nat.le_ceil ((B : ℝ) * x)) (Nat.cast_nonneg n))
      exact_mod_cast h
    have hvG : verts G ⊆ verts E := Finset.biUnion_subset_biUnion_of_subset_left _ hGE
    obtain ⟨F, hFG, hFc, hFsize⟩ := step G n d (fun z hz ↦ hs z (hGE hz))
      ((Finset.card_le_card hvG).trans hv) hGd
    refine ⟨F, hFG.trans hGE, ?_, ?_⟩
    · rw [← Finset.sdiff_union_sdiff_cancel hGE hFG]
      calc
        cost ((E \ G) ∪ (G \ F)) ≤ cost (E \ G) + cost (G \ F) :=
          cost_union_le (Finset.sdiff_disjoint.mono_right Finset.sdiff_subset)
        _ ≤ k * C * n + C * n := Nat.add_le_add hGc hFc
        _ = (k + 1) * C * n := by ring
    · have hxpow : x ^ r = ((n : ℝ) + 1) ^ (r ^ (k + 1)) := by
        rw [pow_succ, Real.rpow_mul (show 0 ≤ (n : ℝ) + 1 by positivity)]
      calc
        (F.card : ℝ) ≤ (C : ℝ) * n * (1 + (d : ℝ)) ^ r := hFsize
        _ ≤ (C : ℝ) * n * (((B : ℝ) + 2) * x ^ r) :=
          mul_le_mul_of_nonneg_left (ceil_step B hx hr.le hr'.le) (by positivity)
        _ = (n : ℝ) * (↑(C * (B + 2)) * ((n : ℝ) + 1) ^ (r ^ (k + 1))) := by
          rw [hxpow]; push_cast; ring

/-- If `p * t ≤ 1/2`, the density is at most `B * √(2*a)`, hence at most `a`
as soon as `a ≥ 2 * B^2 + 1`. Only the upper bound on `n` is needed. -/
private theorem density_le_scale {n a B p : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hpt : (p : ℝ) * t ≤ 1 / 2) (ha : 2 * B ^ 2 + 1 ≤ a) (hn : n < (2 * a) ^ p) :
    (B : ℝ) * ((n : ℝ) + 1) ^ t ≤ (a : ℝ) := by
  have hn' : (n : ℝ) + 1 ≤ (2 * (a : ℝ)) ^ p := by exact_mod_cast Nat.succ_le_of_lt hn
  have ha' : 1 ≤ 2 * (a : ℝ) := by exact_mod_cast (show 1 ≤ 2 * a by omega)
  calc
    (B : ℝ) * ((n : ℝ) + 1) ^ t ≤ (B : ℝ) * √(2 * (a : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg B)
      calc
        ((n : ℝ) + 1) ^ t ≤ ((2 * (a : ℝ)) ^ p) ^ t := Real.rpow_le_rpow (by positivity) hn' ht
        _ = (2 * (a : ℝ)) ^ ((p : ℝ) * t) := (Real.rpow_natCast_mul (by positivity) p t).symm
        _ ≤ (2 * (a : ℝ)) ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le ha' hpt
        _ = √(2 * (a : ℝ)) := (Real.sqrt_eq_rpow _).symm
    _ ≤ (a : ℝ) := by
      have haB : 2 * (B : ℝ) ^ 2 ≤ (a : ℝ) := by exact_mod_cast (show 2 * B ^ 2 ≤ a by omega)
      apply (sq_le_sq₀ (by positivity) (Nat.cast_nonneg a)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right haB (Nat.cast_nonneg a)]

/-- For any fixed power `p`, reduce to density at most `a` whenever `n < (2*a)^p`
and `a` is large enough. Both constants are uniform in the graph, `n`, and `a`. -/
theorem reduce_to_scale_power (hred : Red V) (p : ℕ) :
    ∃ K a0 : ℕ, ∀ (E : Finset (Sym2 V)) (n a : ℕ), simple E → (verts E).card ≤ n →
      E.card ≤ n * n → a0 ≤ a → n < (2 * a) ^ p →
      ∃ F ⊆ E, cost (E \ F) ≤ K * n ∧ F.card ≤ n * a := by
  obtain ⟨C, r, hr, hr', step⟩ := hred
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r ^ k < (1 / 2 : ℝ) / ((p : ℝ) + 1) :=
    exists_pow_lt_of_lt_one (by positivity) hr'
  have hpt : (p : ℝ) * r ^ k ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (show 0 < (p : ℝ) + 1 by positivity)).mp hk
    linarith [pow_nonneg hr.le k]
  obtain ⟨B, hB⟩ := iterate_reduction hr hr' step k
  refine ⟨k * C, 2 * B ^ 2 + 1, ?_⟩
  intro E n a hs hv he ha hu
  obtain ⟨F, hFE, hFc, hsize⟩ := hB E n hs hv he
  refine ⟨F, hFE, hFc, ?_⟩
  have h : (F.card : ℝ) ≤ (n : ℝ) * a := hsize.trans (mul_le_mul_of_nonneg_left
    (density_le_scale (pow_nonneg hr.le k) hpt ha hu) (Nat.cast_nonneg n))
  exact_mod_cast h

/-- The guest residual at the hundredth-root scale, with a threshold on the scale `a`. -/
theorem reduce_to_scale_a0 (hred : Red V) :
    ∃ K a0 : ℕ, ∀ (E : Finset (Sym2 V)) (n a : ℕ), simple E → (verts E).card ≤ n →
      E.card ≤ n * n → a0 ≤ a → a ^ 100 ≤ n → n < (2 * a) ^ 100 →
      ∃ F ⊆ E, cost (E \ F) ≤ K * n ∧ F.card ≤ n * a := by
  obtain ⟨K, a0, hK⟩ := reduce_to_scale_power hred 100
  exact ⟨K, a0, fun E n a hs hv he ha _ hu ↦ hK E n a hs hv he ha hu⟩

/-- The same guest residual with a threshold on the ambient graph size `n`. -/
theorem reduce_to_scale (hred : Red V) :
    ∃ K n0 : ℕ, ∀ (E : Finset (Sym2 V)) (n a : ℕ), simple E → (verts E).card ≤ n →
      E.card ≤ n * n → n0 ≤ n → a ^ 100 ≤ n → n < (2 * a) ^ 100 →
      ∃ F ⊆ E, cost (E \ F) ≤ K * n ∧ F.card ≤ n * a := by
  obtain ⟨K, a0, hK⟩ := reduce_to_scale_a0 hred
  refine ⟨K, (2 * a0) ^ 100, ?_⟩
  intro E n a hs hv he hn hlo hu
  refine hK E n a hs hv he ?_ hlo hu
  by_contra! h
  exact (not_le_of_gt (hn.trans_lt hu))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h.le) 100)

end EG.One
