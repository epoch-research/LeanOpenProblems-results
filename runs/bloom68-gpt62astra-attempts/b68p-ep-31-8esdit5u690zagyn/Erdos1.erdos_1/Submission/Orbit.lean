import FormalConjecturesUtil

/-! Injectivity of integer labels along a finite orbit with good and bad steps. -/

namespace Erdos1Tree

/-- Along an arc of length `n`, let `k` count the bad steps. Each bad step
subtracts `m` from the advance of `c`; if there are none, `f` advances by `n * b`. -/
private theorem orbit_arc {X : Type*} {m b : ℤ} {s : X → X} {g : X → Bool} {c f : X → ℤ}
    (hstep : ∀ x, c (s x) - c x = if g x then b else b - m)
    (hgood : ∀ x, g x = true → f (s x) - f x = b) (x : X) (n : ℕ) :
    ∃ k : ℤ, 0 ≤ k ∧ c (s^[n] x) - c x = n * b - k * m ∧
      (k = 0 → f (s^[n] x) - f x = n * b) := by
  induction n with
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, hc, hf⟩ := ih
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    have hs := hstep (s^[n] x)
    cases hg : g (s^[n] x) with
    | false =>
      simp only [hg, Bool.false_eq_true, if_false] at hs
      refine ⟨k + 1, by omega, ?_, by omega⟩
      linear_combination hs + hc
    | true =>
      simp only [hg, if_true] at hs
      refine ⟨k, hk, ?_, fun h => ?_⟩
      · linear_combination hs + hc
      · linear_combination hgood (s^[n] x) hg + hf h

/-- If `c` advances by `b` modulo the cardinality, a label congruent to `c` modulo
`b` that advances by exactly `b` on every good step is injective. -/
theorem cycle_injective {X : Type*} [Fintype X] (m : ℕ) (b : ℤ)
    (hm : Fintype.card X = m) (hm0 : 0 < m) (hb : 0 < b) (hcp : IsCoprime b (m : ℤ))
    (s : X → X) (g : X → Bool) (c f : X → ℤ)
    (hstep : ∀ x, c (s x) - c x = if g x then b else b - (m : ℤ))
    (hgood : ∀ x, g x = true → f (s x) - f x = b)
    (hcong : ∀ x, f x ≡ c x [ZMOD b]) : Function.Injective f := by
  have arc := orbit_arc hstep hgood
  -- The first `m` iterates have distinct residues of `c` modulo `m`, so cover `X`.
  have covers (x : X) : Function.Surjective (fun i : Fin m => s^[i.val] x) := by
    refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hm]⟩).2
    intro i j hij
    change s^[i.val] x = s^[j.val] x at hij
    obtain ⟨ki, _, hi, _⟩ := arc x i.val
    obtain ⟨kj, _, hj, _⟩ := arc x j.val
    rw [hij] at hi
    have hmod : i.val ≡ j.val [MOD m] := by
      apply Nat.modEq_iff_dvd.2
      apply hcp.symm.dvd_of_dvd_mul_right
      refine ⟨kj - ki, ?_⟩
      linear_combination hi - hj
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hmod
  -- Choose the direction in which `c` does not decrease.
  suffices h : ∀ x y : X, c x ≤ c y → f x = f y → x = y by
    intro x y hxy
    rcases le_total (c x) (c y) with hle | hle
    · exact h x y hle hxy
    · exact (h y x hle hxy.symm).symm
  intro x y hle hxy
  obtain ⟨i, hi⟩ := covers x y
  change s^[i.val] x = y at hi
  obtain ⟨k, hk, hc, hf⟩ := arc x i.val
  rw [hi] at hc hf
  have hmod : c x ≡ c y [ZMOD b] := (hcong x).symm.trans (by rw [hxy]; exact hcong y)
  have hkm : k * (m : ℤ) = i.val * b - (c y - c x) := by linarith only [hc]
  have hdvd : b ∣ k := hcp.dvd_of_dvd_mul_right (by
    rw [hkm]
    exact dvd_sub (dvd_mul_left _ _) hmod.dvd)
  have hlt : k < b := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (m : ℤ) by exact_mod_cast hm0)).1
    calc
      k * (m : ℤ) ≤ i.val * b := by linarith only [hkm, hle]
      _ < (m : ℤ) * b := mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) hb
      _ = _ := mul_comm ..
  -- Thus `k = 0`, so equality of `f` forces the arc itself to have length zero.
  have he := hf (Int.eq_zero_of_dvd_of_nonneg_of_lt hk hlt hdvd)
  rw [hxy, sub_self] at he
  have hi0 : i.val = 0 := by exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right hb.ne'
  simpa [hi0] using hi

end Erdos1Tree
