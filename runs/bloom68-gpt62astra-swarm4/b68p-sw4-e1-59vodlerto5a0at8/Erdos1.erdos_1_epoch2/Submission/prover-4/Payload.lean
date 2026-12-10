import FormalConjecturesUtil

/-!
# Balancing the signed lifts of dyadic payloads

The only way that a signed dyadic word with a nonzero top digit can have
absolute value at most one is for all its lower digits to oppose the top digit.
Choosing the modular lifts to keep all prefix sums bounded therefore controls
not just one lift, but *every* word of height one.
-/

namespace E1Counter

open Finset

/-- Signed dyadic evaluation, with the least significant digit first. -/
def dyadicWord {r : ℕ} (e : Fin r → ℤ) : ℤ := ∑ i, e i * (2 : ℤ)^i.val

private lemma dyadicWord_snoc {r : ℕ} (e : Fin (r+1) → ℤ) :
    dyadicWord e = dyadicWord (fun i : Fin r => e i.castSucc) + e (Fin.last r) * 2^r := by
  simp [dyadicWord, Fin.sum_univ_castSucc]

private lemma dyadic_mass (r : ℕ) :
    ∑ i : Fin r, (2 : ℤ) ^ i.val = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih => simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih, pow_succ]; ring

/-- Strict box bound for every signed word. -/
lemma abs_dyadicWord_lt {r : ℕ} {e : Fin r → ℤ} (he : ∀ i, |e i| ≤ 1) :
    |dyadicWord e| < (2 : ℤ)^r := by
  have h : |dyadicWord e| ≤ ∑ i : Fin r, (2 : ℤ)^i.val := calc
    |dyadicWord e| ≤ ∑ i, |e i * 2^i.val| := Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := by
      gcongr with i
      rw [abs_mul, abs_of_pos (show 0 < (2 : ℤ)^i.val by positivity)]
      exact mul_le_of_le_one_left (by positivity) (he i)
  rw [dyadic_mass] at h
  omega

private lemma dyadic_saturated {r : ℕ} {e : Fin r → ℤ} (he : ∀i, |e i| ≤ 1)
    (h : dyadicWord e = (2:ℤ)^r - 1) : ∀i, e i = 1 := by
  have hle (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) :
      e i * (2 : ℤ)^i.val ≤ (2:ℤ)^i.val :=
    mul_le_of_le_one_left (by positivity) (abs_le.mp (he i)).2
  have hh := (sum_eq_sum_iff_of_le hle).mp (dyadic_mass r ▸ h)
  intro i
  have := hh i (mem_univ i)
  have hp : 0 < (2 : ℤ)^i.val := by positivity
  exact mul_right_cancel₀ hp.ne' (by simpa using this)

private lemma dyadic_neg_saturated {r : ℕ} {e : Fin r → ℤ} (he : ∀i, |e i| ≤ 1)
    (h : dyadicWord e = 1 - (2:ℤ)^r) : ∀i, e i = -1 := by
  have hneg : dyadicWord (fun i => -(e i)) = (2:ℤ)^r - 1 := by
    simp only [dyadicWord, neg_mul, sum_neg_distrib] at h ⊢
    omega
  have hh := dyadic_saturated (fun i => by simpa only [abs_neg] using he i) hneg
  intro i
  simpa using congrArg Neg.neg (hh i)

/-- A ternary dyadic sum is zero only on the zero word. -/
lemma eq_zero_of_dyadicWord {r : ℕ} {e : Fin r → ℤ} (he : ∀ i, |e i| ≤ 1)
    (hz : dyadicWord e = 0) : e = 0 := by
  induction r with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ r ih =>
    rw [dyadicWord_snoc] at hz
    have hb := abs_lt.mp <| abs_dyadicWord_lt (fun i : Fin r => he i.castSucc)
    have hlast : e (Fin.last r) = 0 := by
      have he1 := abs_le.mp (he (Fin.last r))
      rcases (show e (Fin.last r) = -1 ∨ e (Fin.last r) = 0 ∨ e (Fin.last r) = 1 by omega) with hh|hh|hh <;> simp [hh] at * <;> omega
    have hi := ih (fun i : Fin r => he i.castSucc) (by simpa [hlast] using hz)
    exact funext (Fin.lastCases hlast (fun i => congrFun hi i))

/-- Signed height associated to an oriented integer representative. -/
def orientedLift (p a σ : ℤ) : ℤ := σ * (p + ((σ * a) % p))

private lemma choose_last_sign {p : ℤ} (hp : 0<p) (a x : ℤ) (hx : |x| ≤ 2*p) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |x + orientedLift p a σ| ≤ 2*p ∧
      |orientedLift p a σ| ≤ 2*p := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  by_cases h : x < 0
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> simp only [orientedLift, one_mul, abs_le]
    all_goals have h₁ := Int.emod_nonneg a hp.ne'; have h₂ := Int.emod_lt_of_pos a hp; omega
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> simp only [orientedLift, neg_one_mul, abs_le]
    all_goals have h₁ := Int.emod_nonneg (-a) hp.ne'; have h₂ := Int.emod_lt_of_pos (-a) hp; omega

/-- Choose signs keeping the height of every signed word of absolute dyadic
value at most one bounded by four modulus units. -/
theorem calibratedPayload {r : ℕ} (a : Fin r → ℤ) {p : ℤ} (hp : 0<p) :
    ∃ σ : Fin r → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      |∑ i, orientedLift p (a i) (σ i)| ≤ 2*p ∧
      ∀ (e : Fin r → ℤ), (∀ i, |e i| ≤ 1) → |dyadicWord e| ≤ 1 →
        |∑ i, e i * orientedLift p (a i) (σ i)| ≤ 4*p := by
  induction r with
  | zero => exact ⟨0, fun i => Fin.elim0 i, by simp; omega, by intro; simp; omega⟩
  | succ r ih =>
    obtain ⟨σ, hσ, hbal, hsmall⟩ := ih (fun i : Fin r => a i.castSucc)
    let v (i : Fin r) := orientedLift p (a i.castSucc) (σ i)
    obtain ⟨s, hs, hsbal, hsabs⟩ := choose_last_sign hp (a (Fin.last r)) (∑ i, v i) hbal
    let L := orientedLift p (a (Fin.last r)) s
    let S : Fin (r+1) → ℤ := Fin.lastCases s σ
    refine ⟨S, ?_, ?_, ?_⟩
    · intro i; exact Fin.lastCases (by simpa [S] using hs) (fun i => by simpa [S] using hσ i) i
    · simpa only [Fin.sum_univ_castSucc, S, Fin.lastCases_castSucc, Fin.lastCases_last] using hsbal
    · intro e he hw
      rw [dyadicWord_snoc] at hw
      let f (i : Fin r) := e i.castSucc
      have hf (i : Fin r) : |f i| ≤ 1 := he i.castSucc
      have hb := abs_lt.mp (abs_dyadicWord_lt hf)
      have ht := abs_le.mp (he (Fin.last r))
      have hwl := abs_le.mp hw
      change -(1 : ℤ) ≤ dyadicWord f + _ ∧ dyadicWord f + _ ≤ 1 at hwl
      simp only [Fin.sum_univ_castSucc, S, Fin.lastCases_castSucc, Fin.lastCases_last]
      change |∑ i, f i * v i + _| ≤ _
      rcases (show e (Fin.last r) = -1 ∨ e (Fin.last r) = 0 ∨ e (Fin.last r) = 1 by omega) with hl|hl|hl
      · rw [hl, neg_one_mul] at hwl ⊢
        have hall := dyadic_saturated hf (by omega)
        simpa only [hall, one_mul, ← sub_eq_add_neg] using
          (calc |(∑ i, v i) - L| ≤ |∑ i, v i| + |L| := abs_sub _ _
                _ ≤ 4*p := by linarith)
      · simpa only [hl, zero_mul, add_zero] using
          (hsmall f hf (by simpa only [hl, zero_mul, add_zero] using hw))
      · rw [hl, one_mul] at hwl ⊢
        have hall := dyadic_neg_saturated hf (by omega)
        simp only [hall, neg_one_mul, sum_neg_distrib]
        calc |-(∑ i, v i) + L| ≤ |-(∑ i, v i)| + |L| := abs_add_le ..
             _ ≤ 4*p := by rw [abs_neg]; linarith

end E1Counter
