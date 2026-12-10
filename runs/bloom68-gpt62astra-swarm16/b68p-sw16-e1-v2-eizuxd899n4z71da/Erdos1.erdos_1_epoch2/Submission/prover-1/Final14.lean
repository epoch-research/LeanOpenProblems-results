import Submission.DigitLift

/-! # Assembling dyadic rows with small limiting normalized heights. -/

namespace Final14

open Filter Topology Finset Matrix

/-- The limiting small-cofactor formulation of the dyadic counterexample. -/
theorem refute
    (hr : ∀ C : ℝ, 0 < C → ∃ (n : ℕ) (rows : ℕ → Fin (n+1) → ℤ),
      (∀ g v, (∀ i, (v i : ℤ).natAbs < 2^g) → rows g ⬝ᵥ v = 0 → v = 0) ∧
      (∀ i, ∃ L : ℝ, L < C ∧ Tendsto
        (fun g ↦ ((rows g i).natAbs : ℝ) / ((2:ℝ)^g)^n) atTop (𝓝 L))) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) ↦ S.sum id).Injective) →
      N ≠ 0 → C * 2 ^ A.card < N) := by
  classical
  rintro ⟨C, hC, H⟩
  obtain ⟨n, rows, hsep, hlim⟩ := hr C hC
  have hall : ∀ᶠ (g : ℕ) in atTop, ∀ i, ((rows g i).natAbs : ℝ) / ((2:ℝ)^g)^n < C := by
    apply eventually_all.mpr
    intro i
    obtain ⟨l, hl, h⟩ := hlim i
    exact h.eventually_lt_const hl
  obtain ⟨g, hg, hsmall⟩ := (Filter.Eventually.and (eventually_ge_atTop 1) hall).exists
  let M := univ.sup (fun i => (rows g i).natAbs)
  have hMi (i) : (rows g i).natAbs ≤ M := le_sup (f:=fun j => (rows g j).natAbs) (mem_univ i)
  obtain ⟨i, -, hi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun j => (rows g j).natAbs)
  have hM : (M:ℝ) ≤ C * ((2 : ℝ)^g)^n := by
    change M = _ at hi
    rw [hi]
    exact ((div_lt_iff₀ (by positivity)).mp (hsmall i)).le
  obtain ⟨A, hA, hI, hc⟩ := DigitLift.lift_int (g:=g) (rows g) hMi <| by
    intro z hz hzero
    apply hsep g z
    · intro i
      exact_mod_cast (show (((z i).natAbs : ℤ)) < 2^g by simpa only [Int.natCast_natAbs] using hz i)
    · rw [dotProduct_comm, dotProduct]
      exact hzero
  have hnon : A.Nonempty := card_pos.mp (by rw [hc]; exact Nat.mul_pos (by omega) hg)
  obtain ⟨a, ha⟩ := hnon
  have hNz : M * 2 ^ (g-1) ≠ 0 := by
    have hh := mem_Icc.mp (hA ha)
    omega
  have hbad := H _ A ⟨hA, hI⟩ hNz
  rw [hc] at hbad
  apply (not_le_of_gt hbad)
  push_cast
  calc
    (M : ℝ) * 2 ^ (g - 1) ≤ C * ((2:ℝ)^g)^n * 2^g := by
      exact mul_le_mul hM (pow_le_pow_right₀ (by norm_num) (Nat.sub_le g 1)) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_succ, ← pow_mul, Nat.mul_comm g]

end Final14
