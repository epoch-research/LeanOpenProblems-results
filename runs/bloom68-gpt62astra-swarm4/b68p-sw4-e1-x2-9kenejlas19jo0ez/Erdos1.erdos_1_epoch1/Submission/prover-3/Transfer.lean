import Submission.TriGroup
import Submission.StairSmall
import Submission.Zero
import Submission.Scale
import Submission.Digits

/-! # Transfer of balanced-ternary-free finite group codes to distinct subset sums

Pass to the relative labels and their triangular relations. At scale
`s = 2^(r-1) + E`, the staircase perturbation has a saturated integral
normal. Adding its last coordinate to every earlier coordinate makes a
short scalar relation encode a balanced short group relation. -/

namespace E1D

/-- A finite group in which balanced ternary words have no nonzero return
gives a set of positive integers with normalized peak at most six times
`|G| / 2^(d+1)`. -/
theorem transfer {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} (a : Fin (d+1) → G)
    (ha : ∀ x : Fin (d+1) → ℤ, (∀ i, |x i| ≤ 1) → (∑ i, x i) = 0 →
      (∑ i, x i • a i) = 0 → x = 0) :
    ∃ N : ℕ, ∃ A : Finset ℕ, 0 < N ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
      N * 2^(d+1) ≤ 6 * Fintype.card G * 2^A.card := by
  classical
  obtain ⟨H, hH, hpos, hrel, hprod⟩ :=
    exists_tri_rel (fun i : Fin d ↦ a i.castSucc - a (Fin.last d))
  obtain ⟨E, hE⟩ := stair_small H hH hpos
  obtain ⟨S, hS⟩ := stair_exists_large H hH hpos 1 one_pos
  obtain ⟨r, hr, _, hsS, hpow⟩ := exists_dyadic_scale d E S
  let t : ℕ := 2^(r-1)
  let s := t + E
  let P := Fintype.card G
  let B := 3 * (2 * t^d) * P
  obtain ⟨c, _, hsat, hcLast, hcTop⟩ := hS s hsS
  let w : Fin (d+1) → ℤ := Fin.lastCases (motive := fun _ ↦ ℤ) (c (Fin.last d))
    (fun j ↦ c j.castSucc + c (Fin.last d))
  -- The flattened normal has size at most three times the leading term.
  let U : ℝ := (s : ℝ)^d * ∏ i, (H i i : ℝ)
  have hD (i : Fin d) : ((H i i).natAbs : ℝ) = (H i i : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_pos (hpos i)]
  have hdP : ∏ i, (H i i : ℝ) ≤ (P : ℝ) := by
    simpa only [Nat.cast_prod, hD] using (Nat.cast_le (α := ℝ)).mpr hprod
  have hU : U ≤ ↑(2*t^d*P) := by
    have hsd : (s : ℝ)^d ≤ (2*t^d : ℕ) := by exact_mod_cast hpow
    rw [Nat.cast_mul (2*t^d)]
    exact (mul_le_mul_of_nonneg_left hdP (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsd (by positivity))
  have hlast : |(c (Fin.last d) : ℝ)| ≤ 2 * U := by
    simpa only [one_add_one_eq_two, U, mul_assoc] using hcLast
  have htop (i : Fin d) : |(c i.castSucc : ℝ)| ≤ U := by
    simpa only [one_mul, U] using hcTop i
  have hw (i : Fin (d+1)) : (w i).natAbs ≤ B := by
    have h : |(w i : ℝ)| ≤ 3*U := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [w, Fin.lastCases_last]
        linarith [abs_nonneg (c (Fin.last d) : ℝ)]
      · simp only [w, Fin.lastCases_castSucc, Int.cast_add]
        exact (abs_add_le ..).trans (by linarith only [htop j, hlast])
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_natAbs, Int.cast_abs]
    have hh := h.trans (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ) ≤ 3))
    simpa only [B, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hh
  have hbox (x : Fin (d+1) → ℤ) (hx : ∀ i, (x i).natAbs < 2^r)
      (heq : ∑ i, x i * w i = 0) : x = 0 := by
    let y : Fin (d+1) → ℤ := Fin.lastCases (motive := fun _ ↦ ℤ) (∑ i, x i)
      (fun j ↦ x j.castSucc)
    have horth : ∑ i, y i * c i = 0 := by
      rw [Fin.sum_univ_castSucc] at heq ⊢
      simpa only [y, w, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.sum_univ_castSucc x,
        mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, add_assoc] using heq
    obtain ⟨z, hz⟩ := (hsat y).mp horth
    have hz₁ (i : Fin d) : (stairQ H (s : ℤ)).mulVec z i.castSucc = x i.castSucc := by
      simpa only [y, Fin.lastCases_castSucc] using congrFun hz i.castSucc
    have hz₂ : (stairQ H (s : ℤ)).mulVec z (Fin.last d) = ∑ i, x i := by
      simpa only [y, Fin.lastCases_last] using congrFun hz (Fin.last d)
    have hxp : ∀ i, |x i| < 2 * (t : ℤ) := by
      have hscale : 2*t = 2^r := by
        cases r with
        | zero => omega
        | succ k => simp [t, pow_succ, Nat.mul_comm]
      intro i
      have hh := (Nat.cast_lt (α := ℤ)).mpr ((hx i).trans_eq hscale.symm)
      simpa only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_ofNat] using hh
    obtain ⟨h1, h2⟩ := hE t x z hxp hz₁ hz₂
    exact kernel_zero a ha H hH hpos hrel s x z hz₁ hz₂ h1 h2
  obtain ⟨A, hcard, hsub, hinj⟩ := box_to_DSS (Nat.succ_pos d) hr w hw hbox
  have hP : 0 < P := Fintype.card_pos
  have ht : 0 < t := by dsimp [t]; positivity
  exact ⟨t * B, A, by dsimp [B]; positivity, hsub, hinj,
    le_of_eq (by rw [hcard]; exact ratio_scale d r P hr)⟩

end E1D
