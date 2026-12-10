import Submission.RowBound

/-! # Reduction of the arithmetic sum problem to the cubic matrix bound -/

namespace E126

open Finset

private def qred (x y : ℕ) : ℕ := (x+y)/x.gcd y

private lemma qred_comm (x y : ℕ) : qred x y = qred y x := by
  simp [qred, Nat.gcd_comm, add_comm]

private lemma qred_mul_gcd (x y : ℕ) : qred x y * x.gcd y = x+y :=
  Nat.div_mul_cancel (dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))

private lemma qred_one_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : 1 < qred x y := by
  have h1 : x.gcd y ≤ x := Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)
  have h2 : x.gcd y ≤ y := Nat.le_of_dvd hy (Nat.gcd_dvd_right _ _)
  show 2 ≤ (x+y)/(x.gcd y)
  rw [Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left y hx)]
  omega

/-- An elementary multiplicative triangle inequality for reduced heights. -/
private lemma qred_triangle {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    qred x z ≤ qred x y * qred z y := by
  let e := x.gcd y; let d := z.gcd y
  have hdv : e*d ∣ y * (x.gcd z) := by
    rw [← Nat.gcd_mul_left y x z]
    apply Nat.dvd_gcd
    · rw [Nat.mul_comm y x]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  have hed : 0 < e*d := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) (Nat.gcd_pos_of_pos_left _ hz)
  apply Nat.le_of_mul_le_mul_right (c:=e*d) _ hed
  calc
    _ ≤ qred x z * (y * (x.gcd z)) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hy (Nat.gcd_pos_of_pos_left _ hx)) hdv)
    _ = (x+z)*y := by rw [mul_comm y (x.gcd z), ← mul_assoc, qred_mul_gcd]
    _ ≤ (x+y)*(z+y) := by nlinarith only [Nat.zero_le (x*z), Nat.zero_le (y*y)]
    _ = (qred x y * qred z y) * (e*d) := by rw [mul_mul_mul_comm, qred_mul_gcd, qred_mul_gcd]

theorem cardinal_from_kernels (A S : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (localize : ∀ M : ℕ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b)/(a.gcd b) ≤ M) → (0 < M) →
      ∃ K : ℕ → Matrix A A ℝ, (∀ p ∈ S, (K p).PosSemidef) ∧
        (∀ p ∈ S, ∀ i, K p i i ≤ Real.log M) ∧
        (∀ a b : A, a ≠ b → -Real.log M ≤ (∑ p ∈ S, K p a b) ∧ (∑ p ∈ S, K p a b) ≤ 0) ∧
        (∀ a b : A, a ≠ b → Real.log (((a:ℕ)+(b:ℕ))/((a:ℕ).gcd b) : ℕ) / 4 ≤ ∑ p ∈ S, |K p a b|)) :
    A.card ≤ 128*(S.card+1)^5 := by
  classical
  by_cases hc : 1 < A.card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hc
    have hn : A.offDiag.Nonempty := ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩⟩
    obtain ⟨⟨x,z⟩,hxz,hmax⟩ := Finset.exists_max_image A.offDiag (fun t ↦ qred t.1 t.2) hn
    obtain ⟨hx,hz,hneq⟩ := Finset.mem_offDiag.mp hxz
    let M := qred x z
    have hM : 1 < M := qred_one_lt (hpos _ hx) (hpos _ hz)
    have hlim (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hn : i ≠ j) : qred i j ≤ M :=
      hmax (i,j) (Finset.mem_offDiag.mpr ⟨hi,hj,hn⟩)
    obtain ⟨K, hPSD, hdiag, hoff, hD⟩ := localize M hlim (by omega)
    let D (i j : A) : ℝ := if i=j then 0 else Real.log (qred i j)
    have hD0 (i j : A) : 0 ≤ D i j := by dsimp [D]; split <;> simp [Real.log_natCast_nonneg]
    have hs (i j : A) : D i j = D j i := by simp [D, eq_comm, qred_comm]
    have he : ∃ u v : A, D u v = Real.log M := by
      exact ⟨⟨x,hx⟩, ⟨z,hz⟩, by simp [D, hneq, M]⟩
    have tri (i j k : A) : D i k ≤ D i j + D k j := by
      by_cases hik : i=k
      · subst k
        have h0 : D i i = 0 := by simp [D]
        rw [h0]; exact add_nonneg (hD0 i j) (hD0 i j)
      by_cases hij : i=j
      · subst j; simp [D, Ne.symm hik, hik, qred_comm]
      by_cases hkj : k=j
      · subst j; simp [D, hik]
      simp only [D, if_neg hik, if_neg hij, if_neg hkj]
      have hlt (a b : A) : 0 < (qred a b : ℝ) := by
        exact_mod_cast (zero_lt_one.trans (qred_one_lt (hpos _ a.property) (hpos _ b.property)))
      rw [← Real.log_mul (hlt i j).ne' (hlt k j).ne']
      exact Real.log_le_log (hlt i k) (by exact_mod_cast qred_triangle (hpos _ i.property) (hpos _ j.property) (hpos _ k.property))
    have t := cubic_row_bound S K D (Real.log_pos (by exact_mod_cast hM)) he tri hPSD hdiag
      (fun i j hn ↦ (hoff i j hn).2) ?hD
    case hD =>
      intro i j
      by_cases h : i=j
      · simp [D, h]; positivity
      · simpa [D, h, qred] using hD i j h
    rw [Fintype.card_coe] at t
    apply t.trans (Nat.mul_le_mul_left 128 _)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
  · have h1 : 1 ≤ (S.card+1)^5 := Nat.succ_le_of_lt (pow_pos (by omega) 5)
    omega

end E126
