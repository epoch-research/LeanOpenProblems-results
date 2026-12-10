import Submission.Flattening

/-!
# The abstract polynomial cardinal bound

A family of ultrametric similarities with negative signed off-diagonal sum
and conditionally negative cut sum has polynomially bounded cardinality.
The proof uses centered-row estimates, simultaneous flattening, the weak
triangle inequality, and an elementary weighted-sign spherical bound.
-/

namespace SumPrime

open scoped BigOperators
open AbstractHelpers

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

namespace AbstractHelpers

omit [Fintype ι] [Fintype σ] in
lemma cut_nonneg_le (e : ι → ℝ) (Q : ι → ι → ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (i j : ι) :
    0 ≤ cut e Q i j ∧ cut e Q i j ≤ Q i j := by
  classical
  unfold cut
  split_ifs <;> simp [hQ i j]

omit [Fintype ι] [Fintype σ] in
lemma cut_symm (e : ι → ℝ) (Q : ι → ι → ℝ)
    (hQ : ∀ i j, Q i j = Q j i) (i j : ι) :
    cut e Q i j = cut e Q j i := by
  classical
  simp only [cut, hQ i j, eq_comm]

omit [Fintype ι] in
/-- Strict negativity of the signed sum controls each individual off-diagonal
kernel by the cut sum, not merely by twice that sum. -/
lemma cut_controls_offdiag (Q : σ → ι → ι → ℝ) (e : σ → ι → ℝ)
    (hQ : ∀ p i j, 0 ≤ Q p i j)
    (he : ∀ p i, e p i = 1 ∨ e p i = -1)
    (hB : ∀ i j, i ≠ j → (∑ p, e p i * e p j * Q p i j) < 0) :
    ∀ i j, i ≠ j →
      0 < (∑ p, cut (e p) (Q p) i j) ∧
      ∀ p, Q p i j ≤ ∑ q, cut (e q) (Q q) i j := by
  classical
  intro i j hij
  let E : ℝ := ∑ p, if e p i = e p j then Q p i j else 0
  let C : ℝ := ∑ p, cut (e p) (Q p) i j
  have hE : 0 ≤ E := Finset.sum_nonneg fun p _ => by
    split_ifs <;> simp [hQ p i j]
  have hrel : (∑ p, e p i * e p j * Q p i j) = E - C := by
    rw [show E - C = ∑ p,
        ((if e p i = e p j then Q p i j else 0) - cut (e p) (Q p) i j) from
      (Finset.sum_sub_distrib _ _).symm]
    apply Finset.sum_congr rfl
    intro p hp
    rcases he p i with hi | hi <;> rcases he p j with hj | hj <;>
      norm_num [cut, hi, hj]
  have hEC : E < C := by have h := hB i j hij; rw [hrel] at h; linarith
  refine ⟨lt_of_le_of_lt hE hEC, ?_⟩
  intro p
  by_cases hp : e p i = e p j
  · have hsingle : Q p i j ≤ E := by
      have h := Finset.single_le_sum
        (f := fun q => if e q i = e q j then Q q i j else 0)
        (fun q _ => by split_ifs <;> simp [hQ q i j]) (Finset.mem_univ p)
      simpa only [if_pos hp] using h
    exact hsingle.trans hEC.le
  · have hsingle : cut (e p) (Q p) i j ≤ C :=
      Finset.single_le_sum (fun q _ => (cut_nonneg_le (e q) (Q q) (hQ q) i j).1)
        (Finset.mem_univ p)
    change Q p i j ≤ C
    simpa only [cut, if_neg hp] using hsingle

omit [Fintype ι] in
/-- A subset larger than the number of kernels cannot have small cut diameter.
Only the weak triangle inequality is needed, so no Euclidean realization of
the conditionally negative kernel is used. -/
theorem large_subset_diameter (hs : 1 ≤ Fintype.card σ)
    (Q : σ → ι → ι → ℝ) (hQ : ∀ p, Ultra (Q p)) (C : ι → ι → ℝ)
    (hsym : ∀ i j, C i j = C j i) (hdiag : ∀ i, C i i = 0)
    (htri : ∀ i j k, C i k ≤ 2 * C i j + 2 * C j k)
    (hsum : ∀ i j, C i j ≤ ∑ p, Q p i j)
    (hoff : ∀ p i j, i ≠ j → Q p i j ≤ C i j)
    (hdiam : ∃ a b, C a b = 1) (U : Finset ι)
    (hU : Fintype.card σ < U.card) :
    ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ 1 / (16 * (Fintype.card σ : ℝ)) ≤ C i j := by
  classical
  let s : ℝ := Fintype.card σ
  let d : ℝ := 1 / (16 * s)
  have hs' : 1 ≤ s := by change (1 : ℝ) ≤ (Fintype.card σ : ℝ); exact_mod_cast hs
  have hsp : 0 < s := by linarith
  have hdp : 0 < d := by dsimp [d]; positivity
  have hsd : s * d = 1 / 16 := by dsimp [d]; field_simp
  have hd : d ≤ 1 / 16 := by nlinarith
  by_contra! hsmall
  have hsmall' : ∀ i ∈ U, ∀ j ∈ U, C i j < d := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      rw [hdiag]
      exact hdp
    · exact hsmall i hi j hj hij
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨a, b, hab⟩ := hdiam
  have hexk : ∃ k, 1 / 4 ≤ C u k := by
    by_cases ha : 1 / 4 ≤ C u a
    · exact ⟨a, ha⟩
    · have ht := htri a u b
      rw [hab, hsym a u] at ht
      exact ⟨b, by linarith⟩
  obtain ⟨k, hk⟩ := hexk
  have hhigh : ∀ i ∈ U, s * d < C i k := by
    intro i hi
    have ht := htri u i k
    have hsmallui := hsmall' u hu i hi
    rw [hsd]
    linarith
  have hex : ∀ i : U, ∃ p, d < Q p i k := by
    intro i
    by_contra! hnone
    have hle : (∑ p, Q p i k) ≤ s * d := by
      calc
        _ ≤ ∑ _p : σ, d := Finset.sum_le_sum (fun p _ => hnone p)
        _ = _ := by simp [s]
    exact (not_lt_of_ge ((hsum i k).trans hle)) (hhigh i i.property)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : (i : ι) ≠ j := fun h => hne (Subtype.ext h)
    have h₁ := hf i
    have h₂ := hf j
    rw [← hij] at h₂
    have ht := (hQ (f i)).triangle i j k
    rw [(hQ (f i)).symm k j] at ht
    have hlt : d < Q (f i) i j := (lt_min h₁ h₂).trans_le ht
    have hle := hoff (f i) i j hval
    have hsmallij := hsmall' i i.property j j.property
    linarith
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe] at hc
  omega

end AbstractHelpers

/-- The normalized abstract estimate: all kernel entries lie in `[0,1]`,
and the cut kernel attains diameter one. -/
theorem normalized_card_bound [Nonempty ι]
    (hs : 1 ≤ Fintype.card σ) (Q : σ → ι → ι → ℝ) (e : σ → ι → ℝ)
    (hQ : ∀ p, Ultra (Q p))
    (hQ01 : ∀ p i j, 0 ≤ Q p i j ∧ Q p i j ≤ 1)
    (he : ∀ p i, e p i = 1 ∨ e p i = -1)
    (hB : ∀ i j, i ≠ j → (∑ p, e p i * e p j * Q p i j) < 0)
    (hC : CND (fun i j => ∑ p, cut (e p) (Q p) i j))
    (hdiam : ∃ a b, (∑ p, cut (e p) (Q p) a b) = 1) :
    (Fintype.card ι : ℝ) ≤ 2 ^ 21 * (Fintype.card σ : ℝ) ^ 9 := by
  classical
  let s : ℝ := Fintype.card σ
  let η : ℝ := 1 / (256 * s ^ 3)
  let D : ℕ := 2 ^ 18 * Fintype.card σ ^ 7
  let C : ι → ι → ℝ := fun i j => ∑ p, cut (e p) (Q p) i j
  have hs' : 1 ≤ s := by change (1 : ℝ) ≤ (Fintype.card σ : ℝ); exact_mod_cast hs
  have hsp : 0 < s := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : (D : ℝ) = 2 ^ 18 * s ^ 7 := by norm_num [D, s]
  have hscale : (D : ℝ) * η ^ 2 = 4 * s := by
    rw [hD]
    dsimp [η]
    field_simp
    ring
  have hrow := center_row_square_bound Q e (fun p => (hQ p).symm)
    (fun p => ultra_psd (Q p) (hQ p)) hQ01 he (fun i j hij => (hB i j hij).le) hC
  have hdegree : ∀ p i, (Finset.univ.filter (fun j => η < |center (Q p) i j|)).card ≤ D := by
    intro p i
    apply card_large_sq_le _ η hη D
    rw [hscale]
    exact hrow p i
  obtain ⟨c, U, hc, hcard, hflat⟩ := flat_subset Q hQ η hη D hdegree
  have hm : (U.card : ℝ) ≤ 4 * s := by
    by_cases hm : U.card ≤ Fintype.card σ
    · have hm' : (U.card : ℝ) ≤ s := by
        change (U.card : ℝ) ≤ (Fintype.card σ : ℝ)
        exact_mod_cast hm
      linarith
    · have hgt : Fintype.card σ < U.card := by omega
      have hCsym : ∀ i j, C i j = C j i := by
        intro i j
        exact Finset.sum_congr rfl (fun p _ => cut_symm (e p) (Q p) (hQ p).symm i j)
      have hCdiag : ∀ i, C i i = 0 := by intro i; simp [C, cut]
      have hCsum : ∀ i j, C i j ≤ ∑ p, Q p i j := by
        intro i j
        exact Finset.sum_le_sum (fun p _ => (cut_nonneg_le (e p) (Q p) (hQ p).nonneg i j).2)
      have hcontrol := cut_controls_offdiag Q e (fun p => (hQ p).nonneg) he hB
      obtain ⟨a, ha, b, hb, hab, hlarge⟩ := large_subset_diameter hs Q hQ C hCsym hCdiag
        (cnd_weak_triangle C hCsym hCdiag hC) hCsum
        (fun p i j hij => (hcontrol i j hij).2 p) hdiam U hgt
      let T : ℝ := ∑ p, c p
      have hCT : C a b ≤ T + 5 * s * η := by
        calc
          C a b ≤ ∑ p, Q p a b := hCsum a b
          _ ≤ ∑ p, (c p + 5 * η) := by
            apply Finset.sum_le_sum
            intro p hp
            have h := (abs_le.mp (hflat p a ha b hb hab)).2
            linarith
          _ = _ := by simp [T, s, Finset.sum_add_distrib]; ring
      have hd : 1 / (16 * s) = 16 * s ^ 2 * η := by
        dsimp [η]
        field_simp
        ring
      have hηs : s * η ≤ s ^ 2 * η :=
        mul_le_mul_of_nonneg_right (by nlinarith : s ≤ s ^ 2) hη.le
      have hTlow : 11 * s ^ 2 * η ≤ T := by
        change 1 / (16 * s) ≤ C a b at hlarge
        rw [hd] at hlarge
        linarith
      have hT : 0 < T := lt_of_lt_of_le (by positivity) hTlow
      have hoff : ∀ i j : U, i ≠ j →
          2 * (Fintype.card σ : ℝ) * (∑ p, c p * e p i * e p j) ≤ ∑ p, c p := by
        intro i j hij
        have hne : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
        have hterm : ∀ p,
            c p * e p i * e p j ≤ e p i * e p j * Q p i j + 5 * η := by
          intro p
          have h := abs_le.mp (hflat p i i.property j j.property hne)
          rcases he p i with hi | hi <;> rcases he p j with hj | hj <;>
            rw [hi, hj] <;> nlinarith
        have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset σ)) => hterm p)
        have hK : (∑ p, c p * e p i * e p j) ≤ 5 * s * η := by
          have hBij := hB i j hne
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul] at hsum
          change (∑ p, c p * e p i * e p j) ≤
            (∑ p, e p i * e p j * Q p i j) + s * (5 * η) at hsum
          linarith
        have hmul := mul_le_mul_of_nonneg_left hK (show 0 ≤ 2 * s by positivity)
        change 2 * s * (∑ p, c p * e p i * e p j) ≤ T
        nlinarith [mul_pos (sq_pos_of_pos hsp) hη]
      have hbound := weighted_sign_card_bound (ι := U) hs c
        (fun p i => e p i) hc (fun p i => he p i) hT hoff
      simpa only [Fintype.card_coe] using hbound
  have hn : (Fintype.card ι : ℝ) ≤
      2 * s * (D : ℝ) + (s * (D : ℝ) + 1) * (U.card : ℝ) := by
    dsimp [s]
    exact_mod_cast hcard
  have hDnonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc
    (Fintype.card ι : ℝ) ≤ 2 * s * (D : ℝ) + (s * (D : ℝ) + 1) * (U.card : ℝ) := hn
    _ ≤ 2 * s * (D : ℝ) + (s * (D : ℝ) + 1) * (4 * s) := by gcongr
    _ = 2 ^ 20 * s ^ 9 + 2 ^ 19 * s ^ 8 + 4 * s := by rw [hD]; ring
    _ ≤ 2 ^ 21 * s ^ 9 := by
      have hpow₈ : s ^ 8 ≤ s ^ 9 := pow_le_pow_right₀ hs' (by norm_num)
      have hpow₁ : s ≤ s ^ 9 := by simpa using (pow_le_pow_right₀ hs' (show 1 ≤ 9 by norm_num))
      have hpowpos : 0 ≤ s ^ 9 := by positivity
      norm_num at *
      linarith

/-- The main abstract theorem.  No normalization, diagonal bound, or
nonemptiness of the vertex type is assumed. -/
theorem abstract_card_bound
    (hs : 1 ≤ Fintype.card σ) (Q : σ → ι → ι → ℝ) (e : σ → ι → ℝ)
    (hQ : ∀ p, Ultra (Q p))
    (he : ∀ p i, e p i = 1 ∨ e p i = -1)
    (hB : ∀ i j, i ≠ j → (∑ p, e p i * e p j * Q p i j) < 0)
    (hC : CND (fun i j => ∑ p, cut (e p) (Q p) i j)) :
    (Fintype.card ι : ℝ) ≤ 2 ^ 21 * (Fintype.card σ : ℝ) ^ 9 := by
  classical
  have hs' : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hs
  by_cases hn : Fintype.card ι ≤ 1
  · have hn' : (Fintype.card ι : ℝ) ≤ 1 := by exact_mod_cast hn
    have hp : (1 : ℝ) ≤ (Fintype.card σ : ℝ) ^ 9 := one_le_pow₀ hs'
    norm_num
    nlinarith
  · have hn' : 1 < Fintype.card ι := by omega
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hn'
    let : Nonempty ι := ⟨u⟩
    let C : ι → ι → ℝ := fun i j => ∑ p, cut (e p) (Q p) i j
    have hcontrol := cut_controls_offdiag Q e (fun p => (hQ p).nonneg) he hB
    obtain ⟨ab, _, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (ι × ι)) (fun ij => C ij.1 ij.2) Finset.univ_nonempty
    let M : ℝ := C ab.1 ab.2
    have hCM : ∀ i j, C i j ≤ M := fun i j => hmax (i, j) (Finset.mem_univ _)
    have hM : 0 < M := lt_of_lt_of_le (hcontrol u v huv).1 (hCM u v)
    let Q' : σ → ι → ι → ℝ := fun p i j => if i = j then 1 else Q p i j / M
    have hQ'diag : ∀ p i, Q' p i i = 1 := by intro p i; simp [Q']
    have hQ'01 : ∀ p i j, 0 ≤ Q' p i j ∧ Q' p i j ≤ 1 := by
      intro p i j
      by_cases hij : i = j
      · subst j
        rw [hQ'diag]
        norm_num
      · have hQM : Q p i j ≤ M := ((hcontrol i j hij).2 p).trans (hCM i j)
        dsimp [Q']
        rw [if_neg hij]
        exact ⟨div_nonneg ((hQ p).nonneg i j) hM.le, (div_le_one hM).mpr hQM⟩
    have hQ' : ∀ p, Ultra (Q' p) := by
      intro p
      refine ⟨?_, fun i j => (hQ'01 p i j).1, ?_, ?_⟩
      · intro i j
        by_cases hij : i = j
        · subst j; rfl
        · simp only [Q', if_neg hij, if_neg (Ne.symm hij), (hQ p).symm i j]
      · intro i j
        rw [hQ'diag]
        exact (hQ'01 p i j).2
      · intro i j k
        by_cases hij : i = j
        · subst j
          rw [hQ'diag]
          exact (min_le_left _ _).trans (hQ'01 p i k).2
        · by_cases hik : i = k
          · subst k
            exact min_le_right _ _
          · by_cases hkj : k = j
            · subst k
              exact min_le_left _ _
            · simp only [Q', if_neg hij, if_neg hik, if_neg hkj]
              rcases min_le_iff.mp ((hQ p).triangle i j k) with h | h
              · exact (min_le_left _ _).trans ((div_le_div_iff_of_pos_right hM).mpr h)
              · exact (min_le_right _ _).trans ((div_le_div_iff_of_pos_right hM).mpr h)
    have hcut : ∀ p i j, cut (e p) (Q' p) i j = cut (e p) (Q p) i j / M := by
      intro p i j
      by_cases hsign : e p i = e p j
      · simp [cut, hsign]
      · have hij : i ≠ j := fun h => hsign (congrArg (e p) h)
        simp [cut, hsign, Q', hij]
    have hcuts : ∀ i j, (∑ p, cut (e p) (Q' p) i j) = C i j / M := by
      intro i j
      simp only [hcut, ← Finset.sum_div]
      rfl
    have hB' : ∀ i j, i ≠ j → (∑ p, e p i * e p j * Q' p i j) < 0 := by
      intro i j hij
      simp only [Q', if_neg hij, ← mul_div_assoc, ← Finset.sum_div]
      exact div_neg_of_neg_of_pos (hB i j hij) hM
    have hC' : CND (fun i j => ∑ p, cut (e p) (Q' p) i j) := by
      intro x hx
      have hquad : quad (fun i j => ∑ p, cut (e p) (Q' p) i j) x = quad C x / M := by
        simp only [quad, hcuts, ← mul_div_assoc, ← Finset.sum_div]
      rw [hquad]
      exact div_nonpos_of_nonpos_of_nonneg (hC x hx) hM.le
    have hdiam : ∃ a b, (∑ p, cut (e p) (Q' p) a b) = 1 := by
      refine ⟨ab.1, ab.2, ?_⟩
      rw [hcuts]
      exact div_self (ne_of_gt hM)
    exact normalized_card_bound hs Q' e hQ' hQ'01 he hB' hC' hdiam

end SumPrime
