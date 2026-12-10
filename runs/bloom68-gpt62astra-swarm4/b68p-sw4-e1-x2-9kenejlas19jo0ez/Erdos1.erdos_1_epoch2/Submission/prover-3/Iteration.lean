import Submission.Combine
import Submission.Bridge

/-! # Iterating the block construction

Choose consecutive large Fermat numbers for the moduli. The factors `1 + 2^(-d)` in their
product telescope, so they cost in total at most a factor `16/15`, independent of how many
blocks are needed. Combined with the `5/6` bound for a block this gives a strict contraction.
-/

namespace DSS1

private theorem free_ne {ι : Type*} [Fintype ι] {w : ι → ℤ} (hw : Free w) (i : ι) : w i ≠ 0 := by
  classical
  intro hz
  let e (j : ι) : ℤ := if j = i then 1 else 0
  have h := hw e (fun j => by dsimp [e]; split <;> decide) (by simp [e, ite_mul, hz]) i
  simp [e] at h

private def expo (t n : ℕ) := 2^(t+n)

private theorem expo_succ (t n : ℕ) : expo t (n+1) = expo t n * 2 := by
  simp [expo, ← Nat.add_assoc, pow_succ]

private theorem telescope (t n : ℕ) :
    ((2:ℝ)^expo t 0 - 1)*(∏ i : Fin n, ((2:ℝ)^expo t i+1)) = 2^expo t n - 1 ∧
    (2:ℝ)^expo t 0 * 2^(∑ i : Fin n, expo t i) = 2^expo t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, expo_succ, pow_mul, pow_add]
    simp only [Fin.val_last, Fin.val_castSucc]
    constructor
    · rw [← mul_assoc, ih.1]; ring
    · rw [← mul_assoc, ih.2]; ring

private theorem product_control (t n : ℕ) (ht : 2 ≤ t) :
    15 * (∏ i : Fin n, (2 ^ expo t i + 1)) ≤ 16 * 2^(∑ i : Fin n, expo t i) := by
  have hx : 16 ≤ (2:ℝ)^expo t 0 := by
    calc (16:ℝ) = 2 ^ (2^2 : ℕ) := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by simpa [expo] using Nat.pow_le_pow_right (by decide : 0<2) ht)
  have hh := telescope t n
  have hle : (15:ℝ) * (∏ i : Fin n, ((2:ℝ) ^ expo t i + 1)) ≤ 16 * (2:ℝ)^(∑ i : Fin n, expo t i) := by
    apply le_of_mul_le_mul_left (a := (2:ℝ)^expo t 0 - 1) _ (by linarith)
    nlinarith only [hh.1, hh.2, mul_nonneg (sub_nonneg.mpr hx)
      (show (0:ℝ) ≤ 2^(∑ i : Fin n, expo t i) by positivity)]
  exact_mod_cast hle

private theorem small_coprime {t b B : ℕ} (hh : 0 < b) (hb : b ≤ B) (ht : B+2 ≤ t) :
    Nat.Coprime (Nat.fermatNumber t) b := by
  by_contra hn
  obtain ⟨p, hp, hpq, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t p (by omega) hp hpq
  have hkp : 0 < k := by
    by_contra! hz
    have h0 : k = 0 := by omega
    simp [h0] at hk
    exact hp.ne_one hk
  have hy := Nat.le_of_dvd hh hpb
  have ht' : t+2 < 2^(t+2) := Nat.lt_two_pow_self
  have hkk := Nat.mul_le_mul_right (2^(t+2)) (show 1 ≤ k by omega)
  simp only [one_mul] at hkk
  omega

private def SmallFamily (r : ℝ) : Prop :=
  ∃ (ι : Type) (I : Fintype ι) (w : ι → ℤ) (B : ℕ), Nonempty ι ∧
    @Free ι I w ∧ (∀ i, (w i).natAbs ≤ B) ∧ (B:ℝ) ≤ r * 2^(@Fintype.card ι I)

private theorem initial : SmallFamily 1 := by
  refine ⟨Unit, inferInstance, fun _ => 1, 1, inferInstance, ?_, by simp, by norm_num⟩
  intro e _ hz i
  simpa using hz

private theorem shrink {r : ℝ} (hr : SmallFamily r) : SmallFamily ((8/9)*r) := by
  classical
  obtain ⟨ι, I, w, B, hι, hf, hb, hratio⟩ := hr
  letI : Fintype ι := I
  letI : Nonempty ι := hι
  let t := B+2
  let rank := Fintype.equivFin ι
  let d (i : ι) := expo t (rank i)
  let q (i : ι) : ℕ := 2^(d i)+1
  have hde (i : ι) : Even (d i) := even_two.pow_of_ne_zero (by dsimp [t]; omega : t+(rank i:ℕ) ≠ 0)
  let b (i : ι) : Block (d i + 1) (q i) := makeBlock (d i) (hde i)
  have cop : Pairwise fun i j => Nat.Coprime (q i) (q j) := by
    intro i j hne
    apply Nat.coprime_fermatNumber_fermatNumber (m := t+(rank i:ℕ)) (n := t+(rank j:ℕ))
    intro he
    exact hne (rank.injective (Fin.ext (by omega)))
  have hc (i : ι) : Nat.Coprime (q i) (w i).natAbs :=
    small_coprime (t := t+(rank i:ℕ)) (Int.natAbs_pos.mpr (free_ne hf i)) (hb i) (by dsimp [t]; omega)
  have hnew := combo_free b hf (fun i => by dsimp [q]; positivity) cop hc
  let η := Σ i, Fin (d i+1)
  let Q := ∏ i, q i
  let D := ∑ i, d i
  let B' := 5*Q*B / 6
  have hbc (a : η) : (combo w b a).natAbs ≤ B' :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by simpa [Nat.mul_comm (combo w b a).natAbs 6] using combo_bound b hb a)
  have hlen : Fintype.card η = D + Fintype.card ι := by simp [η, D, Fintype.card_sigma, Finset.sum_add_distrib]
  have hD : D = ∑ j : Fin (Fintype.card ι), expo t j := rank.sum_comp (fun j : Fin (Fintype.card ι) => expo t j)
  have hQ : Q = ∏ j : Fin (Fintype.card ι), (2^expo t j+1) := rank.prod_comp (fun j : Fin (Fintype.card ι) => (2:ℕ)^expo t j+1)
  have hprod : 15*Q ≤ 16*2^D := by rw [hD, hQ]; exact product_control _ _ (by dsimp [t]; omega)
  have hprod' : 15*(Q:ℝ) ≤ 16*(2:ℝ)^D := by exact_mod_cast hprod
  have hb' : (6:ℝ)*B' ≤ 5*(Q:ℝ)*B := by
    exact_mod_cast (by simpa [B', Nat.mul_comm 6] using Nat.div_mul_le_self (5*Q*B) 6 : 6*B' ≤ 5*Q*B)
  refine ⟨η, inferInstance, combo w b, B', ?_, hnew, hbc, ?_⟩
  · exact ⟨⟨Classical.choice hι, 0⟩⟩
  · calc (B':ℝ) ≤ 5/6*Q*B := by linarith
         _ ≤ (5/6*((16/15)*(2:ℝ)^D)) * (r*2^Fintype.card ι) := by
            gcongr <;> linarith
         _ = _ := by rw [hlen, pow_add]; ring

private theorem iterate (n : ℕ) : SmallFamily ((8/9)^n) := by
  induction n with
  | zero => simpa using initial
  | succ n ih => simpa [pow_succ'] using shrink ih

theorem small_sets (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (A : Finset ℕ), (A ⊆ Finset.Icc 1 N ∧
      Function.Injective (fun (⟨S, _⟩ : A.powerset) => S.sum id)) ∧
      N ≠ 0 ∧ (N:ℝ) ≤ C * 2^A.card := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (8/9:ℝ) < 1)
  obtain ⟨ι,I,w,B,hι,hf,hb,hr⟩ := iterate n
  letI : Fintype ι := I
  obtain ⟨A,hcard,hsub,hinj⟩ := free_finset hf hb
  refine ⟨B, A, ⟨hsub,hinj⟩, ?_, ?_⟩
  · obtain ⟨i⟩ := hι
    have := Int.natAbs_pos.mpr (free_ne hf i)
    have := hb i
    omega
  · rw [hcard]
    exact hr.trans (mul_le_mul_of_nonneg_right hn.le (by positivity))

end DSS1
