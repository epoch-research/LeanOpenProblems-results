import FormalConjecturesUtil

/-!
# From rectangular to hyperbolic bilinear sums

Subdivide each dyadic block into `J` strips. On each strip use the rectangle
from its left endpoint and estimate the excess by the row bound.
-/

open Finset Real

namespace Erdos5.Av

private lemma one_Icc (n : ℕ) : Icc 1 n = Ioc 0 n :=
  Icc_succ_left_eq_Ioc (0 : ℕ) n

/-- An interval cut into `k` consecutive pieces of cost at most `D` each. -/
private lemma partition_bound (f : ℕ → ℝ) (p : ℕ → ℕ) (hp : Monotone p) (k : ℕ) {D : ℝ}
    (h : ∀ i < k, |∑ m ∈ Ioc (p i) (p (i+1)), f m| ≤ D) :
    |∑ m ∈ Ioc (p 0) (p k), f m| ≤ k * D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← sum_Ioc_consecutive f (hp (Nat.zero_le k)) (hp (Nat.le_succ k)),
      Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h k (Nat.lt_succ_self k)))

/-- Reduce to a strip `(P,Q]` of relative width at most `2/J`. -/
private lemma dyadic_bound {X U J L : ℕ} (hu : 1 ≤ U) (hx : U ≤ X) (hj : 1 ≤ J)
    (hj' : J ≤ U) (hl : X ≤ 2^L) (f : ℕ → ℝ) {D : ℝ}
    (hlo : ∀ m ≤ U, f m = 0) (hhi : ∀ m, X < m → f m = 0)
    (h : ∀ P Q : ℕ, U ≤ P → P ≤ Q → Q ≤ 2 * P → (Q-P)*J ≤ 2*P →
      |∑ m ∈ Ioc P Q, f m| ≤ D) :
    |∑ m ∈ Icc 1 X, f m| ≤ L * (J * D) := by
  let p (i : ℕ) := 2^i * U
  have hp : Monotone p := fun _ _ hi =>
    Nat.mul_le_mul_right U (pow_le_pow_right₀ (by decide) hi)
  have hp0 : p 0 = U := by simp [p]
  have hxL : X ≤ p L := hl.trans (Nat.le_mul_of_pos_right _ hu)
  have he : ∑ m ∈ Icc 1 X, f m = ∑ m ∈ Ioc (p 0) (p L), f m := by
    rw [hp0, one_Icc, ← sum_Ioc_consecutive f (Nat.zero_le U) hx,
      sum_eq_zero (s := Ioc 0 U) (fun m hm => hlo m (mem_Ioc.mp hm).2), zero_add]
    refine sum_subset (Ioc_subset_Ioc le_rfl hxL) ?_
    intro m hm hm'
    exact hhi m (lt_of_not_ge fun hmx => hm' (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, hmx⟩))
  rw [he]
  refine partition_bound f p hp L ?_
  intro j _
  let Y := p j
  have hY : U ≤ Y := hp0 ▸ hp (Nat.zero_le j)
  let t (i : ℕ) := Y + i*Y/J
  have ht : Monotone t := fun _ _ hi =>
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right Y hi)) Y
  have ht0 : t 0 = Y := by simp [t]
  have htJ : t J = 2 * Y := by simp [t, Nat.mul_div_cancel_left _ hj, two_mul]
  have hpj : p (j+1) = 2 * Y := by dsimp [Y, p]; rw [pow_succ]; ring
  rw [hpj, ← htJ, show p j = t 0 from ht0.symm]
  refine partition_bound f t ht J ?_
  intro i hi
  have hyi : Y ≤ t i := Nat.le_add_right _ _
  refine h _ _ (hY.trans hyi) (ht (Nat.le_succ i)) ?_ ?_
  · exact (ht hi).trans (htJ.le.trans (Nat.mul_le_mul_left _ hyi))
  · refine le_trans ?_ (Nat.mul_le_mul_left 2 hyi)
    dsimp only [t]
    rw [Nat.add_sub_add_left, Nat.sub_mul]
    have hlo' : i*Y < i*Y/J*J + J := Nat.lt_div_mul_add hj
    have hhi' : (i+1)*Y/J*J ≤ i*Y + Y :=
      (Nat.div_mul_le_self _ _).trans_eq (Nat.succ_mul i Y)
    omega

/-- The floor error costs at most one extra row unit, absorbed using `J ≤ X/P`. -/
private lemma quotient_gap {X P m J : ℕ} (hp : 0 < P) (hpm : P ≤ m)
    (hw : (m-P)*J ≤ 2*P) (hj : J ≤ X/P) :
    (X/P - X/m)*J ≤ 3*(X/P) := by
  have hm := hp.trans_le hpm
  have h : (X/P - X/m)*m ≤ X/P*(m-P) + m := by
    rw [Nat.sub_mul, Nat.mul_sub]
    have h₁ := Nat.div_mul_le_self X P
    have h₂ : X < X/m*m + m := Nat.lt_div_mul_add hm
    omega
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = (X/P - X/m)*m*J := by rw [mul_right_comm]
    _ ≤ (X/P*(m-P) + m)*J := Nat.mul_le_mul_right J h
    _ = X/P*((m-P)*J) + m*J := by ring
    _ ≤ X/P*(2*m) + m*(X/P) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_left 2 hpm))) (Nat.mul_le_mul_left m hj)
    _ = 3*(X/P)*m := by ring

private lemma strip_bound {X U J P Q : ℕ} (hj : 1 ≤ J) (hj' : J ≤ U)
    (hp : U ≤ P) (hpq : P ≤ Q) (hq : Q ≤ 2*P) (hw : (Q-P)*J ≤ 2*P)
    (g : ℕ → ℝ) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hrow : ∀ m K N : ℕ, ∑ n ∈ Ioc K N, |g (m*n)| ≤ C * (↑(N-K) + (U:ℝ)/J))
    (hrect : ∀ M N : ℕ, U ≤ M → U ≤ N → ∀ a b : ℕ → ℝ,
       (∀ i ≤ M, |a i| ≤ 1) → (∀ i ≤ N, |b i| ≤ B) →
       |∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, a m * b n * g (m*n)| ≤ A * B * M * N)
    (a b : ℕ → ℝ) (hbu : ∀ i ≤ U, b i = 0)
    (haa : ∀ i, |a i| ≤ 1) (hbb : ∀ i ≤ X, |b i| ≤ B) :
    |∑ m ∈ Ioc P Q, ∑ n ∈ Icc 1 (X/m), a m * b n * g (m*n)| ≤
       A * B * (2 * X) + (B * C * 4 / J) * (2 * X / J) := by
  let N := X/P
  let f (m n : ℕ) := a m * b n * g (m*n)
  have hp0 : 0 < P := hj.trans (hj'.trans hp)
  have hJ : (0 : ℝ) < J := by exact_mod_cast (show 0 < J from hj)
  have hNX : N ≤ X := Nat.div_le_self _ _
  have hmn (m) (hm : m ∈ Ioc P Q) : X/m ≤ N :=
    Nat.div_le_div_left (mem_Ioc.mp hm).1.le hp0
  by_cases hN : U ≤ N
  · have area (r : ℕ) (hr : r ≤ 2*P) : r * N ≤ 2*X := calc
      _ ≤ 2*P*N := Nat.mul_le_mul_right _ hr
      _ = 2*(N*P) := by ring
      _ ≤ 2*X := Nat.mul_le_mul_left _ (Nat.div_mul_le_self X P)
    have rect : |∑ m ∈ Ioc P Q, ∑ n ∈ Icc 1 N, f m n| ≤ A * B * (2 * X) := by
      let a₀ (m : ℕ) := if P < m then a m else 0
      have ha₀ (m : ℕ) (_ : m ≤ Q) : |a₀ m| ≤ 1 := by
        by_cases hm : P < m
        · simpa [a₀, hm] using haa m
        · simp [a₀, hm]
      have he : Ioc P Q = (Icc 1 Q).filter (fun m => P < m) := by
        ext m; simp only [mem_Ioc, mem_filter, mem_Icc]; omega
      calc
        _ = |∑ m ∈ Icc 1 Q, ∑ n ∈ Icc 1 N, a₀ m * b n * g (m*n)| := by
          rw [he, sum_filter]
          congr 1
          refine sum_congr rfl ?_
          intro m _
          by_cases hm : P < m <;> simp [a₀, f, hm]
        _ ≤ A * B * Q * N := hrect Q N (hp.trans hpq) hN a₀ b ha₀
          (fun i hi => hbb i (hi.trans hNX))
        _ ≤ _ := by
          rw [mul_assoc (A * B)]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast area Q hq) (mul_nonneg ha hb)
    have row (m) (hm : m ∈ Ioc P Q) :
        |∑ n ∈ Ioc (X/m) N, f m n| ≤ B * (C * (4 * N / J)) := by
      obtain ⟨hmp, hmq⟩ := mem_Ioc.mp hm
      have hgap : (↑(N-X/m) : ℝ) * J ≤ 3 * N := by
        exact_mod_cast quotient_gap hp0 hmp.le
          ((Nat.mul_le_mul_right J (Nat.sub_le_sub_right hmq P)).trans hw) (hj'.trans hN)
      have hlen : (↑(N-X/m) : ℝ) + (U : ℝ)/J ≤ 4 * N / J := by
        have huN : (U : ℝ) ≤ N := by exact_mod_cast hN
        rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hJ]
        linarith
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ n ∈ Ioc (X/m) N, B * |g (m*n)| := by
          refine sum_le_sum ?_
          intro n hn
          dsimp only [f]
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_left (abs_nonneg _) (haa m)).trans
              (hbb n ((mem_Ioc.mp hn).2.trans hNX))) (abs_nonneg _)
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            ((hrow m (X/m) N).trans (mul_le_mul_of_nonneg_left hlen hc)) hb
    have excess : |∑ m ∈ Ioc P Q, ∑ n ∈ Ioc (X/m) N, f m n| ≤
        (B * C * 4 / J) * (2 * X / J) := by
      have harea : (↑(Q-P) : ℝ) * N ≤ 2 * X / J := by
        rw [le_div_iff₀ hJ, mul_right_comm]
        exact_mod_cast area _ hw
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ row).trans ?_)
      rw [Nat.card_Ioc, nsmul_eq_mul]
      calc
        _ = (B * C * 4 / J) * (↑(Q-P) * N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left harea (by positivity)
    have he (m) (hm : m ∈ Ioc P Q) : (∑ n ∈ Icc 1 (X/m), f m n) =
        (∑ n ∈ Icc 1 N, f m n) - ∑ n ∈ Ioc (X/m) N, f m n := by
      rw [eq_sub_iff_add_eq, one_Icc, one_Icc]
      exact sum_Ioc_consecutive _ (Nat.zero_le _) (hmn m hm)
    change |∑ m ∈ Ioc P Q, ∑ n ∈ Icc 1 (X/m), f m n| ≤ _
    rw [sum_congr rfl he, sum_sub_distrib]
    exact (abs_sub _ _).trans (add_le_add rect excess)
  · have hz : ∑ m ∈ Ioc P Q, ∑ n ∈ Icc 1 (X/m), a m * b n * g (m*n) = 0 := by
      refine sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_
      have hnu := (mem_Icc.mp hn).2.trans ((hmn m hm).trans (le_of_not_ge hN))
      simp [hbu n hnu]
    rw [hz, abs_zero]
    positivity

theorem hyperbola {X U J L : ℕ} (hu : 1 ≤ U) (hx : U ≤ X) (hj : 1 ≤ J) (hj' : J ≤ U) (hl : X ≤ 2^L)
    (g : ℕ → ℝ) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hrow : ∀ m K N : ℕ, ∑ n ∈ Ioc K N, |g (m*n)| ≤ C * (↑(N-K) + (U:ℝ)/J))
    (hrect : ∀ M N : ℕ, U ≤ M → U ≤ N → ∀ a b : ℕ → ℝ,
       (∀ i ≤ M, |a i| ≤ 1) → (∀ i ≤ N, |b i| ≤ B) →
       |∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, a m * b n * g (m*n)| ≤ A * B * M * N)
    (a b : ℕ → ℝ) (hau : ∀ i ≤ U, a i = 0) (hbu : ∀ i ≤ U, b i = 0)
    (haa : ∀ i ≤ X, |a i| ≤ 1) (hbb : ∀ i ≤ X, |b i| ≤ B) :
    |∑ m ∈ Icc 1 X, ∑ n ∈ Icc 1 (X/m), a m * b n * g (m*n)| ≤
       100 * (L+1 : ℕ) * (X:ℝ) * B * (A * J + C / J) := by
  let a' (m : ℕ) := if m ≤ X then a m else 0
  have ha' (m) : |a' m| ≤ 1 := by
    by_cases hm : m ≤ X
    · simpa [a', hm] using haa m hm
    · simp [a', hm]
  let F (m : ℕ) := ∑ n ∈ Icc 1 (X/m), a' m * b n * g (m*n)
  have hlo (m) (hm : m ≤ U) : F m = 0 := by simp [F, a', hau m hm]
  have hhi (m) (hm : X < m) : F m = 0 := by simp [F, a', not_le.mpr hm]
  have hJ : (0 : ℝ) < J := by exact_mod_cast (show 0 < J from hj)
  calc
    _ = |∑ m ∈ Icc 1 X, F m| := by
      congr 1
      refine sum_congr rfl ?_
      intro m hm
      simp [F, a', (mem_Icc.mp hm).2]
    _ ≤ L * (J * (A * B * (2 * X) + (B * C * 4 / J) * (2 * X / J))) :=
      dyadic_bound hu hx hj hj' hl F hlo hhi fun _ _ hp hpq hq hw =>
        strip_bound hj hj' hp hpq hq hw g ha hb hc hrow hrect a' b hbu ha' hbb
    _ = 2 * (L : ℝ) * X * B * (A * J) + 8 * (L : ℝ) * X * B * (C / J) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_add]
      gcongr <;> norm_num

end Erdos5.Av
