import Mathlib

/-! A differencing inequality for sums on integer intervals. The shift spacing is
arbitrary. Zero padding keeps all the correlations on intersections of intervals. -/

noncomputable section
namespace E773.Vdc
open Finset
open scoped ComplexConjugate

private def pad (N s : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if s ≤ n ∧ n < s + N then f (n - s) else 0

private lemma sum_pad_mul {N s T : ℕ} (f g : ℕ → ℂ) (hst : s + N ≤ T) :
    ∑ n ∈ range T, pad N s f n * g n = ∑ n ∈ range N, f n * g (s+n) := by
  have heq : (range T).filter (fun n => s ≤ n ∧ n < s + N) = Ico s (s+N) := by
    ext n
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  simp only [pad, ite_mul, zero_mul, ← sum_filter, heq, sum_Ico_eq_sum_range]
  simp

private lemma corr_pad {N s t T : ℕ} (f : ℕ → ℂ) (hs : s + N ≤ T) (ht : t ≤ s) :
    ∑ n ∈ range T, pad N s f n * conj (pad N t f n) =
      ∑ n ∈ range (N - (s-t)), f n * conj (f (n + (s-t))) := by
  have heq : (range N).filter (fun n => s-t+n < N) = range (N - (s-t)) := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  rw [sum_pad_mul _ (fun n => conj (pad N t f n)) hs, ← heq, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : s-t+n < N
  · simp [pad, hn, show t ≤ s + n by omega, show s+n < t+N by omega,
      show s+n-t = n + (s-t) by omega]
  · simp [pad, hn, show ¬s+n < t+N by omega]

private lemma cs_expand (T M : ℕ) (v : ℕ → ℕ → ℂ) :
    ‖∑ i ∈ range M, ∑ n ∈ range T, v i n‖ ^ 2 ≤
      T * ∑ i ∈ range M, ∑ j ∈ range M, ‖∑ n ∈ range T, v i n * conj (v j n)‖ := by
  rw [sum_comm]
  let w := fun n => ∑ i ∈ range M, v i n
  have he : ((∑ n ∈ range T, ‖w n‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ range M, ∑ j ∈ range M, ∑ n ∈ range T, v i n * conj (v j n) := by
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, w, map_sum,
      sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  calc
    _ ≤ (∑ n ∈ range T, ‖w n‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_sum_le _ w)
    _ ≤ (↑(range T).card : ℝ) * ∑ n ∈ range T, ‖w n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      rw [card_range]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.norm_of_nonneg (show 0 ≤ ∑ n ∈ range T, ‖w n‖ ^ 2 by positivity),
        ← Complex.norm_real, he]
      exact norm_sum_le_of_le _ (fun _ _ => norm_sum_le _ _)

private lemma differencing_sq {N M S : ℕ} (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1)
    {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ h : ℕ, S ≤ h → h ≤ M*S →
      ‖∑ n ∈ range (N-h), f n * conj (f (n+h))‖ ≤ D) :
    ((M : ℝ) * ‖∑ n ∈ range N, f n‖)^2 ≤
      ((M*S + N : ℕ) : ℝ) * ((M : ℝ) * (M * D + N)) := by
  let T := M*S + N
  let v := fun i => pad N (i*S) f
  let C := fun i j => ∑ n ∈ range T, v i n * conj (v j n)
  have hs (i : ℕ) (hi : i ∈ range M) : i*S + N ≤ T :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (mem_range.mp hi).le) _
  have hv (i : ℕ) (hi : i ∈ range M) : ∑ n ∈ range T, v i n = ∑ n ∈ range N, f n := by
    simpa [v] using sum_pad_mul f (fun _ => (1 : ℂ)) (hs i hi)
  have hb (i j : ℕ) (hi : i ∈ range M) (hij : j < i) : ‖C i j‖ ≤ D := by
    have hji := Nat.mul_le_mul_right S hij.le
    dsimp [C, v]
    rw [corr_pad f (hs i hi) hji, ← Nat.sub_mul]
    apply hc
    · simpa using Nat.mul_le_mul_right S (show 1 ≤ i - j by omega)
    · exact Nat.mul_le_mul_right S ((Nat.sub_le i j).trans (mem_range.mp hi).le)
  have hb' (i j : ℕ) (hi : i ∈ range M) (hj : j ∈ range M) :
      ‖C i j‖ ≤ D + if j = i then (N : ℝ) else 0 := by
    by_cases he : j = i
    · subst j
      rw [if_pos rfl]
      dsimp [C, v]
      rw [corr_pad f (hs i hi) le_rfl, Nat.sub_self, Nat.sub_zero]
      refine (norm_sum_le _ _).trans ((le_add_of_nonneg_left hD).trans' ?_)
      simp [hf]
    rw [if_neg he, add_zero]
    rcases lt_or_gt_of_ne he with h | h
    · exact hb _ _ hi h
    · have he' : C i j = conj (C j i) := by
        simp [C, map_sum, mul_comm]
      rw [he', RCLike.norm_conj]
      exact hb _ _ hj h
  have hc' := cs_expand T M v
  rw [sum_congr rfl hv, sum_const, card_range, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast] at hc'
  refine hc'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ i ∈ range M, ∑ j ∈ range M, (D + if j = i then (N : ℝ) else 0) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hb' i j hi hj
    _ = _ := by
      calc
        _ = ∑ _i ∈ range M, ((M : ℝ)*D + N) := by
          apply sum_congr rfl
          intro i hi
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq', if_pos hi]
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- A positive-shift van der Corput inequality, allowing dilated shifts `S,2S,...`.
An inner estimate at scale `B^4` suffices for an outer estimate at scale `B`. -/
theorem differencing {N M S : ℕ} {X B : ℝ} (hX : 0 < X) (hB : 10 ≤ B)
    (hN : (N : ℝ) ≤ 5*X) (hM : B^4 ≤ (M : ℝ)) (hS : (M : ℝ) * S ≤ X)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ h : ℕ, S ≤ h → h ≤ M*S →
      ‖∑ n ∈ range (N-h), f n * conj (f (n+h))‖ ≤ X / B^4) :
    ‖∑ n ∈ range N, f n‖ ≤ X/B := by
  have b : 0 < B := by linarith
  have m : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hmx : X ≤ (M : ℝ) * (X/B^4) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hM hX.le
  have hc' := differencing_sq f hf (by positivity) hc
  push_cast at hc'
  apply le_of_mul_le_mul_left _ m
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := hc'
    _ ≤ (6*X) * ((M : ℝ) * (6 * ((M : ℝ) * (X/B^4)))) := by
      gcongr <;> linarith
    _ = ((M : ℝ) * (X/B))^2 * (36 / B^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith)

end E773.Vdc
