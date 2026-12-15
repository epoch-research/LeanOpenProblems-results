import Submission.Interior

/-! # The skipped set has natural density zero

In particular, under the negation of the conjecture the *single*
iteration in `Nearest` has to visit a set of natural density one.
-/

namespace Erdos647.Interior
open Real Filter Finset
open scoped Topology

variable {K s H : ℕ}

private lemma growth (hs : 14 ≤ s) : (2^s)^36 ≤ (2:ℕ)^(2^s) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ]; omega

private lemma small_sqrt (hk : 2 ≤ K) (h : K^36 ≤ H) :
    √((2*H:ℕ):ℝ) * (K:ℝ)^7 ≤ H := by
  have h' : 2*K^14 ≤ H := by
    calc
      _ ≤ K^1*K^14 := Nat.mul_le_mul_right _ (by simpa using hk)
      _ ≤ K^36 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ H := h
  apply (sq_le_sq₀ (by positivity) (by positivity : (0:ℝ) ≤ H)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, pow_two (H:ℝ)]
  push_cast
  calc
    _ = 2*(K:ℝ)^14*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h') (by positivity)

private lemma primes (hk : 2 ≤ K) (hl : 2^(K^7) ≤ H) (hb : K^36 ≤ H) :
    ((2*H).primeCounting + ((2*H).sqrt:ℝ) + 1) * (2*K:ℝ) * (K:ℝ)^6 ≤ 22 * H := by
  let X : ℝ := ((2*H:ℕ):ℝ)
  have he : X = 2*H := by unfold X; push_cast; rfl
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hl
  have hx : 1 < X := by unfold X; exact_mod_cast (by omega : 1 < 2*H)
  have hlog : (K:ℝ)^7 * log 2 / 2 ≤ log √X := by
    have hu : (2:ℝ)^(K^7) ≤ X := by unfold X; exact_mod_cast (show 2^(K^7) ≤ 2*H by omega)
    rw [Real.log_sqrt (by linarith)]
    have h := log_le_log (by positivity) hu
    rw [log_pow] at h
    push_cast at h
    linarith
  have hq : log 4 * X / log √X * (K:ℝ)^7 ≤ 8 * H := by
    have ht : 0 < log 2 := by linarith [Real.log_two_gt_d9]
    have hd : 0 < log √X := (by positivity : 0 < (K:ℝ)^7 * log 2 / 2).trans_le hlog
    rw [div_mul_eq_mul_div,div_le_iff₀ hd, show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    calc
      _ = 8 * H * ((K:ℝ)^7 * log 2 / 2) := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hp := Chebyshev.pi_le_log4_mul_div hx
  rw [show ⌊X⌋₊ = 2*H by unfold X; rw [Nat.floor_natCast]] at hp
  have hsq : √X * (K:ℝ)^7 ≤ H := small_sqrt hk hb
  have hs : ((2*H).sqrt:ℝ) ≤ √X := Real.nat_sqrt_le_real_sqrt
  have hu : (1:ℝ) ≤ √X := Real.one_le_sqrt.mpr hx.le
  have ha : ((2*H).primeCounting + ((2*H).sqrt:ℝ) + 1) ≤
      log 4 * X / log √X + 3*√X := by linarith
  calc
    _ = 2 * ((((2*H).primeCounting:ℝ) + (2*H).sqrt + 1) * K^7) := by ring
    _ ≤ 2 * ((log 4 * X / log √X + 3*√X) * K^7) := by gcongr
    _ ≤ _ := by linarith only [hq,hsq]

private lemma harm (hk : 256 ≤ K) (hl : 0 < H) (hu : H ≤ 2^((2*K)^7)) :
    (harmonic H:ℝ)^3 ≤ (K:ℝ)^24 := by
  have hx : (H:ℝ) ≤ 2^((2*K)^7) := by exact_mod_cast hu
  have hs := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hs
  push_cast at hs
  have ha : ((2:ℝ)*K)^7 * log 2 ≤ ((2:ℝ)*K)^7 :=
    mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hk' : (256:ℝ) ≤ K := by exact_mod_cast hk
  have ht : 1 ≤ (K:ℝ)^7 := one_le_pow₀ (by linarith)
  have hh : (harmonic H:ℝ) ≤ K^8 := by
    apply (harmonic_le_one_add_log H).trans
    linarith only [hs.trans ha,ht,mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (K:ℝ)^7)]
  have hp : (0:ℝ) ≤ harmonic H := by exact_mod_cast (harmonic_pos hl.ne').le
  exact (pow_le_pow_left₀ hp hh 3).trans (by rw [← pow_mul])

/-- An explicit estimate between two consecutive scales. -/
theorem dyadic (hs : 14 ≤ s) (hl : 2^((2^s)^7) ≤ H) (hu : H ≤ 2^((2^(s+1))^7)) :
    (gaps H).card * (2^s)^6 ≤ 25 * H := by
  let K := 2^s
  have hk : 256 ≤ K := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ s)
  have hk' : 0 < K := by omega
  have h₁ : K^36 ≤ 2^K := growth hs
  have hh : K^36 ≤ H := h₁.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show K ≤ K^7 from by simpa using Nat.pow_le_pow_right hk' (by decide : 1 ≤ 7))).trans hl)
  have ht : 0 < H := (by positivity : 0 < K^36).trans_le hh
  have ha := primes (by omega : 2 ≤ K) hl hh
  rw [pow_succ' 2 s] at hu
  have hb := harm hk ht hu
  have he := bound (D := K^30) hs hl (by positivity)
  have hem : ((gaps H).card:ℝ) ≤
      ((2*H).primeCounting + ((2*H).sqrt:ℝ) + 1) * (2*K) +
      2*(H:ℝ)*K^30 / 2^K + H*(harmonic H:ℝ)^3/K^30 := by
    push_cast at he
    rw [show (2:ℝ)^s = K by unfold K; push_cast; rfl] at he
    exact he
  have hm : 2*(H:ℝ)*K^30/2^K*K^6 ≤ 2*H := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) (by positivity)
  have hg : H*(harmonic H:ℝ)^3/K^30*K^6 ≤ H := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (K:ℝ)^6)).trans
      (by rw [← pow_add])
  have h : ((gaps H).card:ℝ)*K^6 ≤ 25*H := by
    linarith only [ha,hm,hg,mul_le_mul_of_nonneg_right hem (by positivity : 0 ≤ (K:ℝ)^6)]
  change (gaps H).card * K^6 ≤ _
  exact_mod_cast h

private lemma select_scale {N : ℕ} (h : 2^((2^N)^7) ≤ H) :
    ∃ s ≥ N, 2^((2^s)^7) ≤ H ∧ H ≤ 2^((2^(s+1))^7) := by
  have mono : Monotone (fun i : ℕ ↦ 2^((2^i)^7) : ℕ → ℕ) := by
    intro i j hij
    dsimp
    gcongr <;> norm_num
  have he : ∃ i : ℕ, H < 2^((2^i)^7) := by
    refine ⟨H,?_⟩
    have hl : 2^H ≤ (2^H)^7 := by
      simpa using Nat.pow_le_pow_right (show (0:ℕ) < 2^H by positivity) (by decide : 1 ≤ 7)
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.lt_two_pow_self.le.trans hl))
  have hu := Nat.find_spec he
  have hn : N < Nat.find he := by
    by_contra! hle
    exact hu.not_ge ((mono hle).trans h)
  cases hi : Nat.find he with
  | zero => omega
  | succ s =>
    rw [hi] at hu
    exact ⟨s,by omega,le_of_not_gt (Nat.find_min he (by omega : s < _)),hu.le⟩

/-- Without assuming either answer, the union of the open skipped intervals
has natural density zero. -/
theorem density : Tendsto (fun H : ℕ ↦ ((gaps H).card:ℝ)/H) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun H ↦ ha.trans_le (by positivity),?_⟩
  intro a ha
  obtain ⟨M,hM⟩ := exists_nat_gt (25/a)
  apply eventually_atTop.mpr
  refine ⟨2^((2^(14+M))^7),fun H hH ↦ ?_⟩
  obtain ⟨s,hs,hl,hu⟩ := select_scale hH
  have ht : 0 < H := (by positivity : 0 < 2^((2^s)^7)).trans_le hl
  have h : ((gaps H).card:ℝ) * (2^s)^6 ≤ 25*H := by exact_mod_cast dyadic (by omega) hl hu
  have hm : M ≤ (2^s)^6 := by
    have : M ≤ s := by omega
    exact this.trans (Nat.lt_two_pow_self.le.trans (by simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ)^s by positivity) (by decide : 1 ≤ 6)))
  have hv : 25 < ((2:ℝ)^s)^6 * a :=
    (div_lt_iff₀ ha).mp (hM.trans_le (by exact_mod_cast hm))
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ ((2:ℝ)^s)^6)
  exact h.trans_lt ((mul_lt_mul_of_pos_right hv (by positivity : (0:ℝ)<H)).trans_eq (by ring))

end Erdos647.Interior
