import FormalConjecturesUtil

/-! # Uniform cancellation on label antidiagonals

Greedily assign signs to labels, controlling the fourth moments of all
signed representation counts simultaneously.
-/

namespace Erdos66.Signs

open Finset

/-- Coefficient contributed when the larger element of an unordered pair is `i`. -/
def mate (σ : ℕ → ℤ) (i h : ℕ) : ℤ :=
  if i ≤ h ∧ h-i < i then σ (h-i) else 0

/-- Signed count for all unordered off-diagonal pairs below `i` with sum `h`. -/
def off (σ : ℕ → ℤ) (i h : ℕ) : ℤ :=
  ∑ j ∈ range i, σ j * mate σ j h

theorem off_extend (σ : ℕ → ℤ) (i h : ℕ) (e : ℤ) :
    off (Function.update σ i e) (i+1) h = off σ i h + e * mate σ i h := by
  unfold off
  rw [sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hji : j < i := mem_range.mp hj
    rw [Function.update_of_ne hji.ne]
    unfold mate
    split_ifs with hc
    · rw [Function.update_of_ne (hc.2.trans hji).ne]
    · rfl
  · rw [Function.update_self]
    unfold mate
    split_ifs with hc
    · rw [Function.update_of_ne hc.2.ne]
    · rfl

def energy (T i : ℕ) (σ : ℕ → ℤ) : ℤ :=
  ∑ h ∈ range (2*T), ((off σ i h)^4 + 6*((T : ℤ)-(i : ℤ))*(off σ i h)^2)

private lemma pot (r b k : ℤ) (hlo : -1 ≤ b) (hhi : b ≤ 1) (hk : 0 ≤ k) :
    ((r+b)^4 + 6*k*(r+b)^2) + ((r-b)^4 + 6*k*(r-b)^2) ≤
      2*(r^4+6*(k+1)*r^2+1+6*k) := by
  interval_cases b <;> nlinarith [sq_nonneg r]

private lemma avgE (T i : ℕ) (hi : i < T) (σ : ℕ → ℤ) (hs : ∀ j, σ j = 1 ∨ σ j = -1) :
    energy T (i+1) (Function.update σ i 1) + energy T (i+1) (Function.update σ i (-1)) ≤
      2*(energy T i σ + 2*(T:ℤ)*(1+6*T)) := by
  let k : ℤ := T - (i+1 : ℕ)
  have hk : 0 ≤ k := by dsimp [k]; omega
  have hle (h : ℕ) :
      let r := off σ i h
      let b := mate σ i h
      ((r+b)^4 + 6*k*(r+b)^2) + ((r-b)^4 + 6*k*(r-b)^2) ≤
        2*(r^4+6*((T:ℤ)-i)*r^2 + (1+6*T)) := by
    have hb : -1 ≤ mate σ i h ∧ mate σ i h ≤ 1 := by
      unfold mate
      split_ifs <;> first | omega | (rcases hs (h-i) with he|he <;> omega)
    have := pot (off σ i h) (mate σ i h) k hb.1 hb.2 hk
    dsimp [k] at this
    dsimp [k]
    nlinarith
  unfold energy
  simp only [← sum_add_distrib, off_extend, one_mul, neg_one_mul, ← sub_eq_add_neg]
  grw [Finset.sum_le_sum (s := range (2*T)) (fun h _ ↦ hle h)]
  simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  ring_nf
  rfl

/-- Uniform signs with a fourth moment bound at every off-diagonal label sum. -/
theorem exists_off_bounds (T : ℕ) : ∃ σ : ℕ → ℤ, (∀ j, σ j = 1 ∨ σ j = -1) ∧
    ∀ h < 2*T, (off σ T h)^4 ≤ (2 : ℤ) * T^2 * (1+6*T) := by
  let budget : ℤ := 2*(T:ℤ)*(1+6*T)
  have grow (i : ℕ) (hi : i ≤ T) : ∃ σ : ℕ → ℤ, (∀ j, σ j = 1 ∨ σ j = -1) ∧
      energy T i σ ≤ (i:ℤ)*budget := by
    induction i with
    | zero => exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by simp [energy,off]⟩
    | succ i ih =>
      obtain ⟨σ,hs,he⟩ := ih (by omega)
      have hab := avgE T i (by omega) σ hs
      change _ ≤ 2*(energy T i σ + budget) at hab
      by_cases hp : energy T (i+1) (Function.update σ i 1) ≤ ((i+1:ℕ):ℤ)*budget
      · refine ⟨_, fun j ↦ ?_, hp⟩
        by_cases hj : j=i <;> simp [hj,Function.update_of_ne, hs]
      · refine ⟨Function.update σ i (-1), fun j ↦ ?_, ?_⟩
        · by_cases hj : j=i <;> simp [hj,Function.update_of_ne, hs]
        · push_cast at hp ⊢
          linarith
  obtain ⟨σ,hs,he⟩ := grow T le_rfl
  refine ⟨σ,hs,fun h hh ↦ ?_⟩
  simp only [energy, sub_self, mul_zero, zero_mul, add_zero] at he
  calc
    _ ≤ ∑ k ∈ range (2*T), (off σ T k)^4 :=
      single_le_sum (fun k _ ↦ by positivity) (mem_range.mpr hh)
    _ ≤ _ := by dsimp [budget] at he; nlinarith

/-- The full ordered antidiagonal sum on a block of `T` labels. -/
def full (σ : ℕ → ℤ) (T h : ℕ) : ℤ :=
  ∑ j ∈ range T, ∑ k ∈ range T, if j+k = h then σ j * σ k else 0

private lemma oneRow (σ : ℕ → ℤ) (i h : ℕ) :
    (∑ k ∈ range i, if i+k=h then σ i*σ k else 0) = σ i*mate σ i h := by
  by_cases hh : i ≤ h ∧ h - i < i
  · rw [sum_eq_single (h-i), if_pos (by omega)]
    · simp [mate,hh]
    · intro b hb hne
      rw [if_neg (by omega)]
    · simp [hh.2]
  · rw [sum_eq_zero, mate, if_neg hh, mul_zero]
    intro k hk
    have hk' := mem_range.mp hk
    rw [if_neg (by omega)]

lemma full_eq (σ : ℕ → ℤ) (T h : ℕ) :
    full σ T h = 2*off σ T h + ∑ j ∈ range T, if j+j = h then (σ j)^2 else 0 := by
  induction T with
  | zero => simp [full,off]
  | succ i ih =>
    have hstep : full σ (i+1) h =
        full σ i h + 2*(σ i * mate σ i h) + (if i+i=h then (σ i)^2 else 0) := by
      unfold full
      rw [sum_range_succ, sum_range_succ]
      simp_rw [sum_range_succ (fun k ↦ if _+k=h then _ else _) i]
      rw [sum_add_distrib, oneRow]
      simp_rw [show ∀ j, (if j+i=h then σ j*σ i else 0) =
          (if i+j=h then σ i*σ j else 0) by intro j; rw [add_comm i j,mul_comm (σ j)]]
      rw [oneRow, sq]
      ring
    rw [hstep,ih,show off σ (i+1) h = off σ i h + σ i * mate σ i h by simp [off,sum_range_succ]]
    rw [sum_range_succ]
    ring

private lemma diag_le (σ : ℕ → ℤ) (hs : ∀ j, σ j = 1 ∨ σ j = -1) (T h : ℕ) :
    |∑ j ∈ range T, if j+j = h then (σ j)^2 else 0| ≤ 1 := by
  by_cases hh : (h/2)+(h/2) = h ∧ h/2 < T
  · rw [sum_eq_single (h/2), if_pos hh.1]
    · rcases hs (h/2) with he|he <;> norm_num [he]
    · intro b hb hne
      rw [if_neg (by omega)]
    · simp [hh.2]
  · rw [sum_eq_zero]; norm_num
    intro j hj
    have := mem_range.mp hj
    rw [if_neg (by omega)]

/-- A single sign vector keeps all ordered signed antidiagonal counts bounded
in fourth power by `O(T³)`; in particular the relative errors are `O(T^(-1/4))`. -/
theorem exists_bound (T : ℕ) : ∃ σ : ℕ → ℤ, (∀ j, σ j = 1 ∨ σ j = -1) ∧
    ∀ h, (full σ T h)^4 ≤ 81 * (1 + (2 : ℤ)*T^2*(1+6*T)) := by
  obtain ⟨σ,hσ,hoff⟩ := exists_off_bounds T
  refine ⟨σ,hσ,fun h ↦ ?_⟩
  by_cases hh : h < 2*T
  · have h₁ := hoff h hh
    have h₂ : |full σ T h| ≤ 2 * |off σ T h| + 1 := by
      rw [full_eq]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]
      linarith [diag_le σ hσ T h]
    by_cases hz : off σ T h = 0
    · rw [hz] at h₂
      simp only [abs_zero,mul_zero,zero_add] at h₂
      have hle := pow_le_pow_left₀ (abs_nonneg _) h₂ 4
      rw [← abs_pow, abs_of_nonneg (by positivity)] at hle
      norm_num at hle
      nlinarith [sq_nonneg (T : ℤ), Nat.cast_nonneg (α:=ℤ) T]
    · have hp : 1 ≤ |off σ T h| := Int.add_one_le_iff.mpr (abs_pos.mpr hz)
      have hle := pow_le_pow_left₀ (abs_nonneg _) (h₂.trans (show _ ≤ 3*|off σ T h| by omega)) 4
      rw [mul_pow, ←abs_pow, abs_of_nonneg (by positivity), ←abs_pow, abs_of_nonneg (by positivity)] at hle
      linarith
  · have hzero : full σ T h = 0 := by
      apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hi hj
      rw [if_neg (by omega)]
    rw [hzero]
    positivity

end Erdos66.Signs
