import Submission.Basic

/-! Bilinear bounds under triangular truncation by integer ranks. -/
namespace E821
open Finset

/-- Uniform bilinear bound for coefficients in the complex unit disk. -/
def Bil {α β : Type} (S : Finset α) (T : Finset β) (F : α → β → ℂ) (M : ℝ) : Prop :=
  ∀ f : α → ℂ, ∀ g : β → ℂ, (∀ x ∈ S, ‖f x‖ ≤ 1) → (∀ y ∈ T, ‖g y‖ ≤ 1) →
    ‖∑ x ∈ S, ∑ y ∈ T, f x * g y * F x y‖ ≤ M

namespace Bil
variable {α β : Type} {S : Finset α} {T : Finset β} {F G : α → β → ℂ} {M N : ℝ}

theorem nonneg (h : Bil S T F M) : 0 ≤ M :=
  (norm_nonneg _).trans (h (fun _ => 0) (fun _ => 0) (by simp) (by simp))

theorem mono (h : Bil S T F M) (hMN : M ≤ N) : Bil S T F N :=
  fun f g hf hg => (h f g hf hg).trans hMN

theorem congr (h : Bil S T F M) (e : ∀ x ∈ S, ∀ y ∈ T, F x y = G x y) :
    Bil S T G M := by
  intro f g hf hg
  refine Eq.trans_le (congrArg (‖·‖) ?_) (h f g hf hg)
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [e x hx y hy]

theorem add (h : Bil S T F M) (k : Bil S T G N) :
    Bil S T (fun x y => F x y + G x y) (M + N) := by
  intro f g hf hg
  simp only [mul_add, sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (h f g hf hg) (k f g hf hg))

theorem rect (h : Bil S T F M) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] :
    Bil S T (fun x y => if p x ∧ q y then F x y else 0) M := by
  intro f g hf hg
  have hh := h (fun x => if p x then f x else 0) (fun y => if q y then g y else 0)
    (by intro x hx; split; exact hf x hx; simp)
    (by intro y hy; split; exact hg y hy; simp)
  refine Eq.trans_le (congrArg (‖·‖) ?_) hh
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : p x <;> by_cases hy : q y <;> simp [hx, hy]

/-- Averaging the original form with a simultaneous sign change on the two
complementary sets keeps both diagonal blocks at no cost. -/
theorem diag (h : Bil S T F M) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] :
    Bil S T (fun x y => if p x ↔ q y then F x y else 0) M := by
  intro f g hf hg
  let u x := if p x then f x else -f x
  let v y := if q y then g y else -g y
  have hu : ∀ x ∈ S, ‖u x‖ ≤ 1 := by
    intro x hx; unfold u; split <;> simp [hf x hx]
  have hv : ∀ y ∈ T, ‖v y‖ ≤ 1 := by
    intro y hy; unfold v; split <;> simp [hg y hy]
  have he (x : α) (y : β) : f x * g y * (if p x ↔ q y then F x y else 0) =
      (f x * g y * F x y + u x * v y * F x y) / 2 := by
    by_cases hx : p x <;> by_cases hy : q y <;> simp [u, v, hx, hy]
  simp only [he, ← sum_div, sum_add_distrib, norm_div, Complex.norm_ofNat]
  have hb := (norm_add_le _ _).trans (add_le_add (h f g hf hg) (h u v hu hv))
  exact (div_le_div_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (add_self_div_two M)

/-- Split at the highest bit: one rectangle is accepted outright, and the two
matching blocks can be processed together by induction on the remaining bits. -/
theorem cut_linear (h : Bil S T F M) (K : ℕ) (a : α → ℕ) (b : β → ℕ)
    (ha : ∀ x ∈ S, a x < 2^K) (hb : ∀ y ∈ T, b y < 2^K) :
    Bil S T (fun x y => if a x ≤ b y then F x y else 0) (((K : ℝ) + 1) * M) := by
  induction K generalizing F a b with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    refine h.congr fun x hx y _ => ?_
    have hx' : a x < 1 := ha x hx
    rw [if_pos (show a x ≤ b y by omega)]
  | succ K ih =>
    rw [pow_succ] at ha hb
    let low (n : ℕ) := if n < 2^K then n else n - 2^K
    have lt_low (n : ℕ) (hn : n < 2^K * 2) : low n < 2^K := by
      unfold low; split <;> omega
    have hd := h.diag (fun x => a x < 2^K) (fun y => b y < 2^K)
    have hs := ih hd (fun x => low (a x)) (fun y => low (b y))
      (fun x hx => lt_low _ (ha x hx)) (fun y hy => lt_low _ (hb y hy))
    have hc := h.rect (fun x => a x < 2^K) (fun y => ¬ b y < 2^K)
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (hs.add hc).congr fun x _ y _ => ?_
    by_cases hx : a x < 2^K <;> by_cases hy : b y < 2^K
    · simp [low, hx, hy]
    · simp [low, hx, hy, show a x ≤ b y by omega]
    · simp [low, hx, hy, show ¬ a x ≤ b y by omega]
    · simp [low, hx, hy, show a x - 2^K ≤ b y - 2^K ↔ a x ≤ b y by omega]

theorem cut (h : Bil S T F M) (K : ℕ) (hk : 1000000 ≤ K) (a : α → ℕ) (b : β → ℕ)
    (ha : ∀ x ∈ S, a x < 2^K) (hb : ∀ y ∈ T, b y < 2^K) :
    Bil S T (fun x y => if a x ≤ b y then F x y else 0) ((K : ℝ)^2 * M) := by
  refine (h.cut_linear K a b ha hb).mono (mul_le_mul_of_nonneg_right ?_ h.nonneg)
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  nlinarith

theorem cut_lt (h : Bil S T F M) (K : ℕ) (hk : 1000000 ≤ K) (a : α → ℕ) (b : β → ℕ)
    (ha : ∀ x ∈ S, a x < 2^K) (hb : ∀ y ∈ T, b y < 2^K) :
    Bil S T (fun x y => if a x < b y then F x y else 0) ((K : ℝ)^2 * M) := by
  have ha' (x) (hx : x ∈ S) : a x + 1 < 2^(K+1) := by
    rw [pow_succ]; have := ha x hx; omega
  have hb' (y) (hy : y ∈ T) : b y < 2^(K+1) := by
    rw [pow_succ]; have := hb y hy; omega
  have hh := h.cut_linear (K+1) (fun x => a x + 1) b ha' hb'
  simp only [Nat.add_one_le_iff, Nat.cast_succ] at hh
  refine hh.mono (mul_le_mul_of_nonneg_right ?_ h.nonneg)
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  nlinarith

end Bil
end E821
