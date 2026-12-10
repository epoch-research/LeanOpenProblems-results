import FormalConjecturesUtil

/-!
# Whitney bins for a finite interval

For `d` the distance to the nearer endpoint, use the dyadic shell of `d + 1`.
Its lower edge `w` satisfies `w ≤ d + 1 < 2 * w`. On each side of the interval
we divide each shell into `K` bins. The shift by one makes the same construction
work at an endpoint: distance strictly less than its shell width `1` must be zero.
-/

namespace Erdos66.ABBA

private def depth {n : ℕ} (x : Fin n) : ℕ := min x.val (n - 1 - x.val)

private def side {n : ℕ} (x : Fin n) : Fin 2 :=
  if x.val ≤ n - 1 - x.val then 0 else 1

private def level {n : ℕ} (x : Fin n) : Fin (Nat.log 2 n + 1) :=
  ⟨Nat.log 2 (depth x + 1), Nat.lt_succ_of_le (Nat.log_mono_right
    (Nat.succ_le_of_lt (lt_of_le_of_lt (min_le_left _ _) x.isLt)))⟩

private def width (d : ℕ) : ℕ := 2 ^ Nat.log 2 (d + 1)

private theorem width_pos (d : ℕ) : 0 < width d := pow_pos (by decide : 0 < (2 : ℕ)) _

private theorem width_le (d : ℕ) : width d ≤ d + 1 :=
  Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)

private def bucket (K d : ℕ) [NeZero K] : Fin K :=
  ⟨K * (d + 1 - width d) / width d, by
    apply (Nat.div_lt_iff_lt_mul (width_pos d)).2
    apply Nat.mul_lt_mul_of_pos_left _ (NeZero.pos K)
    have hu : d + 1 < width d * 2 := by
      simpa only [width, pow_succ] using Nat.lt_pow_succ_log_self Nat.one_lt_two (d + 1)
    omega⟩

/-- Encode the side, the bin within the shell, and the dyadic level in a single `Fin`. -/
def bin (K n : ℕ) [NeZero K] (x : Fin n) : Fin (2 * K * (Nat.log 2 n + 1)) :=
  finProdFinEquiv (finProdFinEquiv (side x, bucket K (depth x)), level x)

private theorem dist_lt_of_div_eq {a b w : ℕ} (hw : 0 < w) (h : a / w = b / w) :
    Nat.dist a b < w := by
  have ha := Nat.div_add_mod a w
  rw [h] at ha
  have hb := Nat.div_add_mod b w
  have hra := Nat.mod_lt a hw
  have hrb := Nat.mod_lt b hw
  unfold Nat.dist
  omega

private theorem close_depths {K d e : ℕ} [NeZero K]
    (hj : Nat.log 2 (d + 1) = Nat.log 2 (e + 1)) (hb : bucket K d = bucket K e) :
    K * Nat.dist d e ≤ d ∧ K * Nat.dist d e ≤ e := by
  have hw : width e = width d := congrArg (fun j : ℕ => 2 ^ j) hj.symm
  have hq := congrArg Fin.val hb
  change K * (d + 1 - width d) / width d = K * (e + 1 - width e) / width e at hq
  rw [hw] at hq
  have hlt := dist_lt_of_div_eq (width_pos d) hq
  have hd := width_le d
  have he : width d ≤ e + 1 := hw ▸ width_le e
  have hshift : Nat.dist (d + 1 - width d) (e + 1 - width d) = Nat.dist d e := by
    unfold Nat.dist
    omega
  rw [Nat.dist_mul_left, hshift] at hlt
  exact ⟨Nat.le_of_lt_succ (hlt.trans_le hd), Nat.le_of_lt_succ (hlt.trans_le he)⟩

private theorem dist_depth_eq {n : ℕ} {x y : Fin n} (h : side x = side y) :
    Nat.dist (depth x) (depth y) = Nat.dist x.val y.val := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases h₁ : x.val ≤ n - 1 - x.val <;> by_cases h₂ : y.val ≤ n - 1 - y.val <;>
    simp [side, h₁, h₂] at h <;> unfold depth Nat.dist <;> omega

/-- Equal bins bound the scaled distance by the depth of **each** point. -/
theorem bin_spec {K n : ℕ} [NeZero K] {x y : Fin n} (h : bin K n x = bin K n y) :
    K * Nat.dist x.val y.val ≤ min x.val (n - 1 - x.val) ∧
    K * Nat.dist x.val y.val ≤ min y.val (n - 1 - y.val) := by
  have hp := finProdFinEquiv.injective h
  have hs := finProdFinEquiv.injective (congrArg Prod.fst hp)
  have hj : Nat.log 2 (depth x + 1) = Nat.log 2 (depth y + 1) :=
    congrArg Fin.val (congrArg Prod.snd hp)
  have hc := close_depths hj (congrArg Prod.snd hs)
  rw [dist_depth_eq (congrArg Prod.fst hs)] at hc
  exact hc

/-- A logarithmic-size endpoint-adapted coloring, valid for every interval length `n`. -/
theorem exists_whitney_coloring (K n : ℕ) (hK : 0 < K) :
    ∃ col : Fin n → Fin (2 * K * (Nat.log 2 n + 1)), ∀ x y : Fin n, col x = col y →
      K * Nat.dist x.val y.val ≤ min x.val (n - 1 - x.val) ∧
      K * Nat.dist x.val y.val ≤ min y.val (n - 1 - y.val) := by
  let : NeZero K := ⟨hK.ne'⟩
  exact ⟨bin K n, fun _ _ h => bin_spec h⟩

end Erdos66.ABBA
