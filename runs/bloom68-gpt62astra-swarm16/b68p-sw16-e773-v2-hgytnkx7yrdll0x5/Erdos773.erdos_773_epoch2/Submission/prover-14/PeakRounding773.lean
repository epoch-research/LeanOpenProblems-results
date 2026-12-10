import Submission.PeakPadding773

/-! # Rounding and matching ordinary derivative peaks

A deterministic node is chosen on one fixed grid by the least standard residue among all
nodes within a half mesh on the circle, including ties across zero. We compare the heights
of the two *ordinary* coefficients using the radian Lipschitz estimate after a full-turn
adjustment. The common real parameter in a family of targets is never rounded.
-/

namespace Erdos773.PeakGrid
noncomputable section
open Bias

/-- Least signed integer whose grid frequency is at distance at most a half mesh from `θ`
on the real line. For circle coordinates we instead break ties by the standard residue. -/
def firstLift (P : ℕ) (θ : ℝ) : ℤ := ⌈(P:ℝ)*θ-1/2⌉

theorem firstLift_gap (P : ℕ) [NeZero P] (θ : ℝ) :
    |(firstLift P θ : ℝ)/P - θ| ≤ 1/(2*(P:ℝ)) := by
  have hP : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  rw [div_sub' hP.ne', abs_div, abs_of_pos hP, div_le_iff₀ hP,
    show 1/(2*(P:ℝ))*P = 1/2 by field_simp, abs_le]
  constructor <;> unfold firstLift
  · linarith only [Int.le_ceil ((P:ℝ)*θ-1/2)]
  · linarith only [Int.ceil_lt_add_one ((P:ℝ)*θ-1/2)]

theorem firstLift_le (P : ℕ) [NeZero P] {θ : ℝ} {j : ℤ}
    (hj : |(j:ℝ)/P-θ| ≤ 1/(2*(P:ℝ))) : firstLift P θ ≤ j := by
  have hP : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  rw [div_sub' hP.ne', abs_div, abs_of_pos hP, div_le_iff₀ hP,
    show 1/(2*(P:ℝ))*P = 1/2 by field_simp, abs_le] at hj
  apply Int.ceil_le.mpr
  linarith only [hj.1]

private theorem exists_index (P : ℕ) [NeZero P] (u : UnitAddCircle) :
    ∃ j : ℕ, j < P ∧ ‖ZMod.toAddCircle (j : ZMod P) - u‖ ≤ 1/(2*(P:ℝ)) := by
  obtain ⟨θ : ℝ, rfl⟩ := QuotientAddGroup.mk_surjective u
  let k := (firstLift P θ : ZMod P)
  refine ⟨k.val, k.val_lt, ?_⟩
  rw [ZMod.natCast_zmod_val k, show ZMod.toAddCircle k = ↑((firstLift P θ : ℝ)/P) from
    ZMod.toAddCircle_intCast _, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm.trans (firstLift_gap P θ)

/-- Least standard residue within half a mesh of a circle point. -/
def roundedCircle (P : ℕ) [NeZero P] (u : UnitAddCircle) : ZMod P := Nat.find (exists_index P u)

/-- In real turns; it is the actual node, not an independent rounding of a slope or of a
common frequency parameter. -/
def rounded (P : ℕ) [NeZero P] (θ : ℝ) : ZMod P := roundedCircle P (θ : UnitAddCircle)

theorem roundedCircle_gap (P : ℕ) [NeZero P] (u : UnitAddCircle) :
    ‖ZMod.toAddCircle (roundedCircle P u) - u‖ ≤ 1/(2*(P:ℝ)) :=
  (Nat.find_spec (exists_index P u)).2

theorem roundedCircle_least (P : ℕ) [NeZero P] {u : UnitAddCircle} {k : ZMod P}
    (hk : ‖ZMod.toAddCircle k - u‖ ≤ 1/(2*(P:ℝ))) : (roundedCircle P u).val ≤ k.val := by
  unfold roundedCircle
  rw [ZMod.val_natCast_of_lt (Nat.find_spec (exists_index P u)).1]
  exact Nat.find_min' (exists_index P u) ⟨k.val_lt, by simpa using hk⟩

theorem rounded_gap (P : ℕ) [NeZero P] (θ : ℝ) :
    ‖ZMod.toAddCircle (rounded P θ) - (θ : UnitAddCircle)‖ ≤ 1/(2*(P:ℝ)) :=
  roundedCircle_gap _ _

/-- Circle Lipschitz bound: first choose the appropriate relative integer lift. -/
theorem derivPeak_turn_lipschitz {N : ℕ} (hN : 0 < N) {f : ℤ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h : ℤ) (u v : ℝ) :
    |derivPeak N f h (2*Real.pi*u) - derivPeak N f h (2*Real.pi*v)| ≤
      6*Real.pi*N * ‖((u : UnitAddCircle) - (v : UnitAddCircle))‖ := by
  let j := round (u-v)
  have hv : derivPeak N f h (2*Real.pi*(v+j)) = derivPeak N f h (2*Real.pi*v) := by
    rw [derivPeak, mul_add, derivSum_add_full_turn]; rfl
  rw [← hv]
  apply (derivPeak_lipschitz hN hf h _ _).trans_eq
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi), ← AddCircle.coe_sub,
    UnitAddCircle.norm_eq, sub_add_eq_sub_sub]; ring

/-- Quantitative rounding cost, in the original N-normalization. -/
theorem rounded_peak_loss {N P : ℕ} [NeZero P] (hN : 0 < N) {f : ℤ → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (h : ℤ) (θ : ℝ) :
    |derivPeak N f h (gridFreq P (rounded P θ)) - derivPeak N f h (2*Real.pi*θ)| ≤
      3*Real.pi*N/P := by
  rw [gridFreq_eq]
  refine (derivPeak_turn_lipschitz hN hf h _ _).trans ?_
  rw [coe_turn]
  calc
    _ ≤ (6*Real.pi*N) * (1/(2*(P:ℝ))) := by gcongr; exact rounded_gap _ _
    _ = _ := by ring

theorem rounded_half_peak {N P : ℕ} [NeZero P] (hN : 0 < N) {f : ℤ → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) {h : ℤ} {θ τ : ℝ} (hfine : 6*Real.pi*N ≤ τ*P)
    (hp : τ ≤ derivPeak N f h (2*Real.pi*θ)) :
    τ/2 ≤ derivPeak N f h (gridFreq P (rounded P θ)) := by
  have hcost : 3*Real.pi*N/P ≤ τ/2 := (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos P))).mpr
    (by linarith only [hfine])
  linarith only [hp, (abs_sub_le_iff.mp ((rounded_peak_loss hN hf h θ).trans hcost)).2]

theorem lag_mem_of_peak {N : ℕ} {f : ℤ → ℂ} (hs : ∀ x ∉ box N, f x = 0) {h : ℤ}
    {ω τ : ℝ} (hτ : 0 < τ) (hp : τ ≤ derivPeak N f h ω) : h ∈ box (2*N) := by
  by_contra hm
  simp only [derivPeak, derivSum_off hs hm, norm_zero, zero_div] at hp
  exact hτ.not_ge hp

/-- Grid incidence for an ordinary peak specified near any given circle target. -/
theorem rounded_matched {N P : ℕ} [NeZero P] (hN : 0 < N) (hP : 6*N < P) {f : ℤ → ℂ}
    (hs : ∀ x ∉ box N, f x = 0) (hf : ∀ x, ‖f x‖ ≤ 1) {h : ℤ} {θ w τ : ℝ}
    (hτ : 0 < τ) (hfine : 6*Real.pi*N ≤ τ*P) (hp : τ ≤ derivPeak N f h (2*Real.pi*θ))
    {t : UnitAddCircle} (ht : ‖(θ : UnitAddCircle) - t‖ ≤ w) :
    ((h : ZMod P), rounded P θ) ∈ spectrum N P f (τ/2) ∧
    ‖ZMod.toAddCircle (rounded P θ) - t‖ ≤ w + 1/(2*(P:ℝ)) := by
  constructor
  · apply (mem_spectrum_iff hs hP hN (lag_mem_of_peak hs hτ hp) (coe_turn _)).mpr
    rw [← gridFreq_eq]; exact rounded_half_peak hN hf hfine hp
  · have H := dist_triangle (ZMod.toAddCircle (rounded P θ)) (θ : UnitAddCircle) t
    simp only [dist_eq_norm] at H
    linarith only [H, rounded_gap P θ, ht]

/-- All slots of one row are matched to signed multiples of the *same input real* `lam`.
`d i` controls the lag, `e i` the signed multiplier. There is no error proportional to `e i`. -/
theorem rounded_matched_family {ι : Type*} {N P : ℕ} [NeZero P] (hN : 0 < N) (hP : 6*N < P)
    (f : ι → ℤ → ℂ) (hs : ∀ i x, x ∉ box N → f i x = 0) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (d e : ι → ℤ) (a : ℤ) (lam : ℝ) (θ : ι → ℝ) {w τ : ℝ} (hτ : 0 < τ)
    (hfine : 6*Real.pi*N ≤ τ*P) (hp : ∀ i, τ ≤ derivPeak N (f i) (d i*a) (2*Real.pi*θ i))
    (ht : ∀ i, ‖((θ i - e i*lam : ℝ) : UnitAddCircle)‖ ≤ w) : ∀ i,
    (((d i*a : ℤ) : ZMod P), rounded P (θ i)) ∈ spectrum N P (f i) (τ/2) ∧
    ‖ZMod.toAddCircle (rounded P (θ i)) - ((e i*lam : ℝ) : UnitAddCircle)‖ ≤ w+1/(2*(P:ℝ)) :=
  fun i => rounded_matched hN hP (hs i) (hf i) hτ hfine (hp i) (ht i)

/-- One explicit common modulus for all peaks of height `1/K`. Primes are unnecessary. -/
def fixedSize (N : ℕ) (K : ℝ) : ℕ := ⌈32*K*N⌉₊ + 1

instance fixedSize_neZero (N : ℕ) (K : ℝ) : NeZero (fixedSize N K) :=
  ⟨Nat.succ_ne_zero _⟩

theorem fixedSize_spec {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 1 ≤ K) :
    8*N < fixedSize N K ∧ 6*Real.pi*N ≤ (1/K)*fixedSize N K ∧
    (fixedSize N K : ℝ) ≤ 34*K*N := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn := Nat.cast_nonneg (α := ℝ) N
  have hk : 0 < K := by linarith
  have hKN : (N:ℝ) ≤ K*N := by simpa using mul_le_mul_of_nonneg_right hK hn
  have hlo := Nat.le_ceil (32*K*(N:ℝ))
  have hhi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*K*(N:ℝ))
  have hb : 32*K*N ≤ (fixedSize N K : ℝ) := by
    unfold fixedSize; push_cast; linarith only [hlo]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show 8*(N:ℝ) < fixedSize N K by linarith only [hb, hKN, h₁])
  · rw [one_div_mul_eq_div, le_div_iff₀ hk]
    calc
      _ ≤ 6*4*(N:ℝ)*K := by gcongr; exact Real.pi_lt_four.le
      _ ≤ _ := by nlinarith only [hb, mul_nonneg hk.le hn]
  · unfold fixedSize; push_cast; linarith only [hhi, h₁, hKN]

end
end Erdos773.PeakGrid
