import Submission.Proof.PolarSchedule
import Submission.Proof.PolarShrink

/-! # Integer child radii and summed strict-leaf prices

A geometric cut at dyadic base `2^k` gets an integer child scale by rounding the
prescribed upper radius up. The parent/child ratio is bounded *above* as well,
so a parent cap can be used to reprice large disjoint child peels.
-/
namespace Polar24
open Finset Filter
noncomputable section

/-- Preassigned integer radius following a real-ratio cut. -/
def childRadius (r : ℝ) (R : ℕ) : ℕ := ⌈r * (R:ℝ)⌉₊

/-- Rounding costs at most a factor of two in scale once the parent is large.
The constants are chosen before the instance. -/
theorem round_radii {r : ℝ} (hr : 0 < r) (hhalf : r < 1/2) :
    ∃ R₀ H : ℕ, 1 ≤ R₀ ∧ 1 ≤ H ∧ ∀ R ≥ R₀,
      let k := childRadius r R
      1 ≤ k ∧ 2*k ≤ R ∧ R ≤ H*k ∧ r*(R:ℝ) ≤ k ∧ (k:ℝ) ≤ 2*(r*R) := by
  let R₀ := ⌈max (1/r) (1/(1/2-r))⌉₊ + 1
  let H := ⌈1/r⌉₊
  have hH : 1 ≤ H := Nat.one_le_ceil_iff.mpr (by positivity)
  refine ⟨R₀,H,by dsimp [R₀];omega,hH,?_⟩
  intro R hR
  have hbd : max (1/r) (1/(1/2-r)) ≤ (R:ℝ) := calc
    _ ≤ ((R₀:ℕ):ℝ) := (Nat.le_ceil _).trans (by dsimp [R₀];norm_num)
    _ ≤ R := by exact_mod_cast hR
  have hLo := (div_le_iff₀ hr).mp ((le_max_left ..).trans hbd)
  have hHi := (div_le_iff₀ (show 0 < 1/2-r by linarith)).mp ((le_max_right ..).trans hbd)
  let k := childRadius r R
  have hlev : r*(R:ℝ) ≤ k := Nat.le_ceil _
  have hku : (k:ℝ) ≤ r*R + 1 := (Nat.ceil_lt_add_one (mul_nonneg hr.le (Nat.cast_nonneg _))).le
  have hHprod : (1:ℝ) ≤ (H:ℝ)*r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  refine ⟨Nat.one_le_ceil_iff.mpr (by nlinarith), ?_, ?_, hlev, by linarith [mul_comm r (R:ℝ)]⟩
  · exact_mod_cast (by nlinarith : 2*(k:ℝ) ≤ R)
  · exact_mod_cast (calc (R:ℝ) ≤ ((H:ℝ)*r)*R := by nlinarith [mul_nonneg (sub_nonneg.mpr hHprod) (Nat.cast_nonneg (α:=ℝ) R)]
                        _ ≤ (H:ℝ)*k := by rw [mul_assoc];gcongr)

/-- Dyadic base (as an integer), thresholds realized by the scheduled integer powers. -/
structure LeafBudget (a b R R' H : ℕ) (X Y : ℝ) : Prop where
  pos : 1 ≤ R'
  smaller : 2 * R' ≤ R
  comparable : R ≤ H * R'
  red : X ≤ (R':ℝ)^a
  blue : Y ≤ (R':ℝ)^b

universe w
/-- Uniform natural-scale version of the two-pass contraction. The optional finite family of
leaves is arbitrary, so one may use it on sublists or repetitions indexed by different names.
The final exponent matches `PolarClaims5.price` definitionally. -/
theorem Schedule.eventually_rounded {a b h j cx cy : ℕ} (s : Schedule a b h j cx cy)
    (ha : 0 < a) (hb : 0 < b) (K : ℝ) (l : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      let B : ℝ := (2^k : ℕ)
      let Xdeg := B^s.u
      let Ydeg := B^s.v
      let env := K*(1+Real.log B)^l
      let p := ((a+b-1:ℕ):ℝ)+ε
      let r := cRat K l s.L k
      ∃ R₀ H : ℕ, 1 ≤ R₀ ∧ 1 ≤ H ∧ ∀ R ≥ R₀,
        let kid := childRadius r R
        1 ≤ kid ∧ 2*kid ≤ R ∧ R ≤ H*kid ∧
        ∀ {x y : ℝ}, x ≤ (R:ℝ)^a → y ≤ (R:ℝ)^b →
        ∀ {ι : Type w} (J : Finset ι) (X Y : ι → ℝ), (J.card:ℝ) ≤ env*(Xdeg^h * Ydeg^j) →
          (∀ i ∈ J, X i ≤ env*x/(Xdeg^h * Ydeg^cy)) →
          (∀ i ∈ J, Y i ≤ env*y/(Xdeg^cx * Ydeg^j)) →
          (∀ i ∈ J, LeafBudget a b R kid H (X i) (Y i)) ∧
          (∑ _i ∈ J, (kid:ℝ)^p) ≤ η*(R:ℝ)^p := by
  let p := ((a+b-1:ℕ):ℝ)+ε
  have hp : 0 ≤ p := by dsimp [p];positivity
  have h₂ : (0:ℝ) < (2:ℝ)^p := by positivity
  filter_upwards [eventually_twoPass_shrink ha hb s.pos s.red s.blue s.cells K l hε
    (div_pos hη h₂)] with k hk
  obtain ⟨h₁,hhalf,hunif⟩ := hk
  obtain ⟨R₀,H,h₀,hH,hround⟩ := round_radii h₁ hhalf
  refine ⟨R₀,H,h₀,hH,?_⟩
  intro R hR
  let r := cRat K l s.L k
  let kid := childRadius r R
  obtain ⟨hpos,hsmall,hcomp,hlo,hhi⟩ := hround R hR
  refine ⟨hpos,hsmall,hcomp,?_⟩
  intro x y hx hy ι J X Y hj hX hY
  obtain ⟨hc,hsum⟩ := hunif (show (1:ℝ) ≤ R by exact_mod_cast h₀.trans hR) hx hy J X Y hj hX hY
  have hn : 0 ≤ r*(R:ℝ) := mul_nonneg h₁.le (Nat.cast_nonneg _)
  refine ⟨fun i hi ↦ ⟨hpos,hsmall,hcomp,(hc i hi).1.trans (pow_le_pow_left₀ hn hlo a),
    (hc i hi).2.trans (pow_le_pow_left₀ hn hlo b)⟩,?_⟩
  calc
    _ = (J.card:ℝ) * (kid:ℝ)^p := by simp [kid,r,p]
    _ ≤ (J.card:ℝ) * (2*(r*(R:ℝ)))^p := by gcongr
    _ = (2:ℝ)^p * ((J.card:ℝ)*(r*(R:ℝ))^p) := by rw [Real.mul_rpow (by norm_num) hn];ring
    _ ≤ (2:ℝ)^p * ((η/2^p)*(R:ℝ)^p) := mul_le_mul_of_nonneg_left hsum h₂.le
    _ = η*(R:ℝ)^p := by field_simp [h₂.ne']

end
end Polar24
