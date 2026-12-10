import Mathlib

/-! # Retained power phases on the flat split torus

Pointwise arithmetic and residue-cell estimates only. A `Lift` stores a common denominator
for C,A,E; its residuals are differences, so no compatibility hypothesis is needed. In a
lifted atom the mixed term is evaluated on the *actual* integer product `x*y`, even when
`p ∤ x`. Only the low rational part uses an inverse modulo `l.q`.
-/

namespace Erdos773.SplitPhase

noncomputable section
open scoped ComplexConjugate

/-- Positive turns, with values in ℂ. -/
abbrev turn (t : ℝ) : ℂ := Real.fourierChar t

structure Coeff where
  C : ℝ
  D : ℝ
  A : ℝ
  E : ℝ

def Coeff.eval (c : Coeff) (u w : ℝ) : ℝ :=
  c.C * (u^2 + w^2) + c.D * (u*w) + c.A*u + c.E*w

def Coeff.atom (c : Coeff) (u w : ℤ) : ℂ := Real.fourierChar (c.eval u w)

structure Lift where
  q : ℕ
  numC : ℤ
  numA : ℤ
  numE : ℤ

/-- Putting three rational approximants over their product denominator needs no reductions. -/
def Lift.common (aC aA aE : ℤ) (qC qA qE : ℕ) : Lift :=
  ⟨qC*qA*qE, aC*qA*qE, aA*qC*qE, aE*qC*qA⟩

theorem Lift.common_ratios (aC aA aE : ℤ) {qC qA qE : ℕ}
    (hC : 0 < qC) (hA : 0 < qA) (hE : 0 < qE) :
    let l := Lift.common aC aA aE qC qA qE
    (l.numC : ℝ)/l.q = (aC : ℝ)/qC ∧ (l.numA : ℝ)/l.q = (aA : ℝ)/qA ∧
      (l.numE : ℝ)/l.q = (aE : ℝ)/qE := by
  dsimp [common]
  push_cast
  have h₁ : (qC : ℝ) ≠ 0 := by positivity
  have h₂ : (qA : ℝ) ≠ 0 := by positivity
  have h₃ : (qE : ℝ) ≠ 0 := by positivity
  constructor <;> [skip; constructor] <;> field_simp

def Lift.betaC (l : Lift) (c : Coeff) : ℝ := c.C - (l.numC : ℝ)/l.q
def Lift.betaA (l : Lift) (c : Coeff) : ℝ := c.A - (l.numA : ℝ)/l.q
def Lift.betaE (l : Lift) (c : Coeff) : ℝ := c.E - (l.numE : ℝ)/l.q

/-- Residual C,A,E phase (D not included). Both arguments are real. -/
def Lift.resid (l : Lift) (c : Coeff) (u w : ℝ) : ℝ :=
  l.betaC c * (u^2 + w^2) + l.betaA c*u + l.betaE c*w

def Lift.numEval (l : Lift) (u w : ℤ) : ℤ :=
  l.numC * (u^2 + w^2) + l.numA*u + l.numE*w

def Lift.ratAtom (l : Lift) (u w : ℤ) : ℂ := turn ((l.numEval u w : ℝ)/l.q)

/-- A representative of `x/p` in the residue ring, not the integer quotient or the real ratio. -/
def Lift.uRep (l : Lift) (p : ℕ) (x : ℤ) : ℤ :=
  (((x : ZMod l.q) * (p : ZMod l.q)⁻¹).val : ℕ)

def Lift.liftRat (l : Lift) (p : ℕ) (x y : ℤ) : ℂ :=
  l.ratAtom (l.uRep p x) ((p : ℤ)*y)

def Lift.liftResid (l : Lift) (c : Coeff) (p : ℕ) (x y : ℝ) : ℝ :=
  l.resid c (x/p) (p*y)

def Lift.evalAtom (l : Lift) (c : Coeff) (p : ℕ) (x y : ℤ) : ℂ :=
  l.liftRat p x y * turn (c.D*x*y + l.liftResid c p x y)

/-- Rational carrier, split off only after a major approximation to D (or D₁ − D₂). -/
def ratCarrier (a : ℤ) (d : ℕ) (x y : ℤ) : ℂ := turn ((a : ℝ)/d*x*y)

private theorem turn_add (s t : ℝ) : turn (s+t) = turn s * turn t := by
  simp only [turn, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem turn_int (k : ℤ) : turn k = 1 := by
  rw [turn, Real.fourierChar_apply', Circle.exp_two_pi_mul_int, Circle.coe_one]

/-- Rational turns agree exactly (not just approximately) on integer residue classes. -/
theorem turn_div_congr {q : ℕ} {u v : ℤ} (h : u ≡ v [ZMOD q]) :
    turn ((u : ℝ)/q) = turn ((v : ℝ)/q) := by
  obtain rfl | hq := eq_or_ne q 0
  · simp
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp h
  have e : ((u + (q : ℤ)*k : ℤ) : ℝ)/q = u/q + (k : ℝ) := by
    push_cast
    field_simp
  rw [e, turn_add, turn_int, mul_one]

theorem ratCarrier_congr (a : ℤ) {d q : ℕ} (hd : d ∣ q) {x x' y y' : ℤ}
    (hx : x ≡ x' [ZMOD q]) (hy : y ≡ y' [ZMOD q]) :
    ratCarrier a d x y = ratCarrier a d x' y' := by
  have hz : (d : ℤ) ∣ q := by exact_mod_cast hd
  have eqn (v w : ℤ) : ratCarrier a d v w = turn (((a*v*w : ℤ) : ℝ)/d) := by
    apply congrArg turn
    push_cast
    ring
  rw [eqn, eqn]
  exact turn_div_congr (((hx.of_dvd hz).mul_left a).mul (hy.of_dvd hz))

theorem Lift.ratAtom_congr (l : Lift) {u u' w w' : ℤ}
    (hu : u ≡ u' [ZMOD l.q]) (hw : w ≡ w' [ZMOD l.q]) :
    l.ratAtom u w = l.ratAtom u' w' :=
  turn_div_congr (((((hu.pow 2).add (hw.pow 2)).mul_left l.numC).add
    (hu.mul_left l.numA)).add (hw.mul_left l.numE))

theorem Lift.uRep_congr (l : Lift) (p : ℕ) {x x' : ℤ} (hx : x ≡ x' [ZMOD l.q]) :
    l.uRep p x = l.uRep p x' := by
  simp only [uRep, (ZMod.intCast_eq_intCast_iff _ _ _).2 hx]

theorem Lift.liftRat_congr (l : Lift) (p : ℕ) {q : ℕ} (hd : l.q ∣ q) {x x' y y' : ℤ}
    (hx : x ≡ x' [ZMOD q]) (hy : y ≡ y' [ZMOD q]) :
    l.liftRat p x y = l.liftRat p x' y' := by
  have hz : (l.q : ℤ) ∣ q := by exact_mod_cast hd
  unfold liftRat
  rw [l.uRep_congr p (hx.of_dvd hz)]
  exact l.ratAtom_congr .rfl ((hy.of_dvd hz).mul_left _)

theorem Lift.uRep_mul (l : Lift) {p : ℕ} (hq : 0 < l.q) (hc : p.Coprime l.q) (z : ℤ) :
    l.uRep p (z*p) ≡ z [ZMOD l.q] := by
  let : NeZero l.q := ⟨hq.ne'⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simp only [uRep, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, mul_assoc,
    ZMod.coe_mul_inv_eq_one p hc, mul_one]

theorem Lift.atom_decompose (l : Lift) (c : Coeff) (u w : ℤ) :
    c.atom u w = l.ratAtom u w * turn (c.D*u*w + l.resid c u w) := by
  rw [ratAtom, ← turn_add]
  apply congrArg turn
  unfold Coeff.eval numEval resid betaC betaA betaE
  push_cast
  ring

/-- The extension is the original, signed integer atom on the divisible sample. -/
theorem Lift.evalAtom_mul (l : Lift) (c : Coeff) {p : ℕ} (hq : 0 < l.q)
    (hc : p.Coprime l.q) (hp : 0 < p) (z y : ℤ) :
    l.evalAtom c p (z*p) y = c.atom z ((p : ℤ)*y) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [l.atom_decompose c, evalAtom, liftRat, l.ratAtom_congr (l.uRep_mul hq hc z) .rfl]
  congr 1
  apply congrArg turn
  simp only [liftResid, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ hp']
  ring

@[simp] theorem Coeff.norm_atom (c : Coeff) (u w : ℤ) : ‖c.atom u w‖ = 1 :=
  Circle.norm_coe _

@[simp] theorem Lift.norm_liftRat (l : Lift) (p : ℕ) (x y : ℤ) : ‖l.liftRat p x y‖ = 1 :=
  Circle.norm_coe _

@[simp] theorem Lift.norm_evalAtom (l : Lift) (c : Coeff) (p : ℕ) (x y : ℤ) :
    ‖l.evalAtom c p x y‖ = 1 := by rw [evalAtom, norm_mul, l.norm_liftRat, Circle.norm_coe, one_mul]

private theorem split_carrier {r : ℂ} {a : ℤ} {d : ℕ} {D β t : ℝ} {x y : ℤ}
    (hD : D = (a : ℝ)/d + β) :
    r * turn (D*x*y + t) = (ratCarrier a d x y * r) * turn (β*x*y + t) := by
  rw [show D*x*y + t = (a : ℝ)/d*x*y + (β*x*y + t) by rw [hD]; ring, turn_add]
  unfold ratCarrier
  ring

theorem Lift.evalAtom_split (l : Lift) (c : Coeff) {a : ℤ} {d : ℕ} {β : ℝ}
    (hD : c.D = (a : ℝ)/d + β) (p : ℕ) (x y : ℤ) :
    l.evalAtom c p x y = (ratCarrier a d x y * l.liftRat p x y) *
      turn (β*x*y + l.liftResid c p x y) := split_carrier hD

theorem Lift.atom_split (l : Lift) (c : Coeff) {a : ℤ} {d : ℕ} {β : ℝ}
    (hD : c.D = (a : ℝ)/d + β) (u w : ℤ) :
    c.atom u w = (ratCarrier a d u w * l.ratAtom u w) * turn (β*u*w + l.resid c u w) :=
  (l.atom_decompose c u w).trans (split_carrier hD)

/-- Only the carrier *difference* is split. The two individual D's can both be minor. -/
theorem evalAtom_mul_conj_split (l₁ l₂ : Lift) (c₁ c₂ : Coeff) {a : ℤ} {d : ℕ} {β : ℝ}
    (hD : c₁.D - c₂.D = (a : ℝ)/d + β) (m n : ℕ) (x y : ℤ) :
    l₁.evalAtom c₁ m x y * conj (l₂.evalAtom c₂ n x y) =
      (ratCarrier a d x y * l₁.liftRat m x y * conj (l₂.liftRat n x y)) *
      turn (β*x*y + l₁.liftResid c₁ m x y - l₂.liftResid c₂ n x y) := by
  let s := c₁.D*x*y + l₁.liftResid c₁ m x y
  let t := c₂.D*x*y + l₂.liftResid c₂ n x y
  have e : s + -t = (a : ℝ)/d*x*y + (β*x*y + l₁.liftResid c₁ m x y - l₂.liftResid c₂ n x y) := by
    dsimp [s, t]
    linear_combination (x : ℝ)*y*hD
  calc
    _ = (l₁.liftRat m x y * conj (l₂.liftRat n x y)) * turn (s + -t) := by
      have ht : conj (turn t) = turn (-t) := Circle.starRingEnd_addChar t
      rw [turn_add, ← ht]
      unfold Lift.evalAtom
      rw [map_mul]
      dsimp only [s, t]
      ring
    _ = _ := by rw [e, turn_add]; unfold ratCarrier; ring

/-- Chord length is bounded by arc length, with turns rather than radians. -/
theorem norm_turn_sub_le (s t : ℝ) : ‖turn s - turn t‖ ≤ 2*Real.pi*|s-t| := by
  have e : turn s - turn t = (turn (s-t) - 1) * turn t := by
    rw [sub_mul, one_mul, ← turn_add, sub_add_cancel]
  rw [e, norm_mul, Circle.norm_coe, mul_one]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(s-t))
  rw [turn, Real.fourierChar_apply, mul_comm _ Complex.I]
  simpa only [Real.norm_eq_abs, abs_mul (2*Real.pi), abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)] using h

private theorem fixed_factor_osc {r : ℂ} {s t d B : ℝ}
    (hr : ‖r‖ = 1) (h : |s-t| ≤ |d| * B) :
    ‖r * turn s - r * turn t‖ ≤ 2*Real.pi*|d| * B := by
  rw [← mul_sub, norm_mul, hr, one_mul, mul_assoc (2*Real.pi)]
  exact (norm_turn_sub_le s t).trans (mul_le_mul_of_nonneg_left h (by positivity))

private theorem abs_sum_box {x x' S : ℝ} (hx : |x| ≤ S) (hx' : |x'| ≤ S) : |x+x'| ≤ 2*S :=
  (abs_add_le _ _).trans (by linarith)

/-- Real estimate before exponentiation, valid also for clamped arguments in the box. -/
theorem Lift.liftResid_osc (l : Lift) (c : Coeff) {p : ℕ} {M S x x' : ℝ} (y : ℝ)
    (hM : 0 < M) (hp : M ≤ p) (hx : |x| ≤ S) (hx' : |x'| ≤ S) :
    |l.liftResid c p x y - l.liftResid c p x' y| ≤
      |x-x'| * (|l.betaC c| * (2*S)/M^2 + |l.betaA c|/M) := by
  have e : l.liftResid c p x y - l.liftResid c p x' y =
      (x-x')*(l.betaC c*(x+x')/(p : ℝ)^2 + l.betaA c/p) := by
    unfold liftResid resid
    ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  have hS := (abs_nonneg x).trans hx
  simp only [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (p : ℝ)), abs_of_nonneg (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  exact add_le_add (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (abs_sum_box hx hx') (abs_nonneg _)) (by positivity)
    (pow_le_pow_left₀ hM.le hp 2)) (div_le_div_of_nonneg_left (abs_nonneg _) hM hp)

private theorem abs_pair_diff (a b c a' b' c' : ℝ) :
    |a+b-c-(a'+b'-c')| ≤ |a-a'|+|b-b'|+|c-c'| := by
  rw [show a+b-c-(a'+b'-c') = ((a-a')+(b-b'))-(c-c') by ring]
  exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)

/-- Real lifted product phase after its three rational factors have been removed. -/
theorem pairResid_osc (l₁ l₂ : Lift) (c₁ c₂ : Coeff) {m n : ℕ} {M S x x' : ℝ} (β y : ℝ)
    (hM : 0 < M) (hm : M ≤ m) (hn : M ≤ n) (hx : |x| ≤ S) (hx' : |x'| ≤ S) :
    |(β*x*y + l₁.liftResid c₁ m x y - l₂.liftResid c₂ n x y) -
      (β*x'*y + l₁.liftResid c₁ m x' y - l₂.liftResid c₂ n x' y)| ≤ |x-x'| *
      (|β*y| + (|l₁.betaC c₁|+|l₂.betaC c₂|)*(2*S)/M^2 + (|l₁.betaA c₁|+|l₂.betaA c₂|)/M) := by
  have e : |β*x*y-β*x'*y| = |x-x'| * |β*y| := by rw [show β*x*y-β*x'*y = (x-x')*(β*y) by ring, abs_mul]
  apply (abs_pair_diff ..).trans
  rw [e]
  calc
    _ ≤ _ := add_le_add (add_le_add_right (l₁.liftResid_osc c₁ y hM hm hx hx') _)
      (l₂.liftResid_osc c₂ y hM hn hx hx')
    _ = _ := by ring

/-- Exact integer atom uses real U,W residuals. At fixed U neither βA nor U² varies. -/
theorem Lift.resid_w_osc (l : Lift) (c : Coeff) (β u : ℝ) {w w' W : ℝ}
    (hw : |w| ≤ W) (hw' : |w'| ≤ W) :
    |(β*u*w + l.resid c u w) - (β*u*w' + l.resid c u w')| ≤
      |w-w'| * (|β*u| + |l.betaC c| * (2*W) + |l.betaE c|) := by
  have e : (β*u*w + l.resid c u w) - (β*u*w' + l.resid c u w') =
      (w-w')*(β*u + l.betaC c*(w+w') + l.betaE c) := by unfold resid; ring
  rw [e, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ (|β*u| + |l.betaC c*(w+w')|) + |l.betaE c| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by
      rw [abs_mul (l.betaC c)]
      gcongr
      exact abs_sum_box hw hw'

/-- Major comparison at fixed y. The per-side rational parts and the rational carrier
are constant as *turns* on a common residue class; the bound has no modulus loss. -/
theorem evalAtom_mul_conj_osc (l₁ l₂ : Lift) (c₁ c₂ : Coeff) {a : ℤ} {d q m n : ℕ}
    {β M S : ℝ} {x x' : ℤ} (y : ℤ) (hD : c₁.D - c₂.D = (a : ℝ)/d + β)
    (hd : d ∣ q) (h₁ : l₁.q ∣ q) (h₂ : l₂.q ∣ q) (hq : x ≡ x' [ZMOD q])
    (hM : 0 < M) (hm : M ≤ m) (hn : M ≤ n) (hx : |(x : ℝ)| ≤ S) (hx' : |(x' : ℝ)| ≤ S) :
    ‖l₁.evalAtom c₁ m x y * conj (l₂.evalAtom c₂ n x y) -
      l₁.evalAtom c₁ m x' y * conj (l₂.evalAtom c₂ n x' y)‖ ≤ 2*Real.pi*|(x : ℝ)-x'| *
      (|β*y| + (|l₁.betaC c₁|+|l₂.betaC c₂|)*(2*S)/M^2 + (|l₁.betaA c₁|+|l₂.betaA c₂|)/M) := by
  have hy : y ≡ y [ZMOD q] := .rfl
  rw [evalAtom_mul_conj_split _ _ _ _ hD m n x y, evalAtom_mul_conj_split _ _ _ _ hD m n x' y,
    ratCarrier_congr a hd hq hy, l₁.liftRat_congr m h₁ hq hy, l₂.liftRat_congr n h₂ hq hy]
  apply fixed_factor_osc _ (pairResid_osc _ _ _ _ β y hM hm hn hx hx')
  simp only [norm_mul, Complex.norm_conj, Lift.norm_liftRat, ratCarrier, Circle.norm_coe, mul_one]

/-- Single-side comparison, equivalently the product against the constant atom 1. -/
theorem evalAtom_osc (l : Lift) (c : Coeff) {a : ℤ} {d q p : ℕ} {β M S : ℝ} {x x' : ℤ}
    (y : ℤ) (hD : c.D = (a : ℝ)/d + β) (hd : d ∣ q) (hl : l.q ∣ q) (hq : x ≡ x' [ZMOD q])
    (hM : 0 < M) (hp : M ≤ p) (hx : |(x : ℝ)| ≤ S) (hx' : |(x' : ℝ)| ≤ S) :
    ‖l.evalAtom c p x y - l.evalAtom c p x' y‖ ≤ 2*Real.pi*|(x : ℝ)-x'| *
      (|β*y| + |l.betaC c| * (2*S)/M^2 + |l.betaA c|/M) := by
  let c₀ : Coeff := ⟨0, 0, 0, 0⟩
  let l₀ : Lift := ⟨1, 0, 0, 0⟩
  have hz (X : ℤ) : l₀.evalAtom c₀ p X y = 1 := by
    simp [Lift.evalAtom, Lift.liftResid, Lift.resid, Lift.betaC, Lift.betaA, Lift.betaE,
      Lift.liftRat, Lift.ratAtom, Lift.numEval, l₀, c₀, turn]
  have h := evalAtom_mul_conj_osc l l₀ c c₀ y (by simpa [c₀] using hD) hd hl (one_dvd _) hq
    hM hp hp hx hx'
  simpa [hz, l₀, c₀, Lift.betaC, Lift.betaA] using h

/-- On the true integer U,W box, varying W in a residue cell has no βA cost and does
not require any inverse modulo q. Take `W = W₀ = pV` in the second relatticing. -/
theorem atom_w_osc (l : Lift) (c : Coeff) {a : ℤ} {d q : ℕ} {β W : ℝ} (u : ℤ)
    {w w' : ℤ} (hD : c.D = (a : ℝ)/d + β) (hd : d ∣ q) (hl : l.q ∣ q)
    (hq : w ≡ w' [ZMOD q]) (hw : |(w : ℝ)| ≤ W) (hw' : |(w' : ℝ)| ≤ W) :
    ‖c.atom u w - c.atom u w'‖ ≤ 2*Real.pi*|(w : ℝ)-w'| *
      (|β*u| + |l.betaC c| * (2*W) + |l.betaE c|) := by
  rw [l.atom_split c hD u w, l.atom_split c hD u w', ratCarrier_congr a hd (Int.ModEq.refl u) hq,
    l.ratAtom_congr (Int.ModEq.refl u) (hq.of_dvd (Int.natCast_dvd_natCast.mpr hl))]
  apply fixed_factor_osc _ (l.resid_w_osc c β u hw hw')
  rw [norm_mul, ratCarrier, Lift.ratAtom, Circle.norm_coe, Circle.norm_coe, one_mul]

end
end Erdos773.SplitPhase
