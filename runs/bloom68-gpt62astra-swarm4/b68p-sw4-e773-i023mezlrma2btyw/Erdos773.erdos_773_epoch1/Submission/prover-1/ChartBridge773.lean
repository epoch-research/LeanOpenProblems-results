import Submission.P773Kernel
import Submission.P773NativeData

/-! # From the Gaussian raw form to a positive primitive chart

All coordinates are signed integers. The branch of a Gaussian label has only
three bits; after it is fixed the four test functions do not depend on the
label. No bound on the number of labels is used in this file.
-/

namespace ChartBridge773

open Finset P773Kernel P773Native
open scoped BigOperators ComplexConjugate
noncomputable section

/-- Major and minor absolute coordinates; never choose a representative modulo a modulus. -/
def major (b : G) : ℕ := max b.re.natAbs b.im.natAbs

def minor (b : G) : ℕ := min b.re.natAbs b.im.natAbs

def dirsMN (m n : ℕ) : Dirs := ⟨m^2+n^2, m^2-n^2, 2*m*n⟩

def dirs (b : G) : Dirs := dirsMN (major b) (minor b)

theorem num_eq (b : G) : num b = b.re.natAbs^2 + b.im.natAbs^2 := by
  simpa only [num, sq] using GaussianInt.natAbs_norm_eq b

theorem num_mul (a b : G) : num (a*b) = num a * num b := by
  rw [num, Zsqrtd.norm_mul, Int.natAbs_mul]; rfl

theorem minor_le_major (b : G) : minor b ≤ major b :=
  (min_le_left ..).trans (le_max_left ..)

theorem major_sq_add_minor_sq (b : G) : major b ^ 2 + minor b ^ 2 = num b := by
  rcases le_total b.re.natAbs b.im.natAbs with h | h <;>
    simp [major, minor, num_eq, h, add_comm]

theorem dirs_q (b : G) : (dirs b).q = num b := major_sq_add_minor_sq b

/-- Squarefreeness prevents any common factor of the two absolute coordinates. -/
theorem major_minor_coprime {b : G} (hsq : Squarefree (num b)) : (major b).Coprime (minor b) := by
  let m := major b
  let n := minor b
  change Nat.gcd m n = 1
  apply Nat.isUnit_iff.mp (hsq _ ?_)
  rw [← major_sq_add_minor_sq]; change m.gcd n * m.gcd n ∣ m^2+n^2
  rw [sq, sq]; exact dvd_add (mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
    (mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))

theorem minor_pos {b : G} (h1 : 1 < num b) (hsq : Squarefree (num b)) : 0 < minor b := by
  by_contra! hz
  have h0 : minor b = 0 := by omega
  have hco := (major_minor_coprime hsq).gcd_eq_one
  simp only [h0, Nat.gcd_zero_right] at hco
  have := major_sq_add_minor_sq b
  simp [hco, h0] at this; omega

theorem minor_lt_major {b : G} (ho : Odd (num b)) : minor b < major b := by
  apply lt_of_le_of_ne (minor_le_major b)
  intro he
  rw [← major_sq_add_minor_sq, he] at ho
  exact Nat.ne_of_odd_add ho rfl

/-- Positivity, all three coprimalities and the exact Pythagorean identity. -/
theorem dirsMN_proper {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hc : m.Coprime n)
    (ho : Odd (m^2+n^2)) : (dirsMN m n).Proper := by
  let c := dirsMN m n
  have hm : 0 < m := hn.trans hmn
  have hle : n^2 ≤ m^2 := Nat.pow_le_pow_left hmn.le _
  have hpar := Nat.odd_add.mp ho
  rw [Nat.odd_pow_iff (by decide), Nat.even_pow' (by decide), Nat.odd_iff, Nat.even_iff] at hpar
  have hpi : (m:ℤ)%2=0 ∧ (n:ℤ)%2=1 ∨ (m:ℤ)%2=1 ∧ (n:ℤ)%2=0 := by omega
  have H : PythagoreanTriple (c.u:ℤ) c.v c.q ∧ Int.gcd c.u c.v = 1 := by
    apply PythagoreanTriple.coprime_classification.mpr
    refine ⟨m,n,Or.inl ⟨?_,?_⟩,Or.inl ?_, ?_,hpi⟩
    · simp [c, dirsMN, Nat.cast_sub hle]
    · simp [c, dirsMN]
    · simp [c, dirsMN]
    · simpa only [Int.gcd_natCast_natCast] using hc.gcd_eq_one
  have huv : c.u.Coprime c.v := by simpa only [Int.gcd_natCast_natCast] using H.2
  have hvq : c.v.Coprime c.q := by simpa only [Int.gcd_natCast_natCast] using H.1.coprime_of_coprime H.2
  have huq : c.u.Coprime c.q := by
    have hp := H.1.symm.coprime_of_coprime (by rw [Int.gcd_comm]; exact H.2)
    simpa only [Int.gcd_natCast_natCast] using hp
  refine ⟨?_,?_,?_,huq.symm,hvq.symm,huv,?_⟩
  · dsimp [dirsMN]; positivity
  · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hmn (by decide))
  · dsimp [dirsMN]; positivity
  · change c.u^2+c.v^2=c.q^2
    simpa only [sq] using (show c.u*c.u+c.v*c.v=c.q*c.q by exact_mod_cast H.1.eq)

theorem dirs_proper {b : G} (h1 : 1 < num b) (hsq : Squarefree (num b)) (ho : Odd (num b)) :
    (dirs b).Proper :=
  dirsMN_proper (minor_pos h1 hsq) (minor_lt_major ho) (major_minor_coprime hsq)
    (by rwa [major_sq_add_minor_sq])

/-- Exact signed lattice parametrization (the primitive_chart argument of Audit773Chart).
The reverse implication constructs integral Gaussian coordinates without dividing a sum. -/
theorem primitive_chart (m n x y z s : ℤ) (hc : IsCoprime m n) (ho : Odd (m^2+n^2)) :
    (∃ k l : ℤ, x = m*k-n*l ∧ y = n*k+m*l ∧ z = m*k+n*l ∧ s = m*l-n*k) ↔
    (m^2+n^2)*z = (m^2-n^2)*x+(2*m*n)*y ∧
    (m^2+n^2)*s = -(2*m*n)*x+(m^2-n^2)*y := by
  constructor
  · rintro ⟨k,l,rfl,rfl,rfl,rfl⟩; constructor <;> ring
  intro ⟨h₁,h₂⟩
  have hcop : IsCoprime (m^2+n^2) (2*m) := by
    apply (Int.isCoprime_two_right.mpr ho).mul_right
    have hnm : IsCoprime (n^2) m := hc.symm.pow_left
    simpa [pow_two] using hnm.mul_add_left_left m
  have hnz : m^2+n^2 ≠ 0 := by rintro he; rw [he, Int.odd_iff] at ho; norm_num at ho
  have hdiv₁ : m^2+n^2 ∣ m*x+n*y := by
    apply hcop.dvd_of_dvd_mul_left; use z+x; linear_combination -h₁
  have hdiv₂ : m^2+n^2 ∣ m*y-n*x := by
    apply hcop.dvd_of_dvd_mul_left; use s+y; linear_combination -h₂
  obtain ⟨k,hk⟩ := hdiv₁; obtain ⟨l,hl⟩ := hdiv₂
  refine ⟨k,l,?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ hnz
  · linear_combination m*hk - n*hl
  · linear_combination n*hk + m*hl
  · linear_combination h₁ + m*hk + n*hl
  · linear_combination h₂ - n*hk + m*hl

/-- The native and kernel integer boxes have definitionally the same endpoints. -/
theorem box_eq_rootI (N : ℕ) : MidpointCombGram773.box N = rootI N := rfl

private theorem mem_root_iff {x : ℤ} {N : ℕ} : x ∈ rootI N ↔ x.natAbs ≤ N := by
  rw [rootI, mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le]

/-- No lost tail: the FIRST endpoint alone bounds α. The analytic lower bound
`|b| ≥ P` is expressed exactly as the natural inequality `P² ≤ num b`. -/
theorem mem_alphaBox_of_mul {P N : ℕ} {a b : G} (hP : 0 < P) (hsize : P^2 ≤ num b)
    (hx : (a*b).re ∈ rootI N) (hy : (a*b).im ∈ rootI N) : a ∈ alphaBox P N := by
  have hxy : num a * num b ≤ 2*N^2 := by
    rw [← num_mul, num_eq, two_mul]
    exact add_le_add (Nat.pow_le_pow_left (mem_root_iff.mp hx) _) (Nat.pow_le_pow_left (mem_root_iff.mp hy) _)
  have hcoord (t : ℤ) (ht : t.natAbs^2 ≤ num a) : |(t:ℝ)| ≤ 2*N/P := by
    have H : (t.natAbs*P)^2 ≤ (2*N)^2 := calc
      _ = t.natAbs^2 * P^2 := mul_pow ..
      _ ≤ num a * num b := Nat.mul_le_mul ht hsize
      _ ≤ 2*N^2 := hxy
      _ ≤ (2*N)^2 := by nlinarith
    have H' := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp H
    apply (le_div_iff₀ (by exact_mod_cast hP : (0:ℝ)<P)).mpr
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; exact_mod_cast H'
  apply P773PivotGrid.mem_box.mpr
  rw [num_eq] at hcoord
  exact ⟨hcoord a.re (Nat.le_add_right ..), hcoord a.im (Nat.le_add_left ..)⟩

/- ## The eight fixed signed permutations -/

/-- Coordinate permutation and the signs of the raw label's real and imaginary parts. -/
structure Branch where
  swapAxes : Bool
  negRe : Bool
  negIm : Bool
  deriving DecidableEq, Fintype

theorem card_branch : Fintype.card Branch = 8 := by decide

def branch (b : G) : Branch :=
  ⟨decide (b.re.natAbs < b.im.natAbs), decide (b.re < 0), decide (b.im < 0)⟩

/-- Only a coordinate reflection, not complex conjugation of the test value. -/
def arg (neg : Bool) (x : ℤ) : ℤ := if neg then -x else x

def signed (neg : Bool) (f : SFn) : SFn := fun x => f (arg neg x)

/-- A tuple of tests in the literal order of `P773Native.chart`. -/
structure Tests where
  first : SFn
  second : SFn
  third : SFn
  fourth : SFn

abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ)

def Tests.term (F : Tests) (p : Quad) : ℂ :=
  F.first p.1.1 * F.second p.1.2 * conj (F.third p.2.1 * F.fourth p.2.2)

def Tests.eval (F : Tests) (N : ℕ) (c : Dirs) : ℂ :=
  chart N c F.first F.second F.third F.fourth

/-- Tests on the normalized chart. In a swapped branch conjugating the Gaussian
label negates the swapping unit, hence the two *opposite* signs on the output. -/
def Branch.tests (d : Branch) (F : Tests) : Tests :=
  if d.swapAxes then
    ⟨signed d.negIm F.second, signed d.negRe F.first,
     signed (!d.negIm) F.fourth, signed (!d.negRe) F.third⟩
  else
    ⟨signed d.negRe F.first, signed d.negIm F.second,
     signed d.negRe F.third, signed d.negIm F.fourth⟩

def base (m n : ℕ) : G := ⟨m,n⟩

def Branch.input (d : Branch) (z : G) : G :=
  if d.swapAxes then ⟨arg d.negRe z.im, arg d.negIm z.re⟩
  else ⟨arg d.negRe z.re, arg d.negIm z.im⟩

def Branch.output (d : Branch) (z : G) : G :=
  if d.swapAxes then ⟨arg (!d.negRe) z.im, arg (!d.negIm) z.re⟩
  else ⟨arg d.negRe z.re, arg d.negIm z.im⟩

/-- The change of Gaussian parameter is just identity or conjugation. -/
def Branch.param (d : Branch) (a : G) : G :=
  ⟨a.re, arg ((d.swapAxes.xor d.negRe).xor d.negIm) a.im⟩

private theorem arg_abs (x : ℤ) : arg (decide (x<0)) |x| = x := by
  by_cases h : x<0
  · simp [arg, h, abs_of_neg h]
  · simp [arg, h, abs_of_nonneg (le_of_not_gt h)]

theorem input_base (b : G) : (branch b).input (base (major b) (minor b)) = b := by
  by_cases h : b.re.natAbs < b.im.natAbs
  · apply Zsqrtd.ext <;> simp [branch, Branch.input, base, major, minor, h, h.le, arg_abs]
  · have h' := le_of_not_gt h
    apply Zsqrtd.ext <;> simp [branch, Branch.input, base, major, minor, h, h', arg_abs]

@[simp] theorem arg_natAbs (e : Bool) (x : ℤ) : (arg e x).natAbs = x.natAbs := by
  cases e <;> simp [arg]

@[simp] theorem arg_arg (e : Bool) (x : ℤ) : arg e (arg e x) = x := by cases e <;> simp [arg]

@[simp] theorem Branch.num_input (d : Branch) (b : G) : num (d.input b) = num b := by
  rcases d with ⟨s,r,i⟩; cases s <;> simp [Branch.input, num_eq, add_comm]

@[simp] theorem Branch.param_param (d : Branch) (a : G) : d.param (d.param a) = a := by
  simp [Branch.param]

private theorem mem_alpha_iff {a : G} {P N : ℕ} : a ∈ alphaBox P N ↔
    (a.re.natAbs:ℝ) ≤ 2*N/P ∧ (a.im.natAbs:ℝ) ≤ 2*N/P := by
  rw [alphaBox, P773PivotGrid.mem_box]; simp only [Nat.cast_natAbs, Int.cast_abs]

@[simp] theorem Branch.param_mem (d : Branch) {a : G} {P N : ℕ} : d.param a ∈ alphaBox P N ↔ a ∈ alphaBox P N := by
  simp only [mem_alpha_iff, Branch.param, arg_natAbs]

/-- Simultaneous action on input and output; both identities use the same parameter. -/
theorem Branch.param_mul_input (d : Branch) (a b : G) : d.param a * d.input b = d.input (a*b) := by
  rcases d with ⟨s,r,i⟩; cases s <;> cases r <;> cases i <;>
    apply Zsqrtd.ext <;> simp [Branch.param, Branch.input, arg] <;> ring

theorem Branch.param_mul_star_input (d : Branch) (a b : G) :
    d.param a * star (d.input b) = d.output (a*star b) := by
  rcases d with ⟨s,r,i⟩; cases s <;> cases r <;> cases i <;>
    apply Zsqrtd.ext <;> simp [Branch.param, Branch.input, Branch.output, arg] <;> ring

@[simp] theorem arg_mem (e : Bool) {N : ℕ} {x : ℤ} : arg e x ∈ rootI N ↔ x ∈ rootI N := by
  rw [mem_root_iff, mem_root_iff, arg_natAbs]

theorem crop_signed (N : ℕ) (e : Bool) (f : SFn) (x : ℤ) :
    crop N (signed e f) x = crop N f (arg e x) := by simp only [crop, signed, arg_mem]

private theorem tensor_actions (N : ℕ) (d : Branch) (F : Tests) (z t : G) :
    tensor N F.first F.second (d.input z) * conj (tensor N F.third F.fourth (d.output t)) =
    tensor N (d.tests F).first (d.tests F).second z * conj (tensor N (d.tests F).third (d.tests F).fourth t) := by
  rcases d with ⟨s,r,i⟩; cases s <;> simp [Branch.input, Branch.output, Branch.tests, tensor, crop_signed, mul_comm]

/-- Transport all summands, with crops and with complex conjugation on the output.
This identity is independent of coprimality, size or squarefreeness. -/
theorem raw_input (P N : ℕ) (d : Branch) (b : G) (F : Tests) :
    raw P N false (d.input b) (tensor N F.first F.second) (tensor N F.third F.fourth) =
    raw P N false b (tensor N (d.tests F).first (d.tests F).second)
      (tensor N (d.tests F).third (d.tests F).fourth) := by
  classical
  simp only [raw, Bool.false_eq_true, false_and, if_false, Branch.num_input]
  congr 1; symm
  apply sum_nbij' d.param d.param
  · exact fun _ ha => d.param_mem.mpr ha
  · exact fun _ ha => d.param_mem.mpr ha
  · exact fun a _ => d.param_param a
  · exact fun a _ => d.param_param a
  · intro a _; rw [d.param_mul_input, d.param_mul_star_input]; exact (tensor_actions ..).symm

/- ## Exact finite reindexing on the positive representative -/

/-- Literal four endpoints of the two Gaussian products. -/
def endpoints (a b : G) : Quad := (((a*b).re,(a*b).im),((a*star b).re,(a*star b).im))

def InBox (N : ℕ) (p : Quad) : Prop :=
  (p.1.1 ∈ rootI N ∧ p.1.2 ∈ rootI N) ∧ (p.2.1 ∈ rootI N ∧ p.2.2 ∈ rootI N)

def Equations (c : Dirs) (p : Quad) : Prop :=
  (c.q:ℤ)*p.2.1 = c.u*p.1.1+c.v*p.1.2 ∧ (c.q:ℤ)*p.2.2 = -(c.v:ℤ)*p.1.1+c.u*p.1.2

theorem mem_solutions {N : ℕ} {c : Dirs} {p : Quad} :
    p ∈ solutions N c ↔ InBox N p ∧ Equations c p := by
  simp only [solutions, mem_filter, mem_product, box_eq_rootI, InBox, Equations]

def goodAlpha (P N : ℕ) (b : G) : Finset G := by
  classical exact (alphaBox P N).filter fun a => InBox N (endpoints a b)

theorem mem_goodAlpha {P N : ℕ} {a b : G} : a ∈ goodAlpha P N b ↔
    a ∈ alphaBox P N ∧ InBox N (endpoints a b) := by classical exact mem_filter

theorem endpoints_injective {b : G} (hb : b ≠ 0) : Function.Injective (fun a => endpoints a b) := by
  intro a a' he
  apply mul_right_cancel₀ hb
  exact Zsqrtd.ext (congrArg (fun p : Quad => p.1.1) he) (congrArg (fun p : Quad => p.1.2) he)

theorem endpoints_base (a : G) (m n : ℕ) : endpoints a (base m n) =
    (((m:ℤ)*a.re-n*a.im, n*a.re+m*a.im), (m*a.re+n*a.im, m*a.im-n*a.re)) := by
  unfold endpoints base
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Prod.mk.injEq]
  constructor <;> constructor <;> ring

theorem num_base (m n : ℕ) : num (base m n) = m^2+n^2 := by simp [num_eq, base]

/-- The integral graph in f84 has exactly the primitive Gaussian parametrization. -/
theorem equations_iff_endpoints {m n : ℕ} (hle : n ≤ m) (hc : m.Coprime n) (ho : Odd (m^2+n^2)) (p : Quad) :
    Equations (dirsMN m n) p ↔ ∃ a : G, endpoints a (base m n) = p := by
  obtain ⟨⟨x,y⟩,z,s⟩ := p
  have ho' : Odd ((m:ℤ)^2+n^2) := by exact_mod_cast ho.natCast (R := ℤ)
  have hh := (primitive_chart (m:ℤ) n x y z s hc.isCoprime ho').symm
  have hcast : n^2 ≤ m^2 := Nat.pow_le_pow_left hle _
  simp only [Equations, dirsMN, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hcast, Nat.cast_mul, Nat.cast_ofNat]
  rw [hh]
  constructor
  · rintro ⟨k,l,rfl,rfl,rfl,rfl⟩; exact ⟨⟨k,l⟩, endpoints_base ..⟩
  · rintro ⟨a,ha⟩
    rw [endpoints_base] at ha
    obtain ⟨⟨hx,hy⟩,hz,hs⟩ := Prod.mk.inj ha |>.imp Prod.mk.inj Prod.mk.inj
    exact ⟨a.re, a.im, hx.symm, hy.symm, hz.symm, hs.symm⟩

/-- Equality of finite supports, not only inclusion or an unrestricted lattice identity. -/
theorem positive_image {P N m n : ℕ} (hP : 0 < P) (hsize : P^2 ≤ m^2+n^2) (hle : n ≤ m)
    (hc : m.Coprime n) (ho : Odd (m^2+n^2)) :
    (goodAlpha P N (base m n)).image (fun a => endpoints a (base m n)) = solutions N (dirsMN m n) := by
  classical
  ext p
  rw [mem_image, mem_solutions, equations_iff_endpoints hle hc ho]
  constructor
  · rintro ⟨a,ha,rfl⟩; exact ⟨(mem_goodAlpha.mp ha).2,a,rfl⟩
  · rintro ⟨hbox,a,rfl⟩
    refine ⟨a, mem_goodAlpha.mpr ⟨?_, hbox⟩, rfl⟩
    apply mem_alphaBox_of_mul hP (by simpa only [num_base] using hsize) hbox.1.1 hbox.1.2

private theorem tensor_eq_if (N : ℕ) (F : Tests) (a b : G) :
    tensor N F.first F.second (a*b) * conj (tensor N F.third F.fourth (a*star b)) =
    (by classical exact if InBox N (endpoints a b) then F.term (endpoints a b) else 0) := by
  classical
  by_cases h₁ : (a*b).re ∈ rootI N <;> by_cases h₂ : (a*b).im ∈ rootI N <;>
    by_cases h₃ : (a*star b).re ∈ rootI N <;> by_cases h₄ : (a*star b).im ∈ rootI N <;>
    simp only [tensor, crop, Tests.term, InBox, endpoints, h₁,h₂,h₃,h₄] <;> simp

theorem raw_eq_goodAlpha (P N : ℕ) (b : G) (F : Tests) :
    raw P N false b (tensor N F.first F.second) (tensor N F.third F.fourth) =
    (num b:ℂ)/N^2 * ∑ a ∈ goodAlpha P N b, F.term (endpoints a b) := by
  classical
  simp only [raw, Bool.false_eq_true, false_and, if_false, goodAlpha, sum_filter]
  congr 1; apply sum_congr rfl; exact fun a _ => tensor_eq_if N F a b

/-- With a positive representative the equality holds for arbitrary complex tests,
not only bounded or already-supported ones. In particular no multiplicity factor occurs. -/
theorem raw_base_eq_chart {P N m n : ℕ} (hP : 0 < P) (hsize : P^2 ≤ m^2+n^2) (hle : n ≤ m)
    (hc : m.Coprime n) (ho : Odd (m^2+n^2)) (F : Tests) :
    raw P N false (base m n) (tensor N F.first F.second) (tensor N F.third F.fourth) =
    F.eval N (dirsMN m n) := by
  classical
  have hb : base m n ≠ 0 := by
    intro h
    have h0 := num_base m n
    rw [h] at h0
    have : m^2+n^2=0 := by simpa [num_eq] using h0.symm
    simp [this] at ho
  rw [raw_eq_goodAlpha, num_base, Tests.eval, chart, ← positive_image hP hsize hle hc ho,
    sum_image (fun _ _ _ _ he => endpoints_injective hb he)]
  rfl

/-- Main bridge, requiring just primitive coordinates and odd norm. -/
theorem raw_eq_chart_of_coprime {P N : ℕ} {b : G} (hP : 0 < P) (hsize : P^2 ≤ num b)
    (hc : (major b).Coprime (minor b)) (ho : Odd (num b)) (F : Tests) :
    raw P N false b (tensor N F.first F.second) (tensor N F.third F.fourth) =
      ((branch b).tests F).eval N (dirs b) := by
  calc
    _ = raw P N false ((branch b).input (base (major b) (minor b)))
          (tensor N F.first F.second) (tensor N F.third F.fourth) := by rw [input_base]
    _ = _ := (raw_input P N _ _ F).trans
      (raw_base_eq_chart hP (by rwa [major_sq_add_minor_sq]) (minor_le_major b) hc
        (by rwa [major_sq_add_minor_sq]) _)

/-- Exact equality, with the normalization `num b/N² = q/N²` intact on every branch. -/
theorem raw_eq_chart {P N : ℕ} {b : G} (hP : 0 < P) (hsize : P^2 ≤ num b)
    (hsq : Squarefree (num b)) (ho : Odd (num b)) (F : Tests) :
    raw P N false b (tensor N F.first F.second) (tensor N F.third F.fourth) =
      ((branch b).tests F).eval N (dirs b) :=
  raw_eq_chart_of_coprime hP hsize (major_minor_coprime hsq) ho F

/-- On an octant selected in advance, even the tests on the right do not mention `b`. -/
theorem raw_eq_chart_on {P N : ℕ} {b : G} (d : Branch) (hd : branch b = d) (hP : 0 < P)
    (hsize : P^2 ≤ num b) (hsq : Squarefree (num b)) (ho : Odd (num b)) (F : Tests) :
    raw P N false b (tensor N F.first F.second) (tensor N F.third F.fourth) =
      (d.tests F).eval N (dirs b) := hd ▸ raw_eq_chart hP hsize hsq ho F

/- ## Placing any chosen test first without changing the direction -/

/-- A simultaneous quarter-turn: both endpoints are multiplied by `i`. -/
def turnP : Quad ≃ Quad where
  toFun p := ((-p.1.2,p.1.1),(-p.2.2,p.2.1))
  invFun p := ((p.1.2,-p.1.1),(p.2.2,-p.2.1))
  left_inv := by rintro ⟨⟨x,y⟩,z,s⟩; simp
  right_inv := by rintro ⟨⟨x,y⟩,z,s⟩; simp

/-- Exchange endpoints AND conjugate their coordinates, preserving the *same* chart. -/
def exchangeP : Quad ≃ Quad where
  toFun p := ((p.2.1,-p.2.2),(p.1.1,-p.1.2))
  invFun p := ((p.2.1,-p.2.2),(p.1.1,-p.1.2))
  left_inv := by rintro ⟨⟨x,y⟩,z,s⟩; simp
  right_inv := by rintro ⟨⟨x,y⟩,z,s⟩; simp

private lemma neg_mem_root {N : ℕ} {x : ℤ} : -x ∈ rootI N ↔ x ∈ rootI N := by
  rw [mem_root_iff, mem_root_iff, Int.natAbs_neg]

theorem turnP_mem {N : ℕ} {c : Dirs} {p : Quad} : turnP p ∈ solutions N c ↔ p ∈ solutions N c := by
  rw [mem_solutions, mem_solutions]
  have hb : InBox N (turnP p) ↔ InBox N p := by
    simp only [InBox, turnP, Equiv.coe_fn_mk, neg_mem_root]; tauto
  rw [hb]
  apply and_congr_right; intro _
  dsimp [Equations, turnP]; constructor
  · rintro ⟨h₁,h₂⟩; exact ⟨by linear_combination h₂, by linear_combination -h₁⟩
  · rintro ⟨h₁,h₂⟩; exact ⟨by linear_combination -h₂, by linear_combination h₁⟩

theorem exchangeP_mem {N : ℕ} {c : Dirs} (hc : c.Proper) {p : Quad} :
    exchangeP p ∈ solutions N c ↔ p ∈ solutions N c := by
  have hq : (c.q:ℤ) ≠ 0 := by exact_mod_cast hc.1.ne'
  have hpy : (c.u:ℤ)^2+c.v^2=c.q^2 := by exact_mod_cast hc.2.2.2.2.2.2
  have fwd : ∀ t ∈ solutions N c, exchangeP t ∈ solutions N c := by
    rintro ⟨⟨x,y⟩,z,s⟩ ht
    obtain ⟨hbox,h₁,h₂⟩ := mem_solutions.mp ht
    apply mem_solutions.mpr
    constructor
    · rcases hbox with ⟨⟨hx,hy⟩,hz,hs⟩
      exact ⟨⟨hz,neg_mem_root.mpr hs⟩,hx,neg_mem_root.mpr hy⟩
    · dsimp [Equations, exchangeP] at h₁ h₂ ⊢; constructor <;> apply mul_left_cancel₀ hq
      · linear_combination -(c.u:ℤ)*h₁ + (c.v:ℤ)*h₂ - x*hpy
      · linear_combination (c.v:ℤ)*h₁ + (c.u:ℤ)*h₂ + y*hpy
  refine ⟨fun hp => ?_, fwd p⟩
  have h := fwd _ hp
  have inv : exchangeP (exchangeP p) = p := exchangeP.left_inv p
  rwa [inv] at h

private theorem sum_perm (S : Finset Quad) (e : Quad ≃ Quad) (he : ∀ p, e p ∈ S ↔ p ∈ S) (v : Quad → ℂ) :
    ∑ p ∈ S, v p = ∑ p ∈ S, v (e p) := by
  symm
  apply sum_nbij' e e.symm
  · exact fun p hp => (he p).mpr hp
  · intro p hp; apply (he _).mp; simpa only [Equiv.apply_symm_apply] using hp
  · exact fun p _ => e.left_inv p
  · exact fun p _ => e.right_inv p
  · exact fun _ _ => rfl

def Tests.turn (F : Tests) : Tests := ⟨F.second, signed true F.first, F.fourth, signed true F.third⟩

def Tests.exchange (F : Tests) : Tests := ⟨F.third, signed true F.fourth, F.first, signed true F.second⟩

theorem Tests.eval_eq_sum (F : Tests) (N : ℕ) (c : Dirs) : F.eval N c =
    (c.q:ℂ)/N^2 * ∑ p ∈ solutions N c, F.term p := rfl

theorem Tests.eval_turn (F : Tests) (N : ℕ) (c : Dirs) : F.eval N c = F.turn.eval N c := by
  rw [Tests.eval_eq_sum, Tests.eval_eq_sum, sum_perm _ turnP (fun _ => turnP_mem) F.term]
  congr 1; apply sum_congr rfl
  intro p _; simp [Tests.term, Tests.turn, turnP, signed, arg, mul_comm]

theorem Tests.eval_exchange (F : Tests) (N : ℕ) {c : Dirs} (hc : c.Proper) :
    F.eval N c = conj (F.exchange.eval N c) := by
  simp only [Tests.eval_eq_sum, map_mul, map_div₀, map_pow, Complex.conj_natCast, map_sum]
  rw [sum_perm _ exchangeP (fun _ => exchangeP_mem hc) F.term]
  congr 1; apply sum_congr rfl
  intro p _; simp [Tests.term, Tests.exchange, exchangeP, signed, arg, mul_comm, mul_left_comm, mul_assoc]

/-- Simultaneous swapping of coordinates with the necessary argument signs. -/
theorem chart_turn (N : ℕ) (c : Dirs) (f a g w : SFn) :
    chart N c f a g w = chart N c a (fun x => f (-x)) w (fun x => g (-x)) :=
  Tests.eval_turn ⟨f,a,g,w⟩ N c

/-- Swapping copies introduces complex conjugation of the *whole* chart value. -/
theorem chart_exchange (N : ℕ) {c : Dirs} (hc : c.Proper) (f a g w : SFn) :
    chart N c f a g w = conj (chart N c g (fun x => w (-x)) f (fun x => a (-x))) :=
  Tests.eval_exchange ⟨f,a,g,w⟩ N hc

inductive Role where
  | first | second | third | fourth
  deriving DecidableEq

instance : Fintype Role := ⟨{.first,.second,.third,.fourth}, fun r => by cases r <;> decide⟩

theorem card_role : Fintype.card Role = 4 := by decide

def Role.get (r : Role) (F : Tests) : SFn := match r with
  | .first => F.first | .second => F.second | .third => F.third | .fourth => F.fourth

/-- Input roles keep the scalar; output roles conjugate it. No test is complex-conjugated. -/
def Role.wrap (r : Role) (z : ℂ) : ℂ := match r with
  | .first | .second => z | .third | .fourth => conj z

@[simp] theorem Role.norm_wrap (r : Role) (z : ℂ) : ‖r.wrap z‖ = ‖z‖ := by cases r <;> simp [Role.wrap]

def Role.front (r : Role) (F : Tests) : Tests := match r with
  | .first => F | .second => F.turn | .third => F.exchange | .fourth => F.turn.exchange

@[simp] theorem Role.front_first (r : Role) (F : Tests) : (r.front F).first = r.get F := by cases r <;> rfl

theorem Role.eval_front (r : Role) (F : Tests) (N : ℕ) {c : Dirs} (hc : c.Proper) :
    F.eval N c = r.wrap ((r.front F).eval N c) := by
  cases r
  · rfl
  · exact F.eval_turn N c
  · exact F.eval_exchange N hc
  · exact (F.eval_turn N c).trans (F.turn.eval_exchange N hc)

/-- Where the original role landed in the positive chart. -/
def Role.onChart (r : Role) (d : Branch) : Role :=
  if d.swapAxes then match r with
  | .first => .second | .second => .first | .third => .fourth | .fourth => .third
  else r

def Branch.roleSign (d : Branch) (r : Role) : Bool := match r with
  | .first => d.negRe | .second => d.negIm
  | .third => d.negRe.xor d.swapAxes | .fourth => d.negIm.xor d.swapAxes

private theorem get_onChart (d : Branch) (r : Role) (F : Tests) :
    (r.onChart d).get (d.tests F) = signed (d.roleSign r) (r.get F) := by
  rcases d with ⟨s,i,j⟩; cases s <;> cases r <;> simp [Role.onChart, Role.get, Branch.tests, Branch.roleSign]

private theorem wrap_onChart (r : Role) (d : Branch) : (r.onChart d).wrap = r.wrap := by
  rcases d with ⟨s,i,j⟩; cases s <;> cases r <;> rfl

/-- A simultaneous half-turn removes any reflection left on the chosen first coordinate. -/
def Tests.halfIf (F : Tests) (e : Bool) : Tests := if e then F.turn.turn else F

theorem Tests.eval_halfIf (F : Tests) (e : Bool) (N : ℕ) (c : Dirs) : F.eval N c = (F.halfIf e).eval N c := by
  cases e
  · rfl
  · exact (F.eval_turn N c).trans (F.turn.eval_turn N c)

/-- Tests for a selected ORIGINAL raw role. Depends on `b` only through the finite branch. -/
def Branch.forRole (d : Branch) (r : Role) (F : Tests) : Tests :=
  ((r.onChart d).front (d.tests F)).halfIf (d.roleSign r)

@[simp] theorem signed_signed (e : Bool) (f : SFn) : signed e (signed e f) = f := by
  funext x; simp [signed]

@[simp] theorem Branch.forRole_first (d : Branch) (r : Role) (F : Tests) : (d.forRole r F).first = r.get F := by
  have h (T : Tests) (e : Bool) : (T.halfIf e).first = signed e T.first := by cases e <;> rfl
  rw [Branch.forRole, h, Role.front_first, get_onChart, signed_signed]

theorem Branch.eval_forRole (d : Branch) (r : Role) (F : Tests) (N : ℕ) {c : Dirs} (hc : c.Proper) :
    (d.tests F).eval N c = r.wrap ((d.forRole r F).eval N c) := by
  rw [(r.onChart d).eval_front (d.tests F) N hc, wrap_onChart, Branch.forRole]
  exact congrArg r.wrap ((Role.front _ _).eval_halfIf _ N c)

/-- All roles, exact complex scalar, uniform for an entire fixed branch. -/
theorem raw_eq_forRole_on {P N : ℕ} {b : G} (d : Branch) (r : Role) (hd : branch b = d) (hP : 0 < P)
    (hsize : P^2 ≤ num b) (h1 : 1 < num b) (hsq : Squarefree (num b)) (ho : Odd (num b)) (F : Tests) :
    raw P N false b (tensor N F.first F.second) (tensor N F.third F.fourth) =
      r.wrap ((d.forRole r F).eval N (dirs b)) :=
  (raw_eq_chart_on d hd hP hsize hsq ho F).trans (d.eval_forRole r F N (dirs_proper h1 hsq ho))

/-- Norm form exposing the chosen original function literally, not up to reflection. -/
theorem norm_raw_forRole_on {P N : ℕ} {b : G} (d : Branch) (r : Role) (hd : branch b = d) (hP : 0 < P)
    (hsize : P^2 ≤ num b) (h1 : 1 < num b) (hsq : Squarefree (num b)) (ho : Odd (num b)) (F : Tests) :
    ‖raw P N false b (tensor N F.first F.second) (tensor N F.third F.fourth)‖ =
      ‖chart N (dirs b) (r.get F) (d.forRole r F).second (d.forRole r F).third (d.forRole r F).fourth‖ := by
  rw [raw_eq_forRole_on d r hd hP hsize h1 hsq ho, Role.norm_wrap, Tests.eval, Branch.forRole_first]

/- ## Cropping and the four hypotheses of the mixed chart bound -/

def Tests.cropped (F : Tests) (N : ℕ) : Tests :=
  ⟨crop N F.first, crop N F.second, crop N F.third, crop N F.fourth⟩

/-- No assumptions on the test values outside the interval. -/
def Tests.BoundedOn (F : Tests) (N : ℕ) : Prop := ∀ r : Role, ∀ x ∈ rootI N, ‖r.get F x‖ ≤ 1

def Tests.Slots (F : Tests) (N : ℕ) : Prop :=
  slot N F.first ∧ slot N F.second ∧ slot N F.third ∧ slot N F.fourth

@[simp] theorem Role.get_cropped (r : Role) (F : Tests) (N : ℕ) : r.get (F.cropped N) = crop N (r.get F) := by
  cases r <;> rfl

theorem slot_signed {N : ℕ} (e : Bool) {f : SFn} (hf : slot N f) : slot N (signed e f) := by
  refine ⟨fun x => hf.1 (arg e x), fun x hx => hf.2 _ ?_⟩
  rw [box_eq_rootI] at hx ⊢
  exact mt (arg_mem e).mp hx

theorem slot_crop_of_bound {N : ℕ} {f : SFn} (hf : ∀ x ∈ rootI N, ‖f x‖ ≤ 1) : slot N (crop N f) := by
  constructor
  · intro x; by_cases hx : x ∈ rootI N
    · simpa only [crop, if_pos hx] using hf x hx
    · simp [crop, hx]
  · intro x hx; rw [box_eq_rootI] at hx; simp [crop, hx]

theorem Tests.cropped_slots {F : Tests} {N : ℕ} (hF : F.BoundedOn N) : (F.cropped N).Slots N :=
  ⟨slot_crop_of_bound (hF .first), slot_crop_of_bound (hF .second),
   slot_crop_of_bound (hF .third), slot_crop_of_bound (hF .fourth)⟩

theorem Branch.tests_slots (d : Branch) {N : ℕ} {F : Tests} (hF : F.Slots N) : (d.tests F).Slots N := by
  obtain ⟨hf,ha,hg,hw⟩ := hF
  rcases d with ⟨s,i,j⟩; cases s
  · exact ⟨slot_signed _ hf,slot_signed _ ha,slot_signed _ hg,slot_signed _ hw⟩
  · exact ⟨slot_signed _ ha,slot_signed _ hf,slot_signed _ hw,slot_signed _ hg⟩

theorem Tests.turn_slots {N : ℕ} {F : Tests} (hF : F.Slots N) : F.turn.Slots N :=
  ⟨hF.2.1, slot_signed _ hF.1, hF.2.2.2, slot_signed _ hF.2.2.1⟩

theorem Tests.exchange_slots {N : ℕ} {F : Tests} (hF : F.Slots N) : F.exchange.Slots N :=
  ⟨hF.2.2.1, slot_signed _ hF.2.2.2, hF.1, slot_signed _ hF.2.1⟩

theorem Branch.forRole_slots (d : Branch) (r : Role) {N : ℕ} {F : Tests} (hF : F.Slots N) :
    (d.forRole r F).Slots N := by
  have hb := d.tests_slots hF
  have H (s : Role) : (s.front (d.tests F)).Slots N := by
    cases s
    · exact hb
    · exact Tests.turn_slots hb
    · exact Tests.exchange_slots hb
    · exact Tests.exchange_slots (Tests.turn_slots hb)
  unfold Branch.forRole Tests.halfIf
  split
  · exact Tests.turn_slots (Tests.turn_slots (H _))
  · exact H _

@[simp] theorem crop_crop (N : ℕ) (f : SFn) : crop N (crop N f) = crop N f := by
  funext x; by_cases h : x ∈ rootI N <;> simp [crop,h]

@[simp] theorem tensor_crops (N : ℕ) (f g : SFn) : tensor N (crop N f) (crop N g) = tensor N f g := by
  funext z; simp only [tensor, crop_crop]

/-- Give the chart its required supported functions without changing the original raw form. -/
theorem raw_eq_forRole_cropped_on {P N : ℕ} {b : G} (d : Branch) (r : Role) (hd : branch b = d) (hP : 0 < P)
    (hsize : P^2 ≤ num b) (h1 : 1 < num b) (hsq : Squarefree (num b)) (ho : Odd (num b)) (F : Tests) :
    raw P N false b (tensor N F.first F.second) (tensor N F.third F.fourth) =
      r.wrap ((d.forRole r (F.cropped N)).eval N (dirs b)) := by
  simpa only [Tests.cropped,tensor_crops] using raw_eq_forRole_on (N := N) d r hd hP hsize h1 hsq ho (F.cropped N)

/-- Package the actual fixed tests for a mixed inverse. Only their *values on the interval*
need be 1-bounded. No ℓ¹ mass, separation, label count, or inverse theorem is assumed. -/
theorem mixed_ready_on {P N : ℕ} {b : G} (d : Branch) (r : Role) (hd : branch b = d) (hP : 0 < P)
    (hsize : P^2 ≤ num b) (h1 : 1 < num b) (hsq : Squarefree (num b)) (ho : Odd (num b))
    (F : Tests) (hF : F.BoundedOn N) :
    let T := d.forRole r (F.cropped N)
    (dirs b).Proper ∧ T.Slots N ∧ T.first = crop N (r.get F) ∧
    ‖raw P N false b (tensor N F.first F.second) (tensor N F.third F.fourth)‖ = ‖T.eval N (dirs b)‖ := by
  refine ⟨dirs_proper h1 hsq ho, d.forRole_slots r (Tests.cropped_slots hF), ?_, ?_⟩
  · rw [Branch.forRole_first, Role.get_cropped]
  · rw [raw_eq_forRole_cropped_on d r hd hP hsize h1 hsq ho, Role.norm_wrap]

/- ## Specialization to two split-prime norms; no multiplicity estimates -/

theorem num_beta (π τ : G) : num (beta π τ) = num π * num τ := by
  rw [beta, num_mul]; simp [num_eq]

theorem beta_size {π τ : G} {P : ℕ} (hp : P ≤ num π) (ht : P ≤ num τ) : P^2 ≤ num (beta π τ) := by
  rw [num_beta, sq]; exact Nat.mul_le_mul hp ht

/-- The three arithmetic hypotheses needed by `mixed_ready_on` for the pivot kernel.
Use `beta_size` for its remaining `P²`-bound. -/
theorem beta_prime_data {π τ : G} (hp : (num π).Prime) (ht : (num τ).Prime)
    (hne : num π ≠ num τ) (hπ : num π % 4 = 1) (hτ : num τ % 4 = 1) :
    1 < num (beta π τ) ∧ Squarefree (num (beta π τ)) ∧ Odd (num (beta π τ)) := by
  rw [num_beta]
  exact ⟨Nat.one_lt_mul_iff.mpr ⟨hp.pos,ht.pos,Or.inl hp.one_lt⟩,
    (Nat.squarefree_mul ((Nat.coprime_primes hp ht).mpr hne)).mpr ⟨hp.squarefree,ht.squarefree⟩,
    (Nat.odd_iff.mpr (by omega : num π % 2 = 1)).mul (Nat.odd_iff.mpr (by omega))⟩

end
end ChartBridge773
