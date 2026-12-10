import Submission.P773Kernel
import Submission.P773Osc1D
import Submission.P773PolarOsc

/-!
# Native significant-quartet inverse for the cropped Gaussian kernel

`inner` is the unweighted α-sum in `P773Kernel.raw P N false b`; see
`raw_eq_inner` and `raw_threshold_iff` for the exact normalization.

* `native_quartet_inverse`: distinct β in the box of radius `K*P`, with
  `#B ≥ P²/K` and `‖inner‖ ≥ (N/P)²/K` on `B`. For `N=P^32`, `K≥2`,
  `K^1000000≤P`, `Rigid (K^1000000) N t h` bounds the seven lifted frequencies.
* `native_quartet_fixed_radius`: the same for radius `C*P`, with an exponent
  depending only on `C`. `native_quartet_inverse_of_box` gives it explicitly.
* `native_raw_quartet_inverse`: the actual weighted `raw ... false` threshold
  `1/K` in a radius-four box (no nonzero-β or prime-label assumption).

The proof order is `mask_interval → alpha_line → local_inverse`, then
`beta_line → freeze_along → directional_quad → primary_common`, followed by
`mix_lift → clean_slope → directional_lin`. The varying α-line origin is kept
in the slope until its lifted quadratic contribution is bounded and subtracted.
-/

/-! Elementary bookkeeping for lifted (not circle-valued) coefficients. -/
namespace P773NativeRigidity
open P773Osc1D
noncomputable section

/-- `x` has a positive denominator at most `B`, with residual at most `w`
*after* multiplication by that denominator. -/
def Lift (B w x : ℝ) : Prop := ∃ d : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ B ∧ ZNear (d*x) w

lemma near_mono {x u v : ℝ} (hh : ZNear x u) (hu : u ≤ v) : ZNear x v := by
  obtain ⟨m,hm⟩ := hh; exact ⟨m,hm.trans hu⟩

lemma near_add {x y u v : ℝ} (hx : ZNear x u) (hy : ZNear y v) : ZNear (x+y) (u+v) := by
  obtain ⟨m,hm⟩ := hx; obtain ⟨n,hn⟩ := hy
  refine ⟨m+n,?_⟩; rw [Int.cast_add,show x+y-((m:ℝ)+n) = (x-m)+(y-n) by ring]
  exact (abs_add_le _ _).trans (add_le_add hm hn)

lemma near_neg {x w : ℝ} (hx : ZNear x w) : ZNear (-x) w := by
  obtain ⟨m,hm⟩ := hx; exact ⟨-m,by rw [Int.cast_neg, show -x - -(m:ℝ) = -(x-m) by ring, abs_neg]; exact hm⟩

lemma near_int {x w : ℝ} (i : ℤ) (hx : ZNear x w) : ZNear ((i:ℝ)*x) (|(i:ℝ)| * w) := by
  obtain ⟨m,hm⟩ := hx; refine ⟨i*m,?_⟩
  rw [Int.cast_mul,← mul_sub,abs_mul]; gcongr

lemma near_natmul {x w : ℝ} {i : ℤ} (hi : 0 ≤ i) (hx : ZNear x w) : ZNear ((i:ℝ)*x) (i*w) := by
  simpa only [abs_of_nonneg (show (0:ℝ) ≤ i by exact_mod_cast hi)] using near_int i hx

lemma Lift.mono {A B u v x : ℝ} (h : Lift A u x) (hA : A ≤ B) (hu : u ≤ v) : Lift B v x := by
  obtain ⟨d,hd,hd',hh⟩ := h; exact ⟨d,hd,hd'.trans hA,near_mono hh hu⟩

lemma Lift.unscale {A u x : ℝ} {i : ℤ} (hi : 1 ≤ i) (h : Lift A u (i*x)) : Lift ((i:ℝ)*A) u x := by
  obtain ⟨d,hd,hd',hh⟩ := h
  refine ⟨i*d,one_le_mul_of_one_le_of_one_le hi hd,?_,?_⟩
  · rw [Int.cast_mul]; exact mul_le_mul_of_nonneg_left hd' (by exact_mod_cast (show 0 ≤ i by omega))
  · simpa only [Int.cast_mul,mul_left_comm,mul_assoc] using hh

lemma Lift.add {A u x y : ℝ} (hu : 0 ≤ u) (hx : Lift A u x) (hy : Lift A u y) :
    Lift (A*A) (2*A*u) (x+y) := by
  obtain ⟨d,hd,hd',hh⟩ := hx; obtain ⟨f,hf,hf',hh'⟩ := hy
  have hd0 : (0:ℝ) ≤ d := by exact_mod_cast (show 0 ≤ d by omega)
  have hf0 : (0:ℝ) ≤ f := by exact_mod_cast (show 0 ≤ f by omega)
  have hA := hd0.trans hd'
  refine ⟨d*f,one_le_mul_of_one_le_of_one_le hd hf,by rw [Int.cast_mul]; gcongr,?_⟩
  have h := near_add (near_natmul (by omega : 0 ≤ f) hh) (near_natmul (by omega : 0 ≤ d) hh')
  rw [Int.cast_mul,show (d:ℝ)*f*(x+y) = f*(d*x)+d*(f*y) by ring]
  exact near_mono h (by linarith [mul_le_mul_of_nonneg_right hd' hu,mul_le_mul_of_nonneg_right hf' hu])

lemma Lift.neg {A u x : ℝ} (hx : Lift A u x) : Lift A u (-x) := by
  obtain ⟨d,hd,hd',h⟩ := hx; exact ⟨d,hd,hd',by simpa using near_neg h⟩

lemma pow_mono {K : ℝ} (hK : 2 ≤ K) {i j : ℕ} (hij : i ≤ j) : K^i ≤ K^j := pow_le_pow_right₀ (by linarith) hij
lemma cost_two {K : ℝ} (hK : 2 ≤ K) (i j : ℕ) : (2:ℝ)^i * K^j ≤ K^(i+j) := by
  rw [pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hK i) (by positivity)

/-- Clear three denominators. The residual is multiplied by only the two
*other* denominators. -/
lemma common_three {A w x y z : ℝ} (hw : 0 ≤ w) (hx : Lift A w x) (hy : Lift A w y) (hz : Lift A w z) :
    ∃ D : ℤ, 1 ≤ D ∧ (D:ℝ) ≤ A^3 ∧ ZNear (D*x) (A^2*w) ∧ ZNear (D*y) (A^2*w) ∧ ZNear (D*z) (A^2*w) := by
  obtain ⟨a,ha,ha',hx⟩ := hx; obtain ⟨b,hb,hb',hy⟩ := hy; obtain ⟨c,hc,hc',hz⟩ := hz
  have hA : 0 ≤ A := (show (0:ℝ) ≤ a by exact_mod_cast (show 0 ≤ a by omega)).trans ha'
  have go {m n k : ℤ} {s : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hm' : (m:ℝ) ≤ A) (hn' : (n:ℝ) ≤ A)
      (hh : ZNear (k*s) w) : ZNear ((m:ℝ)*n*k*s) (A^2*w) := by
    have hm0 : 0 ≤ m := by omega
    have hn0 : 0 ≤ n := by omega
    have h := near_natmul (mul_nonneg hm0 hn0) hh
    rw [Int.cast_mul,← mul_assoc] at h
    exact near_mono h (by rw [sq]; gcongr)
  refine ⟨a*b*c,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc,?_,?_,?_,?_⟩
  · push_cast; rw [pow_succ,sq]; gcongr
  · simpa only [Int.cast_mul,mul_assoc,mul_left_comm,mul_comm] using go hb hc hb' hc' hx
  · simpa only [Int.cast_mul,mul_assoc,mul_left_comm,mul_comm] using go ha hc ha' hc' hy
  · simpa only [Int.cast_mul,mul_assoc,mul_left_comm,mul_comm] using go ha hb ha' hb' hz

end
end P773NativeRigidity

/-! Unimodular slices of the actual cropped Gaussian-integer quartet. -/
namespace P773NativeRigidity
open Finset P773Kernel P773Osc1D
open scoped ComplexConjugate
noncomputable section

structure Coeff where
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ

inductive Slot | s₁ | s₂ | s₃ | s₄
open Slot

def root (a b : G) : Slot → ℤ
  | s₁ => (a*b).re
  | s₂ => (a*b).im
  | s₃ => (a*star b).re
  | s₄ => (a*star b).im

def bil (t : Coeff) (u v : Slot → ℤ) : ℝ :=
  t.c₁*u s₁*v s₁ + t.c₂*u s₂*v s₂ - t.c₃*u s₃*v s₃ - t.c₄*u s₄*v s₄

def quad (t : Coeff) (a b : G) := bil t (root a b) (root a b)

def lin (h : Coeff) (a b : G) : ℝ :=
  h.c₁*root a b s₁ + h.c₂*root a b s₂ - h.c₃*root a b s₃ - h.c₄*root a b s₄

def arm (a v : G) (x : ℤ) : G := ⟨a.re+v.re*x, a.im+v.im*x⟩

lemma root_left (a v b : G) (x : ℤ) (i : Slot) :
    root (arm a v x) b i = root a b i + root v b i * x := by
  cases i <;> simp [root,arm,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

lemma root_right (a b v : G) (x : ℤ) (i : Slot) :
    root a (arm b v x) i = root a b i + root a v i * x := by
  cases i <;> simp [root,arm,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

/-- The coefficient contributed to the line slope by the quadratic phase. -/
def mix (t : Coeff) (a v b : G) := 2 * bil t (root a b) (root v b)

lemma phase_on_arm (t h : Coeff) (a v b : G) (x : ℤ) :
    quad t (arm a v x) b + lin h (arm a v x) b =
      (quad t v b * x^2 + (mix t a v b + lin h v b) * x) + (quad t a b + lin h a b) := by
  simp only [quad,lin,mix,bil,root_left,Int.cast_add,Int.cast_mul]; ring

lemma quad_on_right (t : Coeff) (a b v : G) (x : ℤ) :
    quad t a (arm b v x) = quad t a v * x^2 + (2*bil t (root a b) (root a v))*x + quad t a b := by
  simp only [quad,bil,root_right,Int.cast_add,Int.cast_mul]; ring

lemma lin_on_right (h : Coeff) (a b v : G) (x : ℤ) :
    lin h a (arm b v x) = lin h a v * x + lin h a b := by
  simp only [lin,root_right,Int.cast_add,Int.cast_mul]; ring

/-- Unweighted inner sum of `raw ... false`, before its `num b / N²` factor. -/
def inner (P N : ℕ) (b : G) (t h : Coeff) : ℂ :=
  ∑ a ∈ alphaBox P N, tensor N (chirp t.c₁ h.c₁) (chirp t.c₂ h.c₂) (a*b) *
    conj (tensor N (chirp t.c₃ h.c₃) (chirp t.c₄ h.c₄) (a*star b))

lemma raw_eq_inner (P N : ℕ) (b : G) (t h : Coeff) :
    raw P N false b (tensor N (chirp t.c₁ h.c₁) (chirp t.c₂ h.c₂))
      (tensor N (chirp t.c₃ h.c₃) (chirp t.c₄ h.c₄)) = (num b : ℂ)/N^2 * inner P N b t h := by
  simp [raw, inner]

def mask (P N : ℕ) (b : G) : Finset G := by
  classical exact (alphaBox P N).filter fun a => ∀ i, root a b i ∈ rootI N

lemma mem_mask {P N : ℕ} {a b : G} : a ∈ mask P N b ↔ a ∈ alphaBox P N ∧ ∀ i, root a b i ∈ rootI N := by
  classical exact mem_filter

lemma mem_rootI {x : ℤ} {N : ℕ} : x ∈ rootI N ↔ |(x:ℝ)| ≤ N := by
  rw [rootI,mem_Icc,abs_le]; norm_cast

lemma inner_eq_mask (P N : ℕ) (b : G) (t h : Coeff) :
    inner P N b t h = ∑ a ∈ mask P N b, e (quad t a b + lin h a b) := by
  classical
  rw [mask,sum_filter]
  apply sum_congr rfl; intro a _
  by_cases hs : ∀ i, root a b i ∈ rootI N
  · rw [if_pos hs]
    have h₁ : (a*b).re ∈ rootI N := hs s₁
    have h₂ : (a*b).im ∈ rootI N := hs s₂
    have h₃ : (a*star b).re ∈ rootI N := hs s₃
    have h₄ : (a*star b).im ∈ rootI N := hs s₄
    simp only [tensor,crop,chirp,if_pos h₁,if_pos h₂,if_pos h₃,if_pos h₄,
      conj_e,← e_add]
    congr 1; dsimp [quad,bil,lin,root]; ring
  · rw [if_neg hs]; push Not at hs
    obtain ⟨i,hi⟩ := hs
    cases i <;> simp_all [root,tensor,crop]

/-- Horizontal, vertical, and the two primitive diagonal charts. -/
inductive Dir | H | V | U | D
namespace Dir

def step : Dir → G | H => ⟨1,0⟩ | V => ⟨0,1⟩ | U => ⟨1,1⟩ | D => ⟨1,-1⟩
def base (d : Dir) (j : ℤ) : G := match d with | V => ⟨j,0⟩ | _ => ⟨0,j⟩
def line (d : Dir) (j x : ℤ) := arm (d.base j) d.step x
def along (d : Dir) (a : G) := match d with | V => a.im | _ => a.re
def transv (d : Dir) (a : G) := match d with | H => a.im | V => a.re | U => a.im-a.re | D => a.im+a.re

@[simp] lemma along_line (d : Dir) (j x : ℤ) : d.along (d.line j x) = x := by
  cases d <;> simp [line,arm,base,step,along]
@[simp] lemma transv_line (d : Dir) (j x : ℤ) : d.transv (d.line j x) = j := by
  cases d <;> simp [line,arm,base,step,transv]
@[simp] lemma line_coords (d : Dir) (a : G) : d.line (d.transv a) (d.along a) = a := by
  cases a; cases d <;> simp [line,arm,base,step,transv,along]

lemma along_bound (d : Dir) {a : G} {R : ℝ} (ha : a ∈ P773PivotGrid.box R) : |(d.along a:ℝ)| ≤ R := by
  obtain ⟨hr,hi⟩ := P773PivotGrid.mem_box.mp ha
  cases d <;> first | exact hr | exact hi
lemma transv_bound (d : Dir) {a : G} {R : ℝ} (ha : a ∈ P773PivotGrid.box R) : |(d.transv a:ℝ)| ≤ 2*R := by
  obtain ⟨hr,hi⟩ := P773PivotGrid.mem_box.mp ha
  have hR := (abs_nonneg _).trans hr
  cases d <;> simp only [transv,Int.cast_add,Int.cast_sub] <;> linarith [abs_sub (a.im:ℝ) a.re,abs_add_le (a.im:ℝ) a.re]

lemma step_mem (d : Dir) : d.step ∈ P773PivotGrid.box 1 := by
  cases d <;> norm_num [P773PivotGrid.mem_box,step]
lemma base_mem (d : Dir) (j : ℤ) : d.base j ∈ P773PivotGrid.box |(j:ℝ)| := by
  cases d <;> simp [P773PivotGrid.mem_box,base]
end Dir

def axis (R : ℝ) := Icc (-⌊R⌋) ⌊R⌋
lemma mem_axis {x : ℤ} {R : ℝ} : x ∈ axis R ↔ |(x:ℝ)| ≤ R := by
  rw [axis,mem_Icc,abs_le,neg_le,Int.le_floor,Int.le_floor, Int.cast_neg,neg_le]
lemma axis_card {R : ℝ} (hR : 0 ≤ R) : ((axis R).card:ℝ) ≤ 2*R+1 := by
  have hf := Int.floor_nonneg.mpr hR
  have he : ((axis R).card:ℝ) = (⌊R⌋:ℝ)+1-(-(⌊R⌋:ℝ)) := by
    exact_mod_cast Int.card_Icc_of_le (-⌊R⌋) ⌊R⌋ (by omega)
  linarith [Int.floor_le R]

def fiber (S : Finset G) (R : ℝ) (d : Dir) (j : ℤ) := (axis R).filter fun x => d.line j x ∈ S

lemma sum_slices {M : Type*} [AddCommMonoid M] {S : Finset G} {R : ℝ}
    (hs : S ⊆ P773PivotGrid.box R) (d : Dir) (f : G → M) :
    ∑ a ∈ S, f a = ∑ j ∈ axis (2*R), ∑ x ∈ fiber S R d j, f (d.line j x) := by
  rw [sum_sigma']
  apply sum_nbij' (fun a => (⟨d.transv a, d.along a⟩ : Σ _ : ℤ, ℤ)) (fun p => d.line p.1 p.2)
  · intro a ha; exact mem_sigma.mpr ⟨mem_axis.mpr (d.transv_bound (hs ha)),
      mem_filter.mpr ⟨mem_axis.mpr (d.along_bound (hs ha)),by simpa using ha⟩⟩
  · intro p hp; exact (mem_filter.mp (mem_sigma.mp hp).2).2
  · intro a _; simp
  · rintro ⟨j,x⟩ _; simp
  · intro a _; simp

private lemma affine_between {l u x : ℤ} {a v R : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h₁ : |a+v*l| ≤ R) (h₂ : |a+v*u| ≤ R) : |a+v*x| ≤ R := by
  have hl' : (l:ℝ) ≤ x := by exact_mod_cast hl
  have hu' : (x:ℝ) ≤ u := by exact_mod_cast hu
  rw [abs_le] at *
  rcases le_total 0 v with hv | hv
  · constructor <;> linarith [mul_le_mul_of_nonneg_left hl' hv,mul_le_mul_of_nonneg_left hu' hv]
  · constructor <;> linarith [mul_le_mul_of_nonpos_left hl' hv,mul_le_mul_of_nonpos_left hu' hv]

/-- All six box strips (two on α, four on the endpoints) cut out a single
integer interval on each line. Empty slices are represented by `[1,0]`. -/
lemma mask_interval (P N : ℕ) (b : G) (d : Dir) (j : ℤ) :
    ∃ l u, fiber (mask P N b) (2*(N:ℝ)/P) d j = Icc l u := by
  let R := 2*(N:ℝ)/P
  let F := fiber (mask P N b) R d j
  change ∃ l u, F = Icc l u
  by_cases hn : F.Nonempty
  · let l := F.min' hn
    let u := F.max' hn
    have hl := F.min'_mem hn
    have hu := F.max'_mem hn
    refine ⟨l,u,ext fun x => ⟨fun h => mem_Icc.mpr ⟨F.min'_le _ h,F.le_max' _ h⟩,?_⟩⟩
    intro hx
    obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
    obtain ⟨hal,hml⟩ := mem_filter.mp hl
    obtain ⟨hau,hmu⟩ := mem_filter.mp hu
    obtain ⟨hbl,hrl⟩ := mem_mask.mp hml
    obtain ⟨hbu,hru⟩ := mem_mask.mp hmu
    obtain ⟨h₁,h₂⟩ := P773PivotGrid.mem_box.mp hbl
    obtain ⟨h₃,h₄⟩ := P773PivotGrid.mem_box.mp hbu
    apply mem_filter.mpr; constructor
    · exact mem_Icc.mpr ⟨(mem_Icc.mp hal).1.trans hx₁,hx₂.trans (mem_Icc.mp hau).2⟩
    apply mem_mask.mpr; constructor
    · apply P773PivotGrid.mem_box.mpr
      simp only [Dir.line,arm,Int.cast_add,Int.cast_mul] at h₁ h₂ h₃ h₄ ⊢
      exact ⟨affine_between hx₁ hx₂ h₁ h₃,affine_between hx₁ hx₂ h₂ h₄⟩
    · intro i
      have h₅ := mem_rootI.mp (hrl i); have h₆ := mem_rootI.mp (hru i)
      apply mem_rootI.mpr
      simp only [Dir.line,root_left,Int.cast_add,Int.cast_mul] at h₅ h₆ ⊢
      exact affine_between hx₁ hx₂ h₅ h₆
  · exact ⟨1,0,by simpa using not_nonempty_iff_eq_empty.mp hn⟩

/-- Exact large line through the cropped α-domain. Its origin may vary with β. -/
theorem alpha_line {P N : ℕ} {b : G} {t h : Coeff} {X K : ℝ} (d : Dir)
    (hXP : (N:ℝ)/P = X) (hX : 1 ≤ X) (hK : 0 < K)
    (hs : X^2/K ≤ ‖inner P N b t h‖) :
    ∃ j : ℤ, |(j:ℝ)| ≤ 4*X ∧ ∃ l u : ℤ, (∀ x ∈ Icc l u, |(x:ℝ)| ≤ 2*X) ∧
      2*X/(32*K) ≤ ‖∑ x ∈ Icc l u, e (quad t d.step b * x^2 +
        (mix t (d.base j) d.step b + lin h d.step b)*x)‖ := by
  classical
  have hR : 2*(N:ℝ)/P = 2*X := by rw [mul_div_assoc,hXP]
  have hsub : mask P N b ⊆ P773PivotGrid.box (2*X) := by
    intro a ha; rw [← hR]; exact (mem_mask.mp ha).1
  let f (a : G) := e (quad t a b + lin h a b)
  let S (j : ℤ) := ∑ x ∈ fiber (mask P N b) (2*X) d j, f (d.line j x)
  have hsum : inner P N b t h = ∑ j ∈ axis (2*(2*X)), S j :=
    (inner_eq_mask ..).trans (sum_slices hsub d f)
  have hn : (axis (2*(2*X))).Nonempty := ⟨0,mem_axis.mpr (by simp; linarith)⟩
  have hc : ((axis (2*(2*X))).card:ℝ) ≤ 16*X := (axis_card (by linarith)).trans (by linarith)
  have hm : ∑ _j ∈ axis (2*(2*X)), 2*X/(32*K) ≤ ∑ j ∈ axis (2*(2*X)), ‖S j‖ := calc
    _ = ((axis (2*(2*X))).card:ℝ) * (2*X/(32*K)) := by simp
    _ ≤ (16*X)*(2*X/(32*K)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = X^2/K := by ring
    _ ≤ _ := (hs.trans_eq (congrArg _ hsum)).trans (norm_sum_le _ _)
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le hn hm
  obtain ⟨l,u,he⟩ := mask_interval P N b d j
  rw [hR] at he
  refine ⟨j,(mem_axis.mp hj).trans_eq (by ring),l,u,?_,?_⟩
  · intro x hx; rw [← he] at hx; exact mem_axis.mp (mem_filter.mp hx).1
  · dsimp only [S,f,Dir.line] at hj'
    simp_rw [he,phase_on_arm,e_add _ (quad t (d.base j) b + lin h (d.base j) b)] at hj'
    rwa [← sum_mul,norm_mul,norm_e,mul_one] at hj'

/-- One β-line, with genuinely distinct ordinates in the original set. -/
theorem beta_line {P K : ℝ} (hP : 1 ≤ P) (hK : 2 ≤ K) {B : Finset G}
    (hb : B ⊆ P773PivotGrid.box (K*P)) (hc : P^2/K ≤ B.card) (d : Dir) :
    ∃ j : ℤ, ∃ A : Finset ℤ, (K*P)/K^6 ≤ A.card ∧
      ∀ y ∈ A, |(y:ℝ)| ≤ K*P ∧ d.line j y ∈ B := by
  let R := K*P
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith) hP
  have hK0 : 0 < K := by linarith
  let J := axis (2*R)
  have hn : J.Nonempty := ⟨0,mem_axis.mpr (by simp; linarith)⟩
  have hJ : (J.card:ℝ) ≤ 5*R := (axis_card (by linarith)).trans (by linarith)
  have h5 : 5 ≤ K^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 3; norm_num at h; linarith
  have hc' : ∑ _j ∈ J, R/K^6 ≤ ∑ j ∈ J, ((fiber B R d j).card:ℝ) := calc
    _ = (J.card:ℝ)*(R/K^6) := by simp
    _ ≤ (5*R)*(R/K^6) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ ≤ (K^3*R)*(R/K^6) := by gcongr
    _ = P^2/K := by dsimp only [R]; field_simp
    _ ≤ (B.card:ℝ) := hc
    _ = _ := by simpa [J,R] using sum_slices hb d (fun _ => (1:ℝ))
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le hn hc'
  exact ⟨j,_,hj,fun y hy => ⟨mem_axis.mp (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩⟩

end
end P773NativeRigidity

/-! The two propagation scales: large α-lines, then dense β-ordinates. -/
namespace P773NativeRigidity
open Finset P773Kernel P773Osc1D
noncomputable section

/-- The geometric proof works throughout this range, in particular at `N=P^32`. -/
structure Scales (P N : ℕ) (K X : ℝ) : Prop where
  two : 2 ≤ K
  large : K^1000000 ≤ P
  ratio : (N:ℝ)/P = X
  long : (P:ℝ)^4 ≤ X

/-- No multiplicities, no prime structure, and no shared α-line origin. -/
structure Significant (P N : ℕ) (K X : ℝ) (B : Finset G) (t h : Coeff) : Prop where
  boxed : B ⊆ P773PivotGrid.box (K*P)
  card : (P:ℝ)^2/K ≤ B.card
  hit : ∀ b ∈ B, X^2/K ≤ ‖inner P N b t h‖

namespace Scales
variable {P N : ℕ} {K X : ℝ} (S : Scales P N K X)
include S

lemma powP {e : ℕ} (he : e ≤ 1000000) : K^e ≤ P := (pow_mono S.two he).trans S.large
lemma KP : K ≤ P := by simpa only [pow_one] using S.powP (by decide : 1 ≤ 1000000)
lemma twoP : 2 ≤ (P:ℝ) := S.two.trans S.KP
lemma posK : 0 < K := by linarith [S.two]
lemma posP : (0:ℝ) < P := by linarith [S.twoP]
lemma oneX : 1 ≤ X := (one_le_pow₀ (show 1 ≤ (P:ℝ) by linarith [S.twoP])).trans S.long
lemma posX : 0 < X := by linarith [S.oneX]
lemma product : X*P = N := (div_eq_iff S.posP.ne').mp S.ratio |>.symm
lemma posN : (0:ℝ) < N := by rw [← S.product]; exact mul_pos S.posX S.posP
lemma pR : (P:ℝ) ≤ K*P := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [S.two])
lemma Rp : K*(P:ℝ) ≤ (P:ℝ)^2 := by rw [sq]; gcongr; exact S.KP
lemma big_two {e : ℕ} (he : 1 ≤ e) : 2 ≤ K^e := S.two.trans (by simpa only [pow_one] using pow_mono S.two he)
lemma room {e : ℕ} (he : 3+e ≤ 1000000) : 8*K^e ≤ K*P :=
  (show 8*K^e ≤ K^(3+e) by have h := cost_two S.two 3 e; norm_num at h; exact h).trans ((S.powP he).trans S.pR)

lemma quad_window : 128*K^400*(K*P)^2*(K^300/X^2) < 1 := by
  have ha : 128*K^400 ≤ (P:ℝ) :=
    (by have h := cost_two S.two 7 400; norm_num at h; exact h : 128*K^400 ≤ K^(7+400)).trans (S.powP (by decide))
  have hu := S.powP (by decide : 300 ≤ 1000000)
  have hk := S.posK; have hx := S.posX
  rw [← mul_div_assoc, div_lt_one (by positivity)]
  calc
    _ ≤ (P:ℝ)*((P:ℝ)^2)^2*P := by gcongr; exact S.Rp
    _ = (P:ℝ)^6 := by ring
    _ < (P:ℝ)^8 := pow_lt_pow_right₀ (by linarith [S.twoP]) (by decide)
    _ = ((P:ℝ)^4)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) S.long 2

lemma lin_window : 6*(K*P)*(K^40000/X) < 1 := by
  have hk := S.posK
  have ha : 6*K^40000 ≤ (P:ℝ) := calc
    _ ≤ 8*K^40000 := by gcongr; norm_num
    _ ≤ K^(3+40000) := by have h := cost_two S.two 3 40000; norm_num at h; exact h
    _ ≤ P := S.powP (by decide)
  rw [← mul_div_assoc, div_lt_one S.posX]
  calc
    _ = (6*K^40000)*(K*P) := by ring
    _ ≤ (P:ℝ)*(P:ℝ)^2 := by gcongr; exact S.Rp
    _ = (P:ℝ)^3 := by ring
    _ < (P:ℝ)^4 := pow_lt_pow_right₀ (by linarith [S.twoP]) (by decide)
    _ ≤ _ := S.long
end Scales

/-- Application of the simultaneous 1D inverse on an actual α-interval. -/
theorem local_inverse {P N : ℕ} {K X : ℝ} {t h : Coeff} {b : G}
    (S : Scales P N K X) (d : Dir) (hb : X^2/K ≤ ‖inner P N b t h‖) :
    ∃ j q : ℤ, |(j:ℝ)| ≤ 4*X ∧ 1 ≤ q ∧ (q:ℝ) ≤ K^300 ∧
      ZNear (q * quad t d.step b) (K^300/X^2) ∧
      ZNear (q * (mix t (d.base j) d.step b + lin h d.step b)) (K^300/X) := by
  obtain ⟨j,hj,l,u,hI,hs⟩ := alpha_line d S.ratio S.oneX S.posK hb
  have hk := S.posK; have hx := S.posX
  obtain ⟨q,hq,hq',ht,hh⟩ := quadratic_linear_inverse (by linarith [S.two] : 2 ≤ 32*K)
    (by positivity : 0 < 2*X) hI hs
  have h32 : 32*K ≤ K^6 := by have h := cost_two S.two 5 1; norm_num at h; exact h
  have hcost {i : ℕ} (hi : 6*i ≤ 300) : (32*K)^i ≤ K^300 := calc
    _ ≤ (K^6)^i := pow_le_pow_left₀ (by positivity) h32 i
    _ = K^(6*i) := (pow_mul ..).symm
    _ ≤ _ := pow_mono S.two hi
  refine ⟨j,q,hj,hq,hq'.trans (hcost (by decide)),near_mono ht ?_,near_mono hh ?_⟩
  · exact div_le_div₀ (by positivity) (hcost (by decide)) (by positivity) (by nlinarith [sq_nonneg X])
  · exact div_le_div₀ (by positivity) (hcost (by decide)) hx (by linarith)

/-- β-fiber extraction followed by denominator freezing, for either degree. -/
lemma freeze_along {P N : ℕ} {K X w : ℝ} {B : Finset G} {t h : Coeff} {e j : ℕ}
    (S : Scales P N K X) (H : Significant P N K X B t h) (bdir : Dir) (F : G → ℝ)
    (hej : 6+e ≤ j) (hh : ∀ b ∈ B, Lift (K^e) w (F b)) :
    ∃ z q : ℤ, 1 ≤ q ∧ (q:ℝ) ≤ K^j ∧ ∃ A : Finset ℤ, (K*P)/K^j ≤ A.card ∧
      (∀ y ∈ A, |(y:ℝ)| ≤ K*P) ∧ ∀ y ∈ A, ZNear (q * F (bdir.line z y)) w := by
  have hk := S.posK
  obtain ⟨z,A,hA,hy⟩ := beta_line (by linarith [S.twoP]) S.two H.boxed H.card bdir
  obtain ⟨q,hq,hq',T,hsub,hT,ht⟩ := P773PolarOsc.freeze_denominator
    (F := fun y => F (bdir.line z y)) (one_le_pow₀ (by linarith [S.two]) : 1 ≤ K^e) A
    (fun y hya => hh _ (hy y hya).2)
  refine ⟨z,q,hq,hq'.trans (pow_mono S.two (by omega)),T,?_,fun y hyt => (hy y (hsub hyt)).1,ht⟩
  calc
    _ ≤ (K*P)/K^(6+e) := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_mono S.two hej)
    _ = (K*P)/K^6/K^e := by rw [pow_add,div_div]
    _ ≤ (A.card:ℝ)/K^e := div_le_div_of_nonneg_right hA (by positivity)
    _ ≤ _ := hT

/-- Propagating the leading coefficient in any one of the native direction pairs. -/
theorem directional_quad {P N : ℕ} {K X : ℝ} {B : Finset G} {t h : Coeff}
    (S : Scales P N K X) (H : Significant P N K X B t h) (a b : Dir) :
    Lift (K^7900) (K^7900/(N:ℝ)^2) (quad t a.step b.step) := by
  have hk := S.posK; have hx := S.posX; have hp := S.posP
  obtain ⟨z,q,hq,hq',A,hA,hb,hh⟩ := freeze_along S H b (quad t a.step) (by decide : 6+300 ≤ 400) (by
    intro β hβ; obtain ⟨_,q,_,hq,hq',ht,_⟩ := local_inverse S a (H.hit β hβ); exact ⟨q,hq,hq',ht⟩)
  obtain ⟨D,hD,hD',ht⟩ := P773PolarOsc.quadratic_propagation_common (v := quad t a.step b.step)
    (s := 2*bil t (root a.step (b.base z)) (root a.step b.step)) (t := quad t a.step (b.base z))
    (S.big_two (by decide : 1 ≤ 400)) (S.room (by decide)) (by positivity : 0 ≤ K^300/X^2)
    S.quad_window hq hq' A hA hb (fun y hy => by simpa only [P773PolarOsc.ZNear,ZNear,Dir.line,quad_on_right] using hh y hy)
  refine ⟨D,hD,hD'.trans ?_, near_mono ht ?_⟩
  · rw [← pow_mul]; exact pow_mono S.two (by decide)
  calc
    _ ≤ (K^400)^19*(K^300/X^2)/(P:ℝ)^2 := div_le_div₀ (by positivity) le_rfl (by positivity)
      (pow_le_pow_left₀ hp.le S.pR 2)
    _ = K^7900/(N:ℝ)^2 := by rw [← S.product]; ring

/-- Affine counterpart. Here the intercept on the selected β-line is arbitrary. -/
theorem directional_lin {P N : ℕ} {K X : ℝ} {B : Finset G} {t h : Coeff}
    (S : Scales P N K X) (H : Significant P N K X B t h) (a b : Dir)
    (hh : ∀ β ∈ B, Lift (K^40000) (K^40000/X) (lin h a.step β)) :
    Lift (K^440000) (K^440000/N) (lin h a.step b.step) := by
  have hk := S.posK; have hx := S.posX; have hp := S.posP
  obtain ⟨z,q,hq,hq',A,hA,hb,hh⟩ := freeze_along S H b (lin h a.step) (by decide : 6+40000 ≤ 50000) hh
  obtain ⟨D,hD,hD',ht⟩ := P773PolarOsc.linear_propagation_common (l := lin h a.step b.step)
    (β := lin h a.step (b.base z)) (S.big_two (by decide : 1 ≤ 50000)) (S.room (by decide))
    (by positivity : 0 ≤ K^40000/X) S.lin_window hq hq' A hA hb
    (fun y hy => by simpa only [P773PolarOsc.ZNear,ZNear,Dir.line,lin_on_right] using hh y hy)
  refine ⟨D,hD,hD'.trans ?_,near_mono ht ?_⟩
  · rw [← pow_mul]; exact pow_mono S.two (by decide)
  calc
    _ ≤ (K^50000)^8*(K^40000/X)/P := div_le_div₀ (by positivity) le_rfl hp S.pR
    _ = K^440000/N := by rw [← S.product]; ring

end
end P773NativeRigidity

/-! Polarization and the subtraction of the lifted quadratic part on a line. -/
namespace P773NativeRigidity
open P773Kernel P773Osc1D Slot Dir
noncomputable section

lemma quad_HH (t : Coeff) : quad t H.step H.step = t.c₁-t.c₃ := by norm_num [quad,bil,root,Dir.step]
lemma quad_HV (t : Coeff) : quad t H.step V.step = t.c₂-t.c₄ := by norm_num [quad,bil,root,Dir.step]
lemma quad_UD (t : Coeff) : quad t U.step D.step = 4*(t.c₁-t.c₄) := by norm_num [quad,bil,root,Dir.step]; ring

lemma lin_HH (h : Coeff) : lin h H.step H.step = h.c₁-h.c₃ := by norm_num [lin,root,Dir.step]
lemma lin_HV (h : Coeff) : lin h H.step V.step = h.c₂+h.c₄ := by norm_num [lin,root,Dir.step]
lemma lin_VH (h : Coeff) : lin h V.step H.step = h.c₂-h.c₄ := by norm_num [lin,root,Dir.step]
lemma lin_VV (h : Coeff) : lin h V.step V.step = -h.c₁-h.c₃ := by norm_num [lin,root,Dir.step]

/-- Integer coefficient of `tᵢ` (before the sign) in the polarized slope. -/
def pol (a v b : G) (i : Slot) := 2*root a b i*root v b i

/-- Exact equality, not just equality modulo one. The common quadratic carrier
cancels by the equality of the squared norms at the two endpoints. -/
lemma mix_residual (t : Coeff) (a v b : G) : mix t a v b =
    (pol a v b s₃ : ℝ)*(t.c₁-t.c₃) + (pol a v b s₂ : ℝ)*(t.c₂-t.c₄) +
    ((pol a v b s₁-pol a v b s₃ : ℤ):ℝ)*(t.c₁-t.c₄) := by
  simp [pol,mix,bil,root,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring

lemma root_bound {a b : G} {Y R : ℝ} (ha : a ∈ P773PivotGrid.box Y) (hb : b ∈ P773PivotGrid.box R) (i : Slot) :
    |(root a b i:ℝ)| ≤ 2*Y*R := by
  obtain ⟨a₁,a₂⟩ := P773PivotGrid.mem_box.mp ha
  obtain ⟨b₁,b₂⟩ := P773PivotGrid.mem_box.mp hb
  have hY := (abs_nonneg _).trans a₁
  have mul {p q : ℝ} (hp : |p| ≤ Y) (hq : |q| ≤ R) : |p*q| ≤ Y*R := by
    rw [abs_mul]; gcongr
  have h₁ := mul a₁ b₁; have h₂ := mul a₂ b₂; have h₃ := mul a₁ b₂; have h₄ := mul a₂ b₁
  cases i <;> simp only [root,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,
    neg_mul,mul_neg,neg_neg,Int.cast_add,Int.cast_neg,Int.cast_mul,one_mul] <;>
    apply (abs_add_le _ _).trans
  all_goals try simp only [abs_neg]
  all_goals linarith only [h₁,h₂,h₃,h₄]

lemma pol_bound {a v b : G} {X R : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R)
    (ha : a ∈ P773PivotGrid.box (4*X)) (hv : v ∈ P773PivotGrid.box 1) (hb : b ∈ P773PivotGrid.box R) (i : Slot) :
    |(pol a v b i:ℝ)| ≤ 32*X*R^2 := by
  simp only [pol,Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2*(2*(4*X)*R)*(2*1*R) := by
      gcongr
      · exact root_bound ha hb i
      · exact root_bound hv hb i
    _ = _ := by ring

/-- Subtract the already lifted quadratic contribution. The new width is
proportional to `X R²` times the primary width, not to the length times the
entire quadratic polynomial. -/
lemma mix_lift {t : Coeff} {a v b : G} {X R w : ℝ} {D : ℤ}
    (hX : 0 ≤ X) (hR : 0 ≤ R) (hw : 0 ≤ w)
    (ha : a ∈ P773PivotGrid.box (4*X)) (hv : v ∈ P773PivotGrid.box 1) (hb : b ∈ P773PivotGrid.box R)
    (h₁ : ZNear (D*(t.c₁-t.c₃)) w) (h₂ : ZNear (D*(t.c₂-t.c₄)) w) (h₃ : ZNear (D*(t.c₁-t.c₄)) w) :
    ZNear (D*mix t a v b) (128*X*R^2*w) := by
  let f := pol a v b
  have hf (i : Slot) : |(f i:ℝ)| ≤ 32*X*R^2 := pol_bound hX hR ha hv hb i
  have hg : |((f s₁-f s₃:ℤ):ℝ)| ≤ 32*X*R^2+32*X*R^2 := by
    rw [Int.cast_sub]; exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))
  have hm := near_add (near_add (near_int (f s₃) h₁) (near_int (f s₂) h₂)) (near_int (f s₁-f s₃) h₃)
  have he : (D:ℝ)*mix t a v b = (f s₃:ℝ)*(D*(t.c₁-t.c₃)) + (f s₂:ℝ)*(D*(t.c₂-t.c₄)) +
      ((f s₁-f s₃:ℤ):ℝ)*(D*(t.c₁-t.c₄)) := by rw [mix_residual]; dsimp only [f]; ring
  rw [he]; apply near_mono hm
  linarith only [mul_le_mul_of_nonneg_right (hf s₃) hw,mul_le_mul_of_nonneg_right (hf s₂) hw,mul_le_mul_of_nonneg_right hg hw]

end
end P773NativeRigidity

/-!
# A native significant-quartet inverse

The frequencies refer to the four real coordinates of `a*b, a*star b`, with
conjugation on the second tensor. Only their common quadratic carrier escapes
the inverse theorem. `Lift A w x` means `∃ d : ℤ, 1 ≤ d ∧ d ≤ A ∧
∃ m : ℤ, |d*x - m| ≤ w`, so the error bound is on the multiplied frequency.
No arithmetic hypotheses on the distinct β labels are needed.
-/
namespace P773NativeRigidity
open Finset P773Kernel P773Osc1D
noncomputable section

/-- The three primary coefficients on their natural scale, before any use of
line-linear coefficients. -/
theorem quadratic_differences {P N : ℕ} {K X : ℝ} {B : Finset G} {t h : Coeff}
    (S : Scales P N K X) (H : Significant P N K X B t h) :
    Lift (K^10000) (K^10000/(N:ℝ)^2) (t.c₁-t.c₃) ∧
    Lift (K^10000) (K^10000/(N:ℝ)^2) (t.c₂-t.c₄) ∧
    Lift (K^10000) (K^10000/(N:ℝ)^2) (t.c₁-t.c₄) := by
  have h₁ := directional_quad S H .H .H; rw [quad_HH] at h₁
  have h₂ := directional_quad S H .H .V; rw [quad_HV] at h₂
  have h₃ := directional_quad S H .U .D; rw [quad_UD] at h₃
  have hh := Lift.unscale (x := t.c₁-t.c₄) (by decide : (1:ℤ) ≤ 4) (by simpa only [Int.cast_ofNat] using h₃)
  have he := pow_mono S.two (by decide : 7900 ≤ 10000)
  have hw := div_le_div_of_nonneg_right he (sq_nonneg (N:ℝ))
  refine ⟨h₁.mono he hw,h₂.mono he hw,hh.mono ?_ hw⟩
  have hc := cost_two S.two 2 7900
  norm_num at hc ⊢
  exact hc.trans (pow_mono S.two (by decide))

/-- Simultaneous primary lifts for removing the quadratic slope on *any*
α-line; the line origin need not be held fixed as β varies. -/
theorem primary_common {P N : ℕ} {K X : ℝ} {B : Finset G} {t h : Coeff}
    (S : Scales P N K X) (H : Significant P N K X B t h) :
    ∃ D : ℤ, 1 ≤ D ∧ (D:ℝ) ≤ K^30000 ∧
      ZNear (D*(t.c₁-t.c₃)) (K^30000/(N:ℝ)^2) ∧ ZNear (D*(t.c₂-t.c₄)) (K^30000/(N:ℝ)^2) ∧
      ZNear (D*(t.c₁-t.c₄)) (K^30000/(N:ℝ)^2) := by
  have hk := S.posK
  obtain ⟨h₁,h₂,h₃⟩ := quadratic_differences S H
  have hh := common_three (by positivity : 0 ≤ K^10000/(N:ℝ)^2) h₁ h₂ h₃
  rwa [show (K^10000)^3 = K^30000 by ring,
    show (K^10000)^2*(K^10000/(N:ℝ)^2) = K^30000/(N:ℝ)^2 by ring] at hh

/-- Clear the local denominator AND the primary denominator. The mixed term
then has width at most `128 K^30002 / X` before the local multiplier: its
integer coefficients are `O(X*(KP)^2)` and `X*P=N`. No partial summation. -/
theorem clean_slope {P N : ℕ} {K X : ℝ} {B : Finset G} {t h : Coeff}
    (S : Scales P N K X) (H : Significant P N K X B t h) (a : Dir) {b : G} (hb : b ∈ B) :
    Lift (K^40000) (K^40000/X) (lin h a.step b) := by
  obtain ⟨D,hD,hD',h₁,h₂,h₃⟩ := primary_common S H
  obtain ⟨j,q,hj,hq,hq',_,hh⟩ := local_inverse S a (H.hit b hb)
  have hk := S.posK; have hp := S.posP; have hx := S.posX
  have hbase : a.base j ∈ P773PivotGrid.box (4*X) := by
    obtain ⟨r,i⟩ := P773PivotGrid.mem_box.mp (a.base_mem j)
    exact P773PivotGrid.mem_box.mpr ⟨r.trans hj,i.trans hj⟩
  have hm := mix_lift (t := t) (D := D) (b := b) (a := a.base j) (v := a.step) hx.le
    (mul_nonneg hk.le hp.le) (div_nonneg (pow_nonneg hk.le 30000) (sq_nonneg (N:ℝ)))
    hbase a.step_mem (H.boxed hb) h₁ h₂ h₃
  rw [show 128*X*(K*P)^2*(K^30000/(N:ℝ)^2) = 128*K^30002/X by rw [← S.product]; field_simp] at hm
  have hf := near_add (near_natmul (by omega : 0 ≤ D) hh) (near_neg (near_natmul (by omega : 0 ≤ q) hm))
  refine ⟨D*q,one_le_mul_of_one_le_of_one_le hD hq,?_,?_⟩
  · rw [Int.cast_mul]; calc
      _ ≤ K^30000*K^300 := by gcongr
      _ = K^(30000+300) := (pow_add ..).symm
      _ ≤ _ := pow_mono S.two (by decide)
  · rw [Int.cast_mul,show (D:ℝ)*q*lin h a.step b = D*(q*(mix t (a.base j) a.step b+lin h a.step b))+
        -(q*(D*mix t (a.base j) a.step b)) by ring]
    apply near_mono hf
    have hc : 128*K^30302 ≤ K^30309 := by have hh := cost_two S.two 7 30302; norm_num at hh; exact hh
    have hc' : 2*K^30309 ≤ K^30310 := by simpa using cost_two S.two 1 30309
    calc
      _ ≤ K^30000*(K^300/X)+K^300*(128*K^30002/X) := by gcongr
      _ = (K^30300+128*K^30302)/X := by ring
      _ ≤ (2*K^30309)/X := by gcongr; linarith only [hc,pow_mono S.two (by decide : 30300 ≤ 30309)]
      _ ≤ K^40000/X := div_le_div_of_nonneg_right (hc'.trans (pow_mono S.two (by decide))) hx.le

/-- Propagate four axis-pair slopes and invert the two signed 2-by-2 systems. -/
theorem linear_coefficients {P N : ℕ} {K X : ℝ} {B : Finset G} {t h : Coeff}
    (S : Scales P N K X) (H : Significant P N K X B t h) :
    Lift (K^900000) (K^900000/N) h.c₁ ∧ Lift (K^900000) (K^900000/N) h.c₂ ∧
    Lift (K^900000) (K^900000/N) h.c₃ ∧ Lift (K^900000) (K^900000/N) h.c₄ := by
  have hk := S.posK
  have track (a b : Dir) := directional_lin S H a b (fun _ hb => clean_slope S H a hb)
  have h₁ := track .H .H; rw [lin_HH] at h₁
  have h₂ := track .H .V; rw [lin_HV] at h₂
  have h₃ := track .V .H; rw [lin_VH] at h₃
  have h₄ := track .V .V; rw [lin_VV] at h₄
  have combine {x y z : ℝ} (hh : Lift (K^440000) (K^440000/N) x) (hi : Lift (K^440000) (K^440000/N) y)
      (he : x+y = 2*z) : Lift (K^900000) (K^900000/N) z := by
    have ha := hh.add (by positivity) hi
    rw [he] at ha
    have hb := Lift.unscale (x := z) (by decide : (1:ℤ) ≤ 2) (by simpa only [Int.cast_ofNat] using ha)
    have hcost : 2*K^880000 ≤ K^900000 :=
      (by simpa using cost_two S.two 1 880000 : 2*K^880000 ≤ K^880001).trans (pow_mono S.two (by decide))
    apply hb.mono
    · change 2*(K^440000*K^440000) ≤ _
      rw [← pow_add]; exact hcost
    · rw [← mul_div_assoc,mul_assoc,← pow_add]
      exact div_le_div_of_nonneg_right hcost (Nat.cast_nonneg N)
  exact ⟨combine h₁ h₄.neg (by ring),combine h₂ h₃ (by ring),
    combine h₁.neg h₄.neg (by ring),combine h₂ h₃.neg (by ring)⟩

/-- The seven conclusions. Denominators may differ between coefficients. -/
structure Rigid (A N : ℝ) (t h : Coeff) : Prop where
  quad13 : Lift A (A/N^2) (t.c₁-t.c₃)
  quad24 : Lift A (A/N^2) (t.c₂-t.c₄)
  quad14 : Lift A (A/N^2) (t.c₁-t.c₄)
  lin1 : Lift A (A/N) h.c₁
  lin2 : Lift A (A/N) h.c₂
  lin3 : Lift A (A/N) h.c₃
  lin4 : Lift A (A/N) h.c₄

/-- General scale-range endpoint. -/
theorem native_quartet {P N : ℕ} {K X : ℝ} {B : Finset G} {t h : Coeff}
    (S : Scales P N K X) (H : Significant P N K X B t h) : Rigid (K^1000000) N t h := by
  obtain ⟨a,b,c⟩ := quadratic_differences S H
  obtain ⟨u,v,w,z⟩ := linear_coefficients S H
  have e₁ := pow_mono S.two (by decide : 10000 ≤ 1000000)
  have e₂ := pow_mono S.two (by decide : 900000 ≤ 1000000)
  have w₁ := div_le_div_of_nonneg_right e₁ (sq_nonneg (N:ℝ))
  have w₂ := div_le_div_of_nonneg_right e₂ (Nat.cast_nonneg (α := ℝ) N)
  exact ⟨a.mono e₁ w₁,b.mono e₁ w₁,c.mono e₁ w₁,u.mono e₂ w₂,v.mono e₂ w₂,w.mono e₂ w₂,z.mono e₂ w₂⟩

lemma scales_pow32 {P N : ℕ} {K : ℝ} (hK : 2 ≤ K) (hp : K^1000000 ≤ P) (hN : N = P^32) :
    Scales P N K ((N:ℝ)/P) := by
  have h₁ : K ≤ P := (by simpa only [pow_one] using pow_mono hK (by decide : 1 ≤ 1000000) : K ≤ K^1000000).trans hp
  have hP : 1 ≤ (P:ℝ) := by linarith
  have hP0 : (0:ℝ) < P := by linarith
  refine ⟨hK,hp,rfl,?_⟩
  rw [hN,Nat.cast_pow,show (P:ℝ)^32 = (P:ℝ)^31*P by ring,mul_div_cancel_right₀ _ hP0.ne']
  exact pow_le_pow_right₀ hP (by decide)

/-- Direct inner-sum endpoint at the native scale. A fixed constant in the
β box may always be absorbed in `K` (see `native_quartet_inverse_of_box`). -/
theorem native_quartet_inverse {P N : ℕ} {K : ℝ} (hK : 2 ≤ K) (hp : K^1000000 ≤ P) (hN : N = P^32)
    (t h : Coeff) (B : Finset G) (hb : B ⊆ P773PivotGrid.box (K*P)) (hc : (P:ℝ)^2/K ≤ B.card)
    (hs : ∀ b ∈ B, ((N:ℝ)/P)^2/K ≤ ‖inner P N b t h‖) : Rigid (K^1000000) N t h :=
  native_quartet (scales_pow32 hK hp hN) ⟨hb,hc,hs⟩

private lemma box_mono {r R : ℝ} (hr : r ≤ R) : P773PivotGrid.box r ⊆ P773PivotGrid.box R := by
  intro z hz; obtain ⟨a,b⟩ := P773PivotGrid.mem_box.mp hz; exact P773PivotGrid.mem_box.mpr ⟨a.trans hr,b.trans hr⟩

/-- Arbitrary fixed-radius version. For example take `C=4, c=2`. -/
theorem native_quartet_inverse_of_box {P N : ℕ} {K C : ℝ} (c : ℕ) (hc₁ : 1 ≤ c) (hC : C ≤ K^c)
    (hK : 2 ≤ K) (hp : K^(c*1000000) ≤ P) (hN : N = P^32) (t h : Coeff) (B : Finset G)
    (hb : B ⊆ P773PivotGrid.box (C*P)) (hc : (P:ℝ)^2/K ≤ B.card)
    (hs : ∀ b ∈ B, ((N:ℝ)/P)^2/K ≤ ‖inner P N b t h‖) : Rigid (K^(c*1000000)) N t h := by
  have hk := (show K ≤ K^c by simpa only [pow_one] using pow_mono hK hc₁)
  have hk0 : 0 < K := by linarith
  rw [pow_mul] at hp ⊢
  apply native_quartet_inverse (hK.trans hk) hp hN t h B (hb.trans (box_mono (by gcongr)))
  · exact (div_le_div_of_nonneg_left (sq_nonneg _) hk0 hk).trans hc
  · exact fun b hh => (div_le_div_of_nonneg_left (sq_nonneg _) hk0 hk).trans (hs b hh)

lemma norm_raw_eq (P N : ℕ) (b : G) (t h : Coeff) :
    ‖raw P N false b (tensor N (chirp t.c₁ h.c₁) (chirp t.c₂ h.c₂))
      (tensor N (chirp t.c₃ h.c₃) (chirp t.c₄ h.c₄))‖ = (num b:ℝ)/N^2 * ‖inner P N b t h‖ := by
  simp only [raw_eq_inner,norm_mul,norm_div,norm_pow,Complex.norm_natCast]

/-- Exact threshold conversion; the nonzero mass assumption is necessary when
canceling the mass on both sides. -/
lemma raw_threshold_iff {P N : ℕ} {b : G} (hN : 0 < N) (hb : 0 < num b) (t h : Coeff) (L : ℝ) :
    (num b:ℝ)/N^2 * L ≤ ‖raw P N false b (tensor N (chirp t.c₁ h.c₁) (chirp t.c₂ h.c₂))
        (tensor N (chirp t.c₃ h.c₃) (chirp t.c₄ h.c₄))‖ ↔ L ≤ ‖inner P N b t h‖ := by
  rw [norm_raw_eq]; exact mul_le_mul_iff_right₀ (by positivity)

lemma num_le_box {r : ℝ} {b : G} (hb : b ∈ P773PivotGrid.box r) : (num b:ℝ) ≤ 2*r^2 := by
  have hn : (num b:ℝ) = (b.re:ℝ)^2 + (b.im:ℝ)^2 := by
    rw [num,← Int.cast_natCast,Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _),Zsqrtd.norm_def]; push_cast; ring
  obtain ⟨h₁,h₂⟩ := P773PivotGrid.mem_box.mp hb
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2; have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃ h₄; linarith

/-- A large *weighted raw kernel* also yields the unweighted hypothesis. No
assumption about the prime labels or lower bound on `num b` is needed. -/
lemma inner_lower_of_raw {P N : ℕ} {K r : ℝ} {b : G} (hP : 0 < (P:ℝ)) (hN : 0 < (N:ℝ))
    (hr : 0 < r) (hb : b ∈ P773PivotGrid.box (r*P)) (t h : Coeff)
    (hs : 1/K ≤ ‖raw P N false b (tensor N (chirp t.c₁ h.c₁) (chirp t.c₂ h.c₂))
        (tensor N (chirp t.c₃ h.c₃) (chirp t.c₄ h.c₄))‖) :
    ((N:ℝ)/P)^2/(2*r^2*K) ≤ ‖inner P N b t h‖ := by
  rw [norm_raw_eq] at hs
  have hu := hs.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (num_le_box hb) (sq_nonneg (N:ℝ))) (norm_nonneg _))
  calc
    _ = (N^2/(2*(r*P)^2):ℝ) * (1/K) := by ring
    _ ≤ (N^2/(2*(r*P)^2):ℝ) * ((2*(r*P)^2/N^2)*‖inner P N b t h‖) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by field_simp

/-- Direct endpoint with `1/K ≤ ‖P773Kernel.raw ... false ...‖` on the given
finset. `c=2` works for a radius-four box for **all** `K≥2`. -/
theorem native_raw_inverse_of_box {P N : ℕ} {K C : ℝ} (c : ℕ) (hC : C ≤ K^c) (hK : 2 ≤ K)
    (hp : K^((2*c+2)*1000000) ≤ P) (hN : N = P^32) (t h : Coeff) (B : Finset G)
    (hb : B ⊆ P773PivotGrid.box (C*P)) (hc : (P:ℝ)^2/K ≤ B.card)
    (hs : ∀ b ∈ B, 1/K ≤ ‖raw P N false b
        (tensor N (chirp t.c₁ h.c₁) (chirp t.c₂ h.c₂))
        (tensor N (chirp t.c₃ h.c₃) (chirp t.c₄ h.c₄))‖) : Rigid (K^((2*c+2)*1000000)) N t h := by
  have hk0 : 0 < K := by linarith
  have hk : K ≤ K^(2*c+2) := by simpa only [pow_one] using pow_mono hK (by omega : 1 ≤ 2*c+2)
  have hc' : K^c ≤ K^(2*c+2) := pow_mono hK (by omega)
  have hr : B ⊆ P773PivotGrid.box (K^c*P) := hb.trans (box_mono (by gcongr))
  have hj : 2*(K^c)^2*K ≤ K^(2*c+2) := calc
    _ ≤ K*(K^c)^2*K := by gcongr
    _ = _ := by rw [pow_add,Nat.mul_comm 2 c,pow_mul]; ring
  rw [pow_mul] at hp ⊢
  have S := scales_pow32 (hK.trans hk) hp hN
  apply native_quartet S
  refine ⟨hr.trans (box_mono (by gcongr)), (div_le_div_of_nonneg_left (sq_nonneg _) hk0 hk).trans hc,?_⟩
  intro b hbb
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hj).trans
    (inner_lower_of_raw S.posP S.posN (by positivity) (hr hbb) t h (hs b hbb))

/-- If an ordinary rational-plus-small-error decomposition is preferred,
`Lift` gives it without increasing the width. -/
lemma Lift.rational {A w x : ℝ} (hh : Lift A w x) : ∃ d n : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ A ∧ |x-(n:ℝ)/d| ≤ w := by
  obtain ⟨d,hd,hd',n,hn⟩ := hh
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : 0 < (d:ℝ) := by linarith
  refine ⟨d,n,hd,hd',?_⟩
  rw [show x-(n:ℝ)/d = (d*x-n)/d by field_simp,abs_div,abs_of_pos h₀]
  exact (div_le_self (abs_nonneg _) h₁).trans hn

/-- For each fixed box constant there is one exponent uniform in all data,
including `K`. This formulation requires no relationship between `C` and `K`. -/
theorem native_quartet_fixed_radius (C : ℝ) : ∃ E : ℕ, 1 ≤ E ∧
    ∀ (P N : ℕ) (K : ℝ), 2 ≤ K → K^E ≤ P → N = P^32 →
      ∀ (t h : Coeff) (B : Finset G), B ⊆ P773PivotGrid.box (C*P) → (P:ℝ)^2/K ≤ B.card →
      (∀ b ∈ B, ((N:ℝ)/P)^2/K ≤ ‖inner P N b t h‖) → Rigid (K^E) N t h := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt C (by norm_num : 1 < (2:ℝ))
  refine ⟨(c+1)*1000000,by omega,?_⟩
  intro P N K hK hp hN t h B hb hcard hs
  have hC : C ≤ K^(c+1) := hc.le.trans ((pow_le_pow_left₀ (by norm_num) hK c).trans (pow_mono hK (by omega)))
  exact native_quartet_inverse_of_box (c+1) (by omega) hC hK hp hN t h B hb hcard hs

/-- Unbundled radius-four specialization at the exact `P773Kernel.raw` call. -/
theorem native_raw_quartet_inverse {P N : ℕ} {K : ℝ} (hK : 2 ≤ K) (hp : K^6000000 ≤ P) (hN : N = P^32)
    (t₁ t₂ t₃ t₄ h₁ h₂ h₃ h₄ : ℝ) (B : Finset G) (hb : B ⊆ P773PivotGrid.box (4*P))
    (hc : (P:ℝ)^2/K ≤ B.card) (hs : ∀ b ∈ B, 1/K ≤ ‖P773Kernel.raw P N false b
      (tensor N (chirp t₁ h₁) (chirp t₂ h₂)) (tensor N (chirp t₃ h₃) (chirp t₄ h₄))‖) :
    Rigid (K^6000000) N ⟨t₁,t₂,t₃,t₄⟩ ⟨h₁,h₂,h₃,h₄⟩ := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 2
  norm_num at he
  exact native_raw_inverse_of_box 2 he hK hp hN _ _ B hb hc hs

end
end P773NativeRigidity
