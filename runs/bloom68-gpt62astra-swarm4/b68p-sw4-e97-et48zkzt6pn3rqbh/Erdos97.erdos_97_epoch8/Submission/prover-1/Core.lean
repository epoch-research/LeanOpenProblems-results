import Mathlib

/-! Interfaces for the three-layer construction. -/

noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate

namespace E97

inductive Layer | a | b | c deriving DecidableEq

instance : Fintype Layer := ⟨{.a, .b, .c}, by intro l; cases l <;> simp⟩

def Layer.size : Layer → ℕ | .a => 7 | .b => 8 | .c => 8
def Layer.full : Layer → ℕ | .a => 3 | .b => 4 | .c => 3

/-- A combinatorial pattern of supports and full labels, with the other occupied
labels being half labels. -/
structure Pattern (ι σ : Type) [DecidableEq ι] where
  layer : σ → Layer
  U : σ → Finset ι
  F : σ → Finset ι
  subset : ∀ p, F p ⊆ U p
  sizeU : ∀ p, (U p).card = (layer p).size
  sizeF : ∀ p, (F p).card = (layer p).full
  skipLabel : σ → ι
  peers : ∀ p q, layer p = layer q → U p = U q → q ≠ p →
    skipLabel p ∉ F p ∧ skipLabel q ∉ F q ∧ skipLabel p ≠ skipLabel q ∧
      insert (skipLabel p) (F p) = insert (skipLabel q) (F q)
  successors : ∀ p, ∃ v : Fin 4 ↪ σ, ∀ t, ∃ i : ι, match layer p with
    | .a => layer (v t) = .b ∧ i ∉ U p ∧ U (v t) = insert i (U p) ∧ F (v t) = insert i (F p)
    | .b => layer (v t) = .c ∧ i ∈ F p ∧ U (v t) = U p ∧ F (v t) = (F p).erase i
    | .c => layer (v t) = .a ∧ i ∈ U p \ F p ∧ U (v t) = (U p).erase i ∧ F (v t) = F p

/-- Parameter along the common normal for the gain circles. -/
def beta (s : ℂ) : ℂ := 1 - s⁻¹
def kap (u s : ℂ) : ℝ := (u.re - ‖beta s‖⁻¹) / 2
def smallS : ℝ := 1/100

def normal (u w : ℂ) : ℝ := (conj u * w).re
def tangent (u w : ℂ) : ℝ := (conj u * w).im

def macroPt (g : ℂ) : Layer → ℂ | .a => g⁻¹ | .b => 1 | .c => (g⁻¹)^2

structure Params (ι : Type) where
  g : ℂ
  u : ℂ
  gnz : g ≠ 0
  gone : g ≠ 1
  hne : (g⁻¹)^2 ≠ 1
  unit : ‖u‖ = 1
  alignG : beta g = (‖beta g‖ : ℂ) * u
  alignH : beta ((g⁻¹)^2) = (‖beta ((g⁻¹)^2)‖ : ℂ) * u
  kGpos : 0 < kap u g
  kHpos : 0 < kap u ((g⁻¹)^2)
  x : ι → ℝ
  z : ι → ℝ
  xpos : ∀ i, 0 < x i
  zpos : ∀ i, 0 < z i
  energy : ∀ i, kap u g * (x i ^ 2 + (x i + z i)^2) + kap u ((g⁻¹)^2) * z i ^ 2 =
    kap u ((g⁻¹)^2) * smallS^2
  outer : ∀ l k : Layer, k ≠ l → normal u (macroPt g k / macroPt g l - 1) < 0

/-- The macrotriangle and its scalar estimates, before the label offsets are chosen. -/
structure Base (d : ℝ) where
  g : ℂ
  u : ℂ
  gnz : g ≠ 0
  gone : g ≠ 1
  hne : (g⁻¹)^2 ≠ 1
  unit : ‖u‖ = 1
  alignG : beta g = (‖beta g‖ : ℂ) * u
  alignH : beta ((g⁻¹)^2) = (‖beta ((g⁻¹)^2)‖ : ℂ) * u
  kGpos : 0 < kap u g
  kHpos : 1/4 ≤ kap u ((g⁻¹)^2)
  kGle : kap u g ≤ d
  kHle : kap u ((g⁻¹)^2) ≤ 1
  gap : 0 < u.re/2 - kap u ((g⁻¹)^2)
  cosine : 9/10 ≤ u.re
  outer : ∀ l k : Layer, k ≠ l → normal u (macroPt g k / macroPt g l - 1) < 0

structure Bounds {ι : Type} (P : Params ι) : Prop where
  sep : ∀ V W : Finset ι, V ≠ W → 1 ≤ |(∑ i ∈ V, P.x i) - ∑ i ∈ W, P.x i|
  zle : ∀ i, P.z i ≤ smallS
  zinj : Function.Injective P.z
  kx : ∀ i, kap P.u P.g * P.x i ^ 2 ≤ smallS
  kHle : kap P.u ((P.g⁻¹)^2) ≤ 1
  gap : 0 < P.u.re/2 - kap P.u ((P.g⁻¹)^2)
  cosine : 9/10 ≤ P.u.re

variable {ι σ : Type} [DecidableEq ι]

def phase (D : Pattern ι σ) (P : Params ι) (s : σ) :=
  (∑ i ∈ D.U s, P.x i) + ∑ i ∈ D.F s, P.z i

def height (D : Pattern ι σ) (P : Params ι) (s : σ) :=
  P.u.re / 2 * phase D P s ^ 2 + kap P.u P.g * (∑ i ∈ D.U s, P.x i^2) +
    kap P.u ((P.g⁻¹)^2) * ∑ i ∈ D.F s, P.z i^2

def GoodSlope (D : Pattern ι σ) (P : Params ι) (m : σ → ℝ) : Prop :=
  ∀ s t : σ, D.layer t = D.layer s → t ≠ s →
    m s * (phase D P t - phase D P s) < height D P t - height D P s

/-- Normal and tangent limits of a multiplicative perturbation of 1; the
centered normal coefficient is additive under products. -/
structure Jet (u : ℂ) (e : ℕ → ℝ) (f : ℕ → ℂ) (v a : ℝ) : Prop where
  tan : Tendsto (fun n => tangent u (f n - 1) / e n) atTop (𝓝 v)
  nor : Tendsto (fun n => normal u (f n - 1) / e n ^ 2) atTop (𝓝 (a - u.re / 2 * v^2))

structure Motion (P : Params ι) where
  e : ℕ → ℝ
  epos : ∀ n, 0 < e n
  elim0 : Tendsto e atTop (𝓝 0)
  /-- Actual half and full state factors, *not* normalized. -/
  H : ι → ℕ → ℂ
  F : ι → ℕ → ℂ
  hnz : ∀ i n, H i n ≠ 0
  fnz : ∀ i n, F i n ≠ 0
  jH : ∀ i, Jet P.u e (fun n => H i n * P.g) (P.x i) (-(kap P.u P.g * P.x i ^ 2))
  jF : ∀ i, Jet P.u e (fun n => F i n / P.g) (P.x i + P.z i)
      (kap P.u P.g * (P.x i + P.z i)^2)
  rhoA : ℕ → ℝ
  rhoB : ℕ → ℝ
  rhoC : ℕ → ℝ
  shellA : ∀ i n, ‖F i n - 1‖ = rhoA n
  shellB : ∀ i n, ‖H i n / F i n - 1‖ = rhoB n
  shellC : ∀ i n, ‖(H i n)⁻¹ - 1‖ = rhoC n

/-- Rational parametrization of the normalized gain circle. -/
def circ (u : ℂ) (d t : ℝ) : ℂ := 1 + u *
  (((( -t^2/(2*d)) : ℝ) : ℂ) + Complex.I*(t:ℂ)) / ((1+t^2/(4*d^2) : ℝ) : ℂ)

/-- A multiple of the third shell equation, avoiding division by either gain. -/
def res (h Z : ℂ) (t K : ℝ) : ℝ :=
  (Complex.normSq (h-Z) - (Complex.normSq (h-1) -
    2*Complex.normSq h*‖beta h‖*K*t^2)*Complex.normSq Z) /
      (2*Complex.normSq h*‖beta h‖*t^2)

structure JetRules : Prop where
  lim : ∀ {u : ℂ} {e : ℕ → ℝ} {f : ℕ → ℂ} {v a : ℝ}, ‖u‖ = 1 →
    (∀ n, 0 < e n) → Tendsto e atTop (𝓝 0) → Jet u e f v a → Tendsto f atTop (𝓝 1)
  mul : ∀ {u : ℂ} {e : ℕ → ℝ} {f g : ℕ → ℂ} {v a w b : ℝ}, ‖u‖ = 1 →
    (∀ n, 0 < e n) → Tendsto e atTop (𝓝 0) → Jet u e f v a → Jet u e g w b →
      Jet u e (fun n => f n * g n) (v+w) (a+b)
  inv : ∀ {u : ℂ} {e : ℕ → ℝ} {f : ℕ → ℂ} {v a : ℝ}, ‖u‖ = 1 →
    (∀ n, 0 < e n) → Tendsto e atTop (𝓝 0) → Jet u e f v a →
      Jet u e (fun n => (f n)⁻¹) (-v) (-a)
  residue : ∀ {u h : ℂ} {e : ℕ → ℝ} {f : ℕ → ℂ} {v a K : ℝ}, ‖u‖ = 1 →
    h ≠ 0 → h ≠ 1 → beta h = (‖beta h‖ : ℂ) * u →
    (∀ n, 0 < e n) → Tendsto e atTop (𝓝 0) → Jet u e f v a →
    Tendsto (fun n => res h (f n) (e n) K) atTop (𝓝 (K-a-kap u h * v^2))

structure CircRules : Prop where
  jets : ∀ {u : ℂ} {d v : ℝ} {e y : ℕ → ℝ}, ‖u‖ = 1 → 0 < d →
    (∀ n, 0 < e n) → Tendsto e atTop (𝓝 0) → Tendsto y atTop (𝓝 v) →
    Jet u e (fun n => circ u d (e n*y n)) v ((u.re - d⁻¹)/2 * v^2)
  shell : ∀ {g u : ℂ}, g ≠ 0 → g ≠ 1 → ‖u‖ = 1 → beta g = (‖beta g‖ : ℂ)*u →
    ∀ t, ‖g * circ u ‖beta g‖ t - 1‖ = ‖g - 1‖
  cont : ∀ (u : ℂ) (d : ℝ), 0 < d → Continuous (circ u d)

end E97
