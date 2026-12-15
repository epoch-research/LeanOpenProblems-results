import Submission.GMData
import Submission.Approx

/-! # Spatial sampling on a grid and on finite cyclic rotations -/
noncomputable section
namespace E773.GM
open Filter Finset

abbrev Leaf (m : ℕ) := ℂ → GU.Pair m → ℂ
abbrev Field2 := ZZ → ℂ

/-- Spatial profiles are zero off the disk of radius 3. -/
def Reg (K L : ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ x, ‖f x‖ ≤ K) ∧ (∀ x y, ‖f x - f y‖ ≤ L * ‖x-y‖) ∧ (∀ x, 3 < ‖x‖ → f x = 0)

def Band (r C : ℕ) (K : ℝ) {m : ℕ} (A : Leaf m) : Prop :=
  1 ≤ K ∧ ∀ s, Reg K (K*(r:ℝ)^C) (fun x => A x s)

def plane (n : ℕ) (a : ZZ) : ℂ := emb a / (n:ℂ)

def lattice (n : ℕ) (f : Field2) : ℂ :=
  ((n:ℂ)^2)⁻¹ * ∑ a ∈ box (20*n), f a

def grid (n : ℕ) (f : ℂ → ℂ) : ℂ := lattice n fun a => f (plane n a)

def sample (n : ℕ) (z : ℂ) {m : ℕ} (A : Leaf m) : ℂ :=
  lattice n fun a => A (z * plane n a) (GU.ofInt m a)

def mixGrid (n : ℕ) {m : ℕ} [NeZero m] (A : Leaf m) : ℂ :=
  grid n fun x => GU.avgPairs m (A x)

def prodLeaf {m : ℕ} (A B : Leaf m) : Leaf m := fun x s => A x s * star (B x s)

def root (J k : ℕ) : ℂ := e ((k:ℝ) / J)

@[simp] theorem norm_root (J k : ℕ) : ‖root J k‖ = 1 := norm_e _

def circ (J : ℕ) (f : ℂ → ℂ) : ℂ := (J:ℂ)⁻¹ * ∑ a ∈ range J, f (root J a)

def circCorr (J : ℕ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  circ J fun u => f u * star (g (z*u))

def realProj (J : ℕ) {m : ℕ} (A : Leaf m) : Leaf m :=
  fun x s => circ J fun u => A (u*x) s

def modProj {m : ℕ} [NeZero m] (F : GU.Pair m → ℂ) (s : GU.Pair m) : ℂ :=
  GU.avgUnits m fun t => F (GU.mul s (GU.ratio t))

def proj (J : ℕ) {m : ℕ} [NeZero m] (A : Leaf m) : Leaf m :=
  fun x => modProj (realProj J A x)

def polar (p : ZZ) : ℂ := emb p / star (emb p)

def CircleLip (K L : ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u, ‖u‖ = 1 → ‖f u‖ ≤ K) ∧
  ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → ‖f u - f v‖ ≤ L * ‖u-v‖

def powers (d : ℕ) := range d ×ˢ range d

def freq (p : ℕ × ℕ) : ℤ := (p.2:ℤ) - p.1

/-- Angular correlations are uniformly approximated by polynomials with small
coefficient `ℓ¹` norm; an index for each pair of terms in a Fejér kernel. -/
def Fejer : Prop := ∀ (J d : ℕ), 0 < d → d < J →
  ∀ (K L : ℝ), 0 ≤ K → 0 ≤ L → ∀ f g : ℂ → ℂ, CircleLip K L f → CircleLip K L g →
  ∃ c : ℕ × ℕ → ℂ, (∑ p ∈ powers d, ‖c p‖) ≤ K^2 ∧
    (∑ p ∈ powers d, if freq p = 0 then c p else 0) = circ J f * star (circ J g) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      ‖circCorr J f g z - ∑ p ∈ powers d, c p * z^(freq p)‖ ≤ 2*K*L / Real.sqrt d

def angPart (r : ℕ) (W : ZZ → ℝ) {m : ℕ} [NeZero m] (t : GU.Pair m) (f g : ℂ → ℂ) : ℂ :=
  ∑ p ∈ (shell r).filter (fun p => GU.ofInt m p = t),
    ((W p : ℂ) * (atom p:ℂ)) * circCorr (r^40000) f g (polar p)

/-- Modular projections have a Gram identity at a single real point. -/
def Modular : Prop := ∀ (m : ℕ) [NeZero m] (F G : GU.Pair m → ℂ),
  GU.avgPairs m (fun s => GU.avgUnits m (fun t => F (GU.mul s (GU.bar t)) * star (G (GU.mul s t)))) =
    GU.avgPairs m (fun s => modProj F s * star (modProj G s))

variable [Scale]

def Nice {m : ℕ → ℕ} (C : ℕ) (A : ∀ i, Leaf (m i)) : Prop :=
  ∃ K : ℕ → ℝ, Mild (val K) ∧ ∀ᶠ i in U, Band (R i) C (K i) (A i)

/-- Jacobian quadrature for one complex dilation/rotation. -/
def Conform : Prop := ∀ (z : ℕ → ℂ) (K : ℕ → ℝ) (f : ℕ → ℂ → ℂ), Mild (val K) →
  (∀ᶠ i in U, 1 ≤ ‖z i‖ ∧ ‖z i‖ ≤ (R i : ℝ)^5) →
  (∀ᶠ i in U, Reg (K i) (K i * (R i:ℝ)^15000) (f i)) →
  Close (fun i => (‖z i‖:ℂ)^2 * grid (N i) (fun x => f i (z i * x)))
    (fun i => grid (N i) (f i))

def Quadrature : Prop := ∀ (m : ℕ → ℕ) [∀ i, NeZero (m i)] (A : ∀ i, Leaf (m i))
    (z : ℕ → ℂ), Mild (vn m) → Nice 15000 A →
  (∀ᶠ i in U, 1 ≤ ‖z i‖ ∧ ‖z i‖ ≤ (R i : ℝ)^2) →
  Close (fun i => (‖z i‖:ℂ)^2 * sample (N i) (z i) (A i)) (fun i => mixGrid (N i) (A i))

def Along (W : Weights) : Prop := ∀ (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (t : ∀ i, GU.Pair (m i)) (f g : ℕ → ℂ → ℂ) (K : ℕ → ℝ), Mild (vn m) → Mild (val K) →
  (∀ᶠ i in U, CircleLip (K i) (K i*(R i:ℝ)^14000) (f i) ∧
    CircleLip (K i) (K i*(R i:ℝ)^14000) (g i)) →
  Close (fun i => angPart (R i) (W i) (t i) (f i) (g i))
    (fun i => mainTerm 0 (t i) *
      (circ ((R i)^40000) (f i) * star (circ ((R i)^40000) (g i))))

/-- Average the real angular correlation at fixed coordinate and residue. -/
def orbital (J : ℕ) {m : ℕ} (A B : Leaf m) (p : ZZ) : Leaf m := fun x s =>
  let t := GU.ofInt m p
  circCorr J (fun u => A (u*x) (GU.mul s (GU.bar t))) (fun u => B (u*x) (GU.mul s t)) (polar p)

def OrbitalGram (W : Weights) : Prop := ∀ (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (A B : ∀ i, Leaf (m i)), Mild (vn m) → Nice 13000 A → Nice 13000 B →
  Close (fun i => ∑ p ∈ shell (R i), ((W i p:ℂ) * (atom p:ℂ)) *
      mixGrid (N i) (orbital ((R i)^40000) (A i) (B i) p))
    (fun i => mixGrid (N i) (prodLeaf (proj ((R i)^40000) (A i)) (proj ((R i)^40000) (B i))))

end E773.GM
