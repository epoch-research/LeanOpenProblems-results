import Submission.GMForm

/-! # Resonance tests for packet pairs -/
noncomputable section
namespace E773.GM
open Filter Finset

/-- Nonconstant coefficients of a quadratic on two variables. -/
structure Quad where
  A : ℝ
  B : ℝ
  C : ℝ
  X : ℝ
  Y : ℝ

def Quad.lead (P : Quad) (v : ZZ) : ℝ :=
  P.A * (v.1:ℝ)^2 + P.B * (v.2:ℝ)^2 + P.C * v.1 * v.2

def Quad.deriv (P : Quad) (a v : ZZ) : ℝ :=
  (2*P.A*a.1 + P.C*a.2 + P.X)*v.1 + (2*P.B*a.2 + P.C*a.1 + P.Y)*v.2

def Quad.eval (P : Quad) (a : ZZ) : ℝ := P.lead a + P.X * a.1 + P.Y * a.2

def Quad.line (P : Quad) (a v : ZZ) (m : ℕ) (t : ℤ) : ℝ :=
  (m:ℝ)^2 * P.lead v * (t:ℝ)^2 + (m:ℝ) * P.deriv a v * t

def quadSum (T : ℕ) (P : Quad) (w : Field2) : ℂ := ∑ a ∈ box T, e (P.eval a) * w a

def lineSum (H' m : ℕ) (P : Quad) (a v : ZZ) : ℂ :=
  ∑ t ∈ Ico (0:ℤ) H', e (P.line a v m t)

def Slow (r n b m : ℕ) (K : ℝ) (w : Field2) : Prop :=
  (∀ a, ‖w a‖ ≤ K) ∧ ∀ a a', GU.ofInt m a = GU.ofInt m a' →
    ‖w a - w a'‖ * n ≤ K * (r:ℝ)^b * ‖emb a - emb a'‖

/-- A trace close to a small-denominator rational. -/
def Arc (r n b k : ℕ) (K x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ∧ ∃ z : ℤ, |x - (z:ℝ)/q| * (n:ℝ)^k ≤ K * (r:ℝ)^b

/-- One term of the tensor expansion. -/
abbrev Duo := Wave × Wave

def duo (n : ℕ) (X : Duo) := tensor (X.1.fn n) (X.2.fn n)

def quadDuo (X : Duo) : Quad := ⟨X.1.a, X.2.a, 0, X.1.b, X.2.b⟩

/-- Phase of the product `duo X (left p a) * star (duo Y (right p a))`. -/
def combine (X Y : Duo) (p : ZZ) : Quad :=
  let c := (p.1:ℝ)
  let d := (p.2:ℝ)
  ⟨c^2*(X.1.a-Y.1.a) + d^2*(X.2.a-Y.2.a),
   d^2*(X.1.a-Y.1.a) + c^2*(X.2.a-Y.2.a),
   2*c*d*(X.1.a+Y.1.a-X.2.a-Y.2.a),
   c*(X.1.b-Y.1.b) - d*(X.2.b+Y.2.b),
   d*(X.1.b+Y.1.b) + c*(X.2.b-Y.2.b)⟩

variable [Scale]

/-- A large smooth weighted sum on a box; shifts must preserve the residue. -/
def Strong (b : ℕ) (P : ℕ → Quad) : Prop :=
  ∃ (T m : ℕ → ℕ) (K : ℕ → ℝ) (w : ℕ → Field2), Mild (vn m) ∧ Mild (val K) ∧
    (∀ᶠ i in U, 0 < m i ∧ N i ≤ R i*T i ∧ T i ≤ 20*N i ∧
      Slow (R i) (N i) b (m i) (K i) (w i)) ∧
    (vn T)^2 ≪ₛ vc (fun i => quadSum (T i) (P i) (w i))

/-- Small rational denominator and distance at most `R^b/N^k` up to mild factors. -/
def Major (b k : ℕ) (x : H) : Prop := ∃ q z : ℕ → ℤ, Mild (vz q) ∧ vz q ≠ 0 ∧
    (vz q * x - vz z) * nH^k ≪ₛ rH^b

def QuadMajor (b : ℕ) (P : ℕ → Quad) : Prop :=
  Major b 2 (val fun i => (P i).A) ∧ Major b 2 (val fun i => (P i).B) ∧
  Major b 2 (val fun i => (P i).C) ∧ Major b 1 (val fun i => (P i).X) ∧
  Major b 1 (val fun i => (P i).Y)

/-- A large single progression average along any of the three short directions. -/
def ShiftTest : Prop := ∀ B : ℕ, 10 ≤ B → B ≤ 5000 → ∀ P : ℕ → Quad,
  Strong (B-10) P → ∀ v ∈ box 1,
  ∃ (a : ℕ → ZZ) (m H' : ℕ → ℕ), Mild (vn m) ∧
    (∀ᶠ i in U, 0 < m i ∧ R i ^ B * H' i = N i ∧ a i ∈ box (20*N i)) ∧
    vn H' ≪ₛ vc (fun i => lineSum (H' i) (m i) (P i) (a i) v)

def Weyl2 : Prop := ∀ B : ℕ, 10 ≤ B → B ≤ 5000 → ∀ P : ℕ → Quad,
  Strong (B-10) P → QuadMajor (2*B) P

def GoodDuo (X : ℕ → Duo) : Prop :=
  Smooth 510 (fun i => (X i).1) ∧ Smooth 510 (fun i => (X i).2)

/-- Frequency of the radial component that we keep. -/
abbrev carrier (X : ℕ → Duo) := val fun i => (X i).1.a

def Active (X : ℕ → Duo) : Prop :=
  Major 1200 2 ((val fun i => (X i).2.a) - carrier X) ∧
  Major 1200 1 (val fun i => (X i).1.b) ∧ Major 1200 1 (val fun i => (X i).2.b)

def Dense (S : ℕ → Finset ZZ) : Prop :=
  qH ≪ₛ sz S ∧ (∀ᶠ i in U, S i ⊆ shell (R i))

def Often (P : (ℕ → ZZ) → Prop) : Prop := ∃ S : ℕ → Finset ZZ,
  Dense S ∧ ∀ p : ℕ → ZZ, (∀ᶠ i in U, p i ∈ S i) → P p

/-- A dense grid has many horizontal or vertical edges with the same short step. -/
def ShortEdge : Prop := ∀ S : ℕ → Finset ZZ, Dense S → ∀ b : Bool,
  ∃ (T : ℕ → Finset ZZ) (h : ℕ → ℤ), Dense T ∧ Mild (vz h) ∧ vz h ≠ 0 ∧
    ∀ᶠ i in U, ∀ p ∈ T i, p ∈ S i ∧ p + (if b then (h i,0) else (0,h i)) ∈ S i

def DenseForm (W : Weights) : Prop := ∀ X Y : ℕ → Duo, GoodDuo X → GoodDuo Y →
  ¬ Tiny (vc fun i => bil (R i) (N i) (W i) (duo (N i) (X i)) (duo (N i) (Y i))) →
  Often fun p => Strong 590 (fun i => combine (X i) (Y i) (p i))

def Isolate : Prop := ∀ X Y : ℕ → Duo,
  (Often fun p => QuadMajor 1200 (fun i => combine (X i) (Y i) (p i))) →
  Active X ∧ Active Y ∧ Major 1200 2 (carrier X - carrier Y)

def Resonance (W : Weights) : Prop := ∀ X Y : ℕ → Duo, GoodDuo X → GoodDuo Y →
  ¬ Tiny (vc fun i => bil (R i) (N i) (W i) (duo (N i) (X i)) (duo (N i) (Y i))) →
  Active X ∧ Active Y ∧ Major 1200 2 (carrier X - carrier Y)

def MeanRes : Prop := ∀ X : ℕ → Duo, GoodDuo X →
  ¬ Tiny (vc fun i => lattice (N i) (duo (N i) (X i))) →
  Active X ∧ Major 1200 2 (carrier X)

def RadRes : Prop := ∀ (m l : ℕ → ℕ) [∀ i, NeZero (m i)] [∀ i, NeZero (l i)]
    (A : ∀ i, Leaf (m i)) (B : ∀ i, Leaf (l i)) (α β : ℕ → ℝ),
  Mild (vn m) → Mild (vn l) → Nice 4000 A → Nice 4000 B →
  ¬ Tiny (vc fun i => inn (N i) (radial (α i) (evalGrid (N i) (A i)))
      (radial (β i) (evalGrid (N i) (B i)))) →
  Major 10000 2 (val α - val β)

def RadMean : Prop := ∀ (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (A : ∀ i, Leaf (m i)) (α : ℕ → ℝ), Mild (vn m) → Nice 4000 A →
  ¬ Tiny (vc fun i => lattice (N i) (radial (α i) (evalGrid (N i) (A i)))) →
  Major 10000 2 (val α)

end E773.GM
