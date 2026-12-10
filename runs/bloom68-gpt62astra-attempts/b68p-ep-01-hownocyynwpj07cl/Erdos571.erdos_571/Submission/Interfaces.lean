import Submission.PathCore

/-! Intermediate estimates used by the two-apex construction. -/
open SimpleGraph Finset MvPolynomial
namespace Erdos571.Work

abbrev BaseField := ZMod 2
/-- Elimination by rational parametrization of a full-rank system of linear constraints. -/
def ElimLaw : Prop := ∀ (V H B I Z : Type) [Fintype V] [Fintype H] [Fintype B] [Fintype I] [Fintype Z],
  Fintype.card V + Fintype.card H * (Fintype.card B - Fintype.card I) < Fintype.card H * Fintype.card B + Fintype.card Z →
  ∀ (M : I → B → MvPolynomial V BaseField) (rhs : H → I → MvPolynomial V BaseField)
    (out : Z → MvPolynomial V BaseField),
  ∃ P : MvPolynomial ((H × B) ⊕ Z) BaseField, P ≠ 0 ∧
    ∀ (K : Type) [Field K] [Algebra BaseField K] (x : V → K) (c : H × B → K),
      Function.Surjective (fun (u : B → K) (i : I) => ∑ t, aeval x (M i t) * u t) →
      (∀ h i, ∑ t, aeval x (M i t) * c (h,t) = aeval x (rhs h i)) →
      aeval (Sum.elim c (fun z => aeval x (out z))) P = 0

/-- Uniform algebraic avoidance: arbitrary large binary fields give forbidden-power-free graphs. -/
def LowerFiniteLaw : Prop := ∀ F : Rooted, 0 < a F → a F ≤ b F → (∀ t, 0 < t → (powScheme F t).Rigid) →
  ∃ t : ℕ, 0 < t ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, let q := 2^k; q^(2*b F-a F) ≤
    extremalNumber (2*q^(b F)) (powScheme F t).graph

/-- Bounding minimum degree on all almost-regular hosts. -/
def RegUpper {V : Type} (H : SimpleGraph V) (y : ℝ) : Prop := ∀ K : ℕ, 0 < K →
  ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
    0 < Fintype.card W → H.Free G → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
    (d : ℝ) ≤ C * (Fintype.card W : ℝ)^y

def RegularizationLaw : Prop := ∀ {V : Type} (H : SimpleGraph V) {y : ℝ}, 0 < y → y < 1 →
  RegUpper H y → Upper H y

noncomputable def routesWith {W : Type} [Fintype W] (G : SimpleGraph W) (j : ℕ) (P : Word W j → Prop) : Finset (Word W j) := by
  classical exact univ.filter fun p => Route G p ∧ P p
@[simp] theorem mem_routesWith {W : Type} [Fintype W] (G : SimpleGraph W) (j : ℕ) (P : Word W j → Prop) (p : Word W j) :
    p ∈ routesWith G j P ↔ Route G p ∧ P p := by classical simp [routesWith]

def PathCountsLaw : Prop := ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
  (∀ d j : ℕ, (∀ v, d ≤ G.degree v) → Fintype.card W * (d-j)^j ≤ (routesWith G j (fun _ => True)).card) ∧
  ∀ D : ℕ, (∀ v, G.degree v ≤ D) →
    (∀ j b l (hl : b+l ≤ j) (w : Word W l),
      (routesWith G j (fun p => slice p b l hl = w)).card ≤ D^(j-l)) ∧
    (∀ j (i : Fin (j+1)) (hi : 0 < i.val) (u v : W),
      (routesWith G j (fun p => firstV p = u ∧ p i = v)).card ≤ D^(j-1))

/-- From a positive density of paths with rich ends, find a rich rectangle incident to one star. -/
def FarmLaw : Prop := ∀ j K L U M : ℕ, 2 ≤ j → 0 < K → 0 < L → 0 < U → 0 < M →
  ∃ C d₀ : ℕ, 0 < C ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (d T : ℕ) (S : Finset (Word W j)), d₀ ≤ d → (∀ v, G.degree v ≤ K*d) →
    (∀ p ∈ S, Route G p) → (∀ (u v w : W) (hj : 0 < j), (tailsAt S u v w hj).card ≤ L) →
    Fintype.card W * d^j < U * (richPaths S T).card →
    ∃ (v : W) (X Y : Finset W), M ≤ X.card ∧ d^(j-1) ≤ C*Y.card ∧
      Disjoint X Y ∧ v ∉ X ∧ v ∉ Y ∧ (∀ u ∈ X, G.Adj v u) ∧
      (∀ u ∈ X, ∀ w ∈ Y, T < (endsAt S u w).card)

/-- A sufficiently large collection of paths from one point to Y contains a broom at Y. -/
def BroomLaw : Prop := ∀ j h s M : ℕ, s+1 ≤ j → 0 < h →
  ∃ Q : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ)
    (u : W) (Y Z : Finset W) (S : Finset (Word W j)), (∀ v, G.degree v ≤ D) → u ∉ Z → Z.card ≤ M →
    (∀ p ∈ S, Route G p ∧ firstV p = u ∧ lastV p ∈ Y) → Q * D^(j-1) < S.card →
    Nonempty (Broom (G:=G) h s Y Z)

/-- Admissible paths with too many competitors are scarce. -/
def HeavyLaw : Prop := ∀ (J : Scheme) (m j K L U : ℕ), 2 ≤ j → j ≤ m+1 → 0 < K → 0 < L → 0 < U →
  ∃ T d₀ : ℕ, 0 < T ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Word W j)), d₀ ≤ d → (aug J m).Free G → (∀ v, G.degree v ≤ K*d) →
    (∀ p ∈ S, Route G p) → (∀ (u v w : W) (hj : 0 < j), (tailsAt S u v w hj).card ≤ L) →
    (∀ (u v w : W) (i : Fin (j+1)), 0 < i.val → i.val < j → (hitAt S u v w i).card ≤ L^2) →
    U * (richPaths S T).card ≤ Fintype.card W * d^j

/-- Many paths between fixed apices with bounded local multiplicities. -/
noncomputable def LightLaw : Prop := by
  classical
  exact ∀ (J : Scheme) (m K : ℕ), 0 < K →
    ∃ L d₀ : ℕ, 0 < L ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (d : ℕ), 0 < Fintype.card W → d₀ ≤ d → (aug J m).Free G → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
      ∃ (z z' : W) (S : Finset (Word W (m+3))), z ≠ z' ∧ (∀ p ∈ S, Route G p ∧ firstV p = z ∧ lastV p = z') ∧
        d^(m+3) ≤ L * Fintype.card W * S.card ∧
        (∀ u w : W, (S.filter fun p => firstV (slice p 1 (m+1) (by omega)) = u ∧ lastV (slice p 1 (m+1) (by omega)) = w).card ≤ L) ∧
        (∀ v : W, (S.filter fun p => v ∈ innerSet (slice p 1 (m+1) (by omega))).card ≤ L)

def GoodPowers (F : Rooted) : Prop := ∀ t, 0 < t → (powScheme F t).Rigid

def SeedLaw : Prop := ∃ F : Rooted, a F = 1 ∧ b F = 1 ∧ GoodPowers F ∧
  ∀ t, 0 < t → Upper (powScheme F t).graph 0

def StepLaw : Prop := ∀ (F : Rooted) (m : ℕ), 0 < a F → GoodPowers F →
  ∃ F' : Rooted, a F' = a F + m * b F ∧ b F' = a F + (m+1) * b F ∧ GoodPowers F' ∧
    ∀ t, 0 < t → (powScheme F' t).graph ⊑ aug (powScheme F t) m

def ProjectionLaw : Prop := ∀ (J : Scheme) (m : ℕ) {x : ℝ},
  0 ≤ x → x < 1 → J.Rigid → Upper J.graph x → RegUpper (aug J m) (1/((m:ℝ)+2-x))

/-- Simultaneous specialization followed by distinct-value grid testing. -/
def GridLaw : Prop := ∀ (I C Z : Type) [Fintype I] [Fintype C] [Fintype Z]
  (P : I → MvPolynomial (C ⊕ Z) BaseField), (∀ i, P i ≠ 0) →
  ∃ T : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra BaseField K], T ≤ Fintype.card K →
    ∃ c : C → K, ∀ (i : I) (A : Finset K), T ≤ A.card →
      ∃ z : Z ↪ K, (∀ j, z j ∈ A) ∧ aeval (Sum.elim c z) (P i) ≠ 0

open Classical in
/-- Multivariate interpolation at distinct sites. -/
def InterpLaw : Prop := ∀ (A I : Type) [Fintype A] [Fintype I] (K : Type) [Field K] (m : ℕ),
  Fintype.card I ≤ m → ∀ x : I ↪ (A → K),
    Function.Surjective (fun (u : (A → Fin (m+1)) → K) (i : I) =>
      ∑ t, (∏ j, x i j ^ (t j).val) * u t)

end Erdos571.Work
