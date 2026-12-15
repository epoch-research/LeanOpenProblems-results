import Submission.FourierData

/-! # Quantitative interfaces in the Fourier extraction -/
noncomputable section
open Filter Finset
namespace E773.FI

instance goodDec (r K : ℕ) (p : ZZ) : Decidable (Good r K p) := by unfold Good; infer_instance

/-- Pointwise and total mass on cosets, with the truncated second moment. -/
def MassBounds : Prop := ∀ (n m T : ℕ) (f : Fn) (A s a η : ℝ), 0 < m → m ≤ n →
  Bounded A f → 1 ≤ A → (s = 1 ∨ s = -1) → 0 ≤ η →
  (∀ j : ℕ, mass n f m s a j ≤ 1000 * A^2) ∧
  (∑ j ∈ range (grid n), mass n f m s a j) ≤ 1000 * A^2 * m ∧
  (∑ j ∈ range (grid n), smallMass n f m s a η j ^ 2) ≤
    1000 * m * (A^2 * ((T:ℝ)+1)^2 * η^2 + aliasTail n f m T)

/-- Alias moment bound, given the arithmetic multiplicity bounds. -/
def AliasSum : Prop := ∀ (n D₀ T g : ℕ) (P : Finset ZZ) (u m : ZZ → ℕ) (A B : ℝ) (f : Fn),
  0 < n → 0 < D₀ → D₀^5 ≤ n → 0 ≤ A → 0 ≤ B → Supported n f → Bounded A f →
  (∀ p ∈ P, 0 < u p ∧ 0 < m p ∧ u p * m p ≤ D₀ ∧ (u p).gcd (m p) ≤ g) →
  (∀ q : ℕ, q ≤ D₀ → T < q * g → (((P.filter fun p => q ∣ u p * m p).card):ℝ) ≤ B) →
  (∑ p ∈ P, (u p : ℝ) * ∑ h ∈ (bs (2*n)).filter (fun h => (u p:ℤ) ∣ h),
    aliasTail n (diff f h) (m p) T) ≤ 10000000 * n * g * B * A^8

/-- Arithmetic estimates for eventual use at `D₀=R^7`. -/
def GoodSizes : Prop := ∀ (r K : ℕ) (p : ZZ), 1024 ≤ r → Good r K p →
  0 < K ∧ pyU p ≠ 0 ∧ pyV p ≠ 0 ∧ pyW p ≠ 0 ∧
  r^2 ≤ K * (pyU p).natAbs ∧ r^2 ≤ K * (pyV p).natAbs ∧ r^2 ≤ K * (pyW p).natAbs ∧
  scaleLen p ≤ r^7 ∧ (pyU p).gcd (pyV p) ≤ 2*K^2 ∧ (pyU p).gcd (pyW p) ≤ 2*K^2 ∧
  (pyV p).gcd (pyW p) ≤ 2*K^2 ∧
  m1 p ≤ 64*(r^2)^2 ∧ m2 p ≤ 64*(r^2)^2 ∧ m3 p ≤ 64*(r^2)^2

variable [Scale]

def GoodCount : Prop := ∀ (T K : ℕ → ℕ), ¬Mild (vn T) → Mild (vn K) →
  ∃ B : ℕ → ℝ, Tiny (val B / qH) ∧ ∀ᶠ i in U, 0 ≤ B i ∧ ∀ q : ℕ, q ≤ (R i)^7 →
    T i < q * (4 * K i ^ 4) →
    ((((shell (R i)).filter (fun p => Good (R i) (K i) p ∧ q ∣ scaleLen p)).card) : ℝ) ≤ B i

/-- Application of the truncated moment bound to a single chosen large triple. -/
def GetWitness : Prop := ∀ (f g h : Fam) (K T J : ℕ → ℕ) (s : ℕ → ZZ × ℤ),
  Bdd f → Bdd g → Bdd h → Mild (vn K) → ¬Mild (vn J) → Tiny ((vn T + 1)/vn J) →
  Tiny (val fun i => tail f T pyU m1 i (s i)) →
  Tiny (val fun i => tail g T pyV m2 i (s i)) →
  Tiny (val fun i => tail h T pyW m3 i (s i)) →
  (∀ᶠ i in U, Good (R i) (K i) (s i).1 ∧
    (spanR i : ℝ)^2 ≤ K i * ‖triD (extent i) (s i).1 (s i).2 (f i) (g i) (h i)‖) →
  ∀ᶠ i in U, Witness (N i) (J i) (s i).1 (s i).2 (f i) (g i) (h i)

end E773.FI
