import Submission.E773.PolarDefs
import Submission.E773.Packing
import Submission.E773.ScaleLocal

/-! Interfaces between row cube freezing and physical ray placement. -/
namespace E773.Polar7
open scoped Pointwise

/-- Chosen synchronized point coordinates at a fixed index, on a row-column graph. -/
structure Chosen {N K : ℕ} (X Y Z : Piece N K) (k : ℤ) (P : ℕ) (E : Finset Ang) where
  xD : ℤ → ℤ → T
  xU : ℤ → ℤ → T
  xV : ℤ → ℤ → T
  d_mem : ∀ h j : ℤ, (h,j) ∈ E → (D (h,j)*k, xD h j) ∈ X.pts-X.pts
  u_mem : ∀ h j : ℤ, (h,j) ∈ E → (U (h,j)*k, xU h j) ∈ Y.pts-Y.pts
  v_mem : ∀ h j : ℤ, (h,j) ∈ E → (V (h,j)*k, xV h j) ∈ Z.pts-Z.pts
  sync : ∀ h j : ℤ, (h,j) ∈ E → ∃ t : T, ‖xD h j-D (h,j)•t‖ ≤ 2/(P:ℝ) ∧
    ‖xU h j-U (h,j)•t‖ ≤ 2/(P:ℝ) ∧ ‖xV h j-V (h,j)•t‖ ≤ 2/(P:ℝ)

/-- The intermediate pure-fiber assertion; all second differences become constants
in the column variable on one subset. -/
def FreezeLaw : Prop := ∀ {N K : ℕ} (X Y Z : Piece N K) {k : ℤ} {P : ℕ}
  {E : Finset Ang} (w : Chosen X Y Z k P E) (_hN : 0 < N) {d v s t m n : ℤ}
  {A : Finset ℤ}, (∀ j∈A, ∀ a ∈ shifts [v,s,t,m,n], (d+a,j) ∈ E) →
  ∃ F ⊆ A, A.card ≤ K^198 * F.card ∧ ∃ z h : Fin 6 → T, ∀ j∈F, ∀ i,
    let p := pairs v s t m n i
    curv w.xV d p.1 p.2 j = z i ∧
      curv (fun r e => w.xD r e + w.xU r e) d p.1 p.2 j = h i

/-- A positive-stride ray in a finite carrier, at the original frequency resolution. -/
def HasRay (P M B : ℕ) (u : ℤ) (A : Finset Plane) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∃ α β : T, ∃ F ⊆ pos M, M ≤ B * F.card ∧
    ∀ e ∈ F, ∃ z : T, (u*e,z) ∈ A ∧ ‖(q:ℤ) • z - (e • α + β)‖ ≤ (B:ℝ)/P

/-- Numerical specialization of the two-multiplier sharpening lemma to raw polarization errors. -/
def FinishLaw : Prop := ∀ {J M S P : ℕ} {v s t m n k : ℤ} {F : Finset ℤ}
    (Z : ℤ → T) {B : Finset Plane} {a b a' b' : T},
    2 ≤ J → J^125 ≤ S → S ≤ M → J^1938 ≤ M → J^1938*M^6 ≤ P →
    v ∈ pos S → s ∈ pos (J^125) → t ∈ pos (J^125) →
    m ∈ pos M → (M:ℤ) ≤ (J^125:ℕ)*m → n ∈ pos M → (M:ℤ) ≤ (J^125:ℕ)*n →
    F ⊆ pos M → M ≤ J^323*F.card → (∀ e ∈ F, (2*v*k*e, Z e) ∈ B) →
    (∀ j ∈ F, ‖(2*s*t) • Z j - (j • a + b)‖ ≤
        4 * ((↑|v| : ℝ) + ↑|s| + ↑|t|) * (6*M/P) ∧
      ‖(2*m*n) • Z j - (j • a' + b')‖ ≤
        4 * ((↑|v| : ℝ) + ↑|m| + ↑|n|) * (6*M/P)) →
    HasRay P M (J^1938) (2*v*k) B

/-- Fixed common index to variable row-stride ray; the quoted powers do not depend on k. -/
def FixedLaw : Prop := ∀ {M S N K P J : ℕ} (X Y Z : Piece N K) (k : ℤ) (E : Finset Ang),
  0 < N → K ≤ J → 2 ≤ J → J^125 ≤ S → S ≤ M → J^1938 ≤ M → J^1938*M^6 ≤ P →
  E ⊆ pos M ×ˢ pos M → M^2 ≤ J * E.card →
  (∀ a ∈ E, hitErr (2/(P:ℝ)) a k (X.pts-X.pts) (Y.pts-Y.pts) (Z.pts-Z.pts)) →
  ∃ v ∈ pos S, (S:ℤ) ≤ (J^125:ℕ)*v ∧ HasRay P M (J^1938) (2*v*k) (Z.layer 2 2)

/-- Prescribed powers of the common level. Covers all scales from `short` to `bigN`,
by allowing the stride to have size `l^t` up to a fixed budget. -/
def ScaleLaw : Prop := ∃ C : ℕ, ∀ {l K P : ℕ} (X Y Z : Piece (bigN l) K),
  2 ≤ K → K^C ≤ l → bigN l ≤ P → syncData l K P X.pts Y.pts Z.pts →
  ∀ t : ℕ, t ≤ 99998 → ∃ u : ℕ, 0 < u ∧ u ≤ K^C*l^t ∧ l^t ≤ K^C*u ∧
    HasRay P (short l) (K^C) (u:ℤ) (Z.layer 2 2)

end E773.Polar7
