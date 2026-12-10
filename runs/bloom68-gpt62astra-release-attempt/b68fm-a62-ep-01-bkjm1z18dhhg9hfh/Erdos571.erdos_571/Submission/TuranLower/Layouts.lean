import Submission.TuranLower.Monomials
import Submission.TuranLower.Incidence

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Uniform control of actual polynomial edge layouts. `V` indexes the
scalar slots in the layout, `σ` the coordinates of one point, `Row` the
distinct points on which the polynomials all vanish. One can read slots
in different orders at every different layout. -/

namespace TuranLower
open MvPolynomial Fintype

/-- The observed scalars and the coordinates of every zero point are read
from a common list of `V` slots. Only the zero points must be distinct. -/
def LayoutObs (V Row : Type) {I σ E : Type} [Fintype σ] [Field E] {d t : ℕ}
    (c : I × Mon σ d → E) (z : Fin t → E) : Prop :=
  ∃ (x : V → E) (pt : Row → σ → V) (read : Fin t → V),
    Function.Injective (fun j ↦ x ∘ pt j) ∧
    (∀ (i : I) (j : Row), atPoint (fun m ↦ c (i,m)) (x ∘ pt j) = 0) ∧ z = x ∘ read

/-- The generic projection theorem with just the *dimension budget* and the
interpolation degree in its hypotheses. In the rooted-power application the
strict inequality reduces to `b*r < t`. -/
theorem layout_projection_bound {k V I σ Row : Type} [Field k] [Fintype V] [Fintype I]
    [Fintype σ] [Fintype Row] (i₀ : σ) {t d : ℕ} (hd : card Row - 1 ≤ d)
    (hv : card V < t + card I * card Row) :
    ∃ (g : MvPolynomial (I × Mon σ d) k) (B : ℕ), g ≠ 0 ∧
      ∀ {E : Type} [Field E] [Algebra k E] (c : I × Mon σ d → E), aeval c g ≠ 0 →
        ∀ S : Finset E, (∀ z : Fin t → E, (∀ j, z j ∈ S) → Function.Injective z →
          LayoutObs V Row c z) → S.card ≤ B := by
  classical
  let Case := (Row → σ → V) × (Fin t → V)
  let A (u : Case) : Matrix Row (Mon σ d) (MvPolynomial V k) :=
    fun j m ↦ atMon (fun v ↦ X (u.1 j v)) m
  let obs (u : Case) (j : Fin t) : MvPolynomial V k := X (u.2 j)
  have hM := card_mon_ge i₀ hd
  have he : card I * (card (Mon σ d) - card Row) + card I * card Row = card I * card (Mon σ d) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hM]
  obtain ⟨g, B, hg, hB⟩ := incidence_projection_bound (I := I) A obs (by omega)
  refine ⟨g, B, hg, ?_⟩
  intro E _ _ c hc S hS
  apply hB c hc S
  intro z hz hi
  obtain ⟨x, pt, read, hw, hker, rfl⟩ := hS z hz hi
  let u : Case := (pt,read)
  have hentry (j m) : aeval x (A u j m) = atMon (x ∘ pt j) m := by
    classical simp [A, u, atMon, Finsupp.prod]
  refine ⟨u, x, ?_, ?_, ?_⟩
  · have hmat : (A u).map (aeval x) = (fun j m ↦ atMon (x ∘ pt j) m : Matrix Row (Mon σ d) E) := by
      ext; apply hentry
    rw [hmat]
    exact monomial_matrix_onto hd hw
  · intro i j
    simpa only [hentry, atPoint] using hker i j
  · funext j; simp [obs, u]

end TuranLower
