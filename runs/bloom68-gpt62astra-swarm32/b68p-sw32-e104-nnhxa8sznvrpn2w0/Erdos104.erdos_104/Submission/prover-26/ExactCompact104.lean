import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Data.Finset.Preimage
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Order.Filter.Finite

/-!
# Exact compactness for ordered polynomial diagrams

`Erdos104.ExactCompact.compact_prefix` turns exact real solutions of all finite
prefixes of a diagram into one solution in mathlib's fixed `Hyperreal`.
`compact_finset_iff` uses arbitrary countable constraint labels and finite
subsystems instead. The coordinate type need not be countable. Coefficients
are interpreted by `c : R →+* ℝ` (e.g. `Int.castRingHom ℝ`, `Rat.castHom ℝ`,
or `RingHom.id ℝ`), then embedded as constant hyperreals. `finite_transfer`
gives both directions for a fixed finite system without quantifier elimination.
`hyperreal_isRealClosed` certifies the target as an `IsRealClosed` ordered
field (`letI := hyperreal_isRealClosed` if a local instance is needed).
-/
namespace Erdos104.ExactCompact

open Filter

noncomputable section

/-- Four tests against zero; test `q - p` for comparisons between `p` and `q`. -/
inductive Test where
  | eqZero | neZero | pos | nonneg
  deriving DecidableEq

/-- Interpretation of a test in the ordered target. -/
def Test.Holds {K : Type*} [Zero K] [Preorder K] : Test → K → Prop
  | .eqZero, z => z = 0
  | .neZero, z => z ≠ 0
  | .pos, z => 0 < z
  | .nonneg, z => 0 ≤ z

/-- A polynomial in the coordinates `σ`, together with a test of its value. -/
structure Atom (σ : Type*) (R : Type*) [CommSemiring R] where
  poly : MvPolynomial σ R
  test : Test

variable {σ R ι : Type*} [CommSemiring R]

/-- Satisfying the atom with coefficient interpretation `c` and coordinates `x`. -/
def Atom.Holds {K : Type*} [CommSemiring K] [Preorder K] (a : Atom σ R)
    (c : R →+* K) (x : σ → K) : Prop :=
  a.test.Holds (a.poly.eval₂ c x)

/-- The same coefficients in the ordered extension via constant sequences. -/
def hyperCoeff (c : R →+* ℝ) : R →+* Hyperreal :=
  Hyperreal.coeRingHom.toRingHom.comp c

@[simp] theorem hyperCoeff_int : hyperCoeff (Int.castRingHom ℝ) = Int.castRingHom Hyperreal :=
  Subsingleton.elim _ _

@[simp] theorem hyperCoeff_rat : hyperCoeff (Rat.castHom ℝ) = Rat.castHom Hyperreal :=
  Subsingleton.elim _ _

/-- Take the hyperreal class of the witness sequence separately in each coordinate. -/
def point (x : ℕ → σ → ℝ) : σ → Hyperreal := fun i => Hyperreal.ofSeq fun n => x n i

/-- Polynomial evaluation commutes with the coordinatewise ultrapower construction. -/
theorem eval₂_point (p : MvPolynomial σ R) (c : R →+* ℝ) (x : ℕ → σ → ℝ) :
    p.eval₂ (hyperCoeff c) (point x) = Hyperreal.ofSeq (fun n => p.eval₂ c (x n)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq]
    rfl
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    rfl

/-- Exact preservation *and reflection*, including nonzero and strict sign. -/
theorem Test.holds_ofSeq_iff (t : Test) (f : ℕ → ℝ) :
    t.Holds (Hyperreal.ofSeq f) ↔ ∀ᶠ n in hyperfilter ℕ, t.Holds (f n) := by
  have he : Hyperreal.ofSeq f = 0 ↔ ∀ᶠ n in hyperfilter ℕ, f n = 0 :=
    Germ.coe_eq (f := f) (g := fun _ => 0)
  cases t with
  | eqZero => exact he
  | neZero => exact he.not.trans Ultrafilter.eventually_not.symm
  | pos => exact Hyperreal.ofSeq_lt_ofSeq (f := fun _ => 0) (g := f)
  | nonneg => exact Hyperreal.ofSeq_le_ofSeq (f := fun _ => 0) (g := f)

/-- The polynomial atom is true at `point x` iff it is true on an ultrafilter-large
set of stages. This equivalence does not require convergence or boundedness. -/
theorem Atom.holds_point_iff (a : Atom σ R) (c : R →+* ℝ) (x : ℕ → σ → ℝ) :
    a.Holds (hyperCoeff c) (point x) ↔ ∀ᶠ n in hyperfilter ℕ, a.Holds c (x n) := by
  unfold Atom.Holds
  rw [eval₂_point]
  exact a.test.holds_ofSeq_iff _

/-- Each atom has a stage after which it must hold. There is no restriction on the
number of atoms at a stage if their joint real satisfiability is already known. -/
theorem compact_stages (c : R →+* ℝ) (D : ι → Atom σ R) (stage : ι → ℕ)
    (h : ∀ k : ℕ, ∃ x : σ → ℝ, ∀ j, stage j < k → (D j).Holds c x) :
    ∃ y : σ → Hyperreal, ∀ j, (D j).Holds (hyperCoeff c) y := by
  choose x hx using h
  refine ⟨point x, fun j => ((D j).holds_point_iff c x).2 ?_⟩
  exact ((eventually_gt_atTop (stage j)).mono fun k hk => hx k j hk).filter_mono
    Nat.hyperfilter_le_atTop

/-- Exact algebraic compactness for a natural-number-indexed diagram. -/
theorem compact_prefix (c : R →+* ℝ) (D : ℕ → Atom σ R)
    (h : ∀ k : ℕ, ∃ x : σ → ℝ, ∀ j < k, (D j).Holds c x) :
    ∃ y : σ → Hyperreal, ∀ j, (D j).Holds (hyperCoeff c) y :=
  compact_stages c D id h

/-- Form with arbitrary countable constraint labels, including finite or empty types. -/
theorem compact_finset [Countable ι] (c : R →+* ℝ) (D : ι → Atom σ R)
    (h : ∀ s : Finset ι, ∃ x : σ → ℝ, ∀ j ∈ s, (D j).Holds c x) :
    ∃ y : σ → Hyperreal, ∀ j, (D j).Holds (hyperCoeff c) y := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  apply compact_stages c D e
  intro k
  obtain ⟨x, hx⟩ := h ((Finset.range k).preimage e he.injOn)
  exact ⟨x, fun j hj => hx j (Finset.mem_preimage.mpr (Finset.mem_range.mpr hj))⟩

/-- A finite conjunction with real coefficients has a real realization iff it has
a hyperreal realization. The reverse implication takes one real stage on which
all the tests hold, not the standard parts of the hyperreal coordinates. -/
theorem finite_transfer (c : R →+* ℝ) (D : ι → Atom σ R) (s : Finset ι) :
    (∃ x : σ → ℝ, ∀ j ∈ s, (D j).Holds c x) ↔
      ∃ y : σ → Hyperreal, ∀ j ∈ s, (D j).Holds (hyperCoeff c) y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨point (fun _ => x), fun j hj => ((D j).holds_point_iff c _).2
      (.of_forall fun _ => hx j hj)⟩
  · rintro ⟨y, hy⟩
    choose f hf using fun i => Hyperreal.ofSeq_surjective (y i)
    let x : ℕ → σ → ℝ := fun n i => f i n
    have hxy : point x = y := funext hf
    have hall : ∀ᶠ n in hyperfilter ℕ, ∀ j ∈ s, (D j).Holds c (x n) := by
      apply (eventually_all_finset s).2
      intro j hj
      exact ((D j).holds_point_iff c x).1 (hxy.symm ▸ hy j hj)
    obtain ⟨n, hn⟩ := hall.exists
    exact ⟨x n, hn⟩

/-- The exact finite-diagram criterion, with no countability condition on coordinates. -/
theorem compact_finset_iff [Countable ι] (c : R →+* ℝ) (D : ι → Atom σ R) :
    (∀ s : Finset ι, ∃ x : σ → ℝ, ∀ j ∈ s, (D j).Holds c x) ↔
      ∃ y : σ → Hyperreal, ∀ j, (D j).Holds (hyperCoeff c) y := by
  refine ⟨compact_finset c D, ?_⟩
  rintro ⟨y, hy⟩ s
  exact (finite_transfer c D s).2 ⟨y, fun j _ => hy j⟩

/-! ### Real-closedness of the target -/

open Polynomial

/-- The real polynomial sign lemmas at the two ends rule out a rootless odd-degree polynomial. -/
private theorem real_odd_root {p : ℝ[X]} (hodd : Odd p.natDegree) : ∃ x, p.IsRoot x := by
  by_contra hn
  have hl (y : ℝ) (hy : p.IsRoot y) : y < 0 := (hn ⟨y, hy⟩).elim
  have hr (y : ℝ) (hy : p.IsRoot y) : 0 < y := (hn ⟨y, hy⟩).elim
  have hs := Int.negOnePow_odd _ (Int.odd_coe_nat _ |>.2 hodd)
  rcases le_total 0 p.leadingCoeff with h | h
  · have h₁ := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hl h
    have h₂ := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hr h
    exact h₁.asymm (by simpa [hs] using h₂)
  · have h₁ := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hl h
    have h₂ := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos hr h
    exact h₁.asymm (by simpa [hs] using h₂)

/-- Real-closedness certificate for the base field. -/
theorem real_isRealClosed : IsRealClosed ℝ :=
  IsRealClosed.of_linearOrderedField (fun h => Real.isSquare_iff.2 h) real_odd_root

/-- Real-closedness certificate for mathlib's fixed ordered hyperreal field, including
odd-degree polynomials with *hyperreal* coefficients. -/
theorem hyperreal_isRealClosed : IsRealClosed Hyperreal := by
  apply IsRealClosed.of_linearOrderedField
  · intro x hx
    obtain ⟨f, rfl⟩ := Hyperreal.ofSeq_surjective x
    refine ⟨Hyperreal.ofSeq (fun n => Real.sqrt (f n)), Germ.coe_eq.2 ?_⟩
    exact (Hyperreal.ofSeq_le_ofSeq.1 hx).mono fun n hn => (Real.mul_self_sqrt hn).symm
  · intro p hp
    -- Lift the polynomial to one of the *same degree* over the ring of real sequences.
    let F : (ℕ → ℝ) →+* Hyperreal := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
    have hsurj : Function.Surjective F := Hyperreal.ofSeq_surjective
    obtain ⟨q, hqp, hd⟩ := exists_natDegree_eq_of_mem_lifts (mem_lifts_of_surjective hsurj p)
    have hodd : Odd q.natDegree := hd ▸ hp
    have hlc : F q.leadingCoeff ≠ 0 :=
      (natDegree_map_eq_iff.mp (hqp ▸ hd.symm)).resolve_right (by rintro hz; simp [hz] at hodd)
    have hlarge : ∀ᶠ n in hyperfilter ℕ, q.leadingCoeff n ≠ 0 :=
      Ultrafilter.eventually_not.2 fun h => hlc (Germ.coe_eq.2 h)
    let e (n : ℕ) := Pi.evalRingHom (fun _ : ℕ => ℝ) n
    let r (n : ℕ) := Classical.epsilon (fun z => (q.map (e n)).IsRoot z)
    refine ⟨F r, ?_⟩
    rw [IsRoot.def, ← hqp, eval_map_apply]
    apply Germ.coe_eq.2
    filter_upwards [hlarge] with n hn
    have hd' : (q.map (e n)).natDegree = q.natDegree := natDegree_map_eq_iff.2 (.inl hn)
    have hr : (q.map (e n)).IsRoot (r n) := Classical.epsilon_spec (real_odd_root (hd' ▸ hodd))
    exact (eval_map_apply (e n) (p := q) r).symm.trans hr

end
end Erdos104.ExactCompact
