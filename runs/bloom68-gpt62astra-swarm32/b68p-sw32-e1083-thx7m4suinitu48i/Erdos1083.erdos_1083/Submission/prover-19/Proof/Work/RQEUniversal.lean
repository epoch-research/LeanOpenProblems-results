import Submission.Proof.Work.RQEBlock
import Submission.Proof.Work.RQEDependence

/-! # One integer family for all real sets of a bounded sign format

`Slots σ B` has coefficient slots for `B` polynomials and one gate for each of their
joint sign patterns. Neither the slots nor `universal σ B` depend on a coefficient ring.
The active tuples are real, even when the code is taken over a much smaller ring.

* `hasFormat_iff_exists_code` is the exact parametrization, including format zero.
* `Semialgebraic.uniform_operatorFormat` takes a single integer-semialgebraic output family
  to a bound preceding the choice of ring, input dictionary and truth table.
* `SetFormula.uniform_format` applies this to first-order operators with input-set tests.

The output bounds are existence results for a fixed operator, not an effective estimate
uniform in an unrestricted choice of operator.
-/

noncomputable section

namespace Erdos1083.RQE

open MvPolynomial Finset SignType

universe u v t w

variable {σ τ ι K : Type*} [CommRing K]

/-- Bounds both the number and the total degrees of the tests, not the size of a formula. -/
abbrev HasFormat (h : K →+* ℝ) (S : Set (σ → ℝ)) (B : ℕ) : Prop :=
  ∃ T, IsBoundedDictionary h S B T

/-- The finite exponent box trimmed to *total* degree `≤ B`. In particular it contains
`0` even for `B = 0` or empty `σ`. -/
def exponents (σ : Type*) [Finite σ] (B : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le B).toFinset

@[simp] theorem mem_exponents [Finite σ] {B : ℕ} {d : σ →₀ ℕ} :
    d ∈ exponents σ B ↔ d.degree ≤ B := Set.Finite.mem_toFinset _

/-- Left: the coefficient of monomial `d` in row `i`. Right: a truth-table gate.
The sum, product, finset subtype and finite function space give this type a `Fintype`. -/
abbrev Slots (σ : Type*) [Finite σ] (B : ℕ) :=
  (Fin B × ↥(exponents σ B)) ⊕ (Fin B → SignType)

/-- Number of coefficient slots plus number of independent gate bits. -/
theorem card_slots (σ : Type*) [Finite σ] (B : ℕ) :
    Fintype.card (Slots σ B) = B * (exponents σ B).card + 3 ^ B := by
  simp [Slots, show Fintype.card SignType = 3 by decide]

/-- Row `i` as a single integer polynomial in both parameter and active variables. -/
def universalTest (σ : Type*) [Finite σ] (B : ℕ) (i : Fin B) :
    MvPolynomial (Slots σ B ⊕ σ) ℤ :=
  ∑ d : exponents σ B, X (.inl (.inl (i, d))) * rename Sum.inr (monomial d.val (1 : ℤ))

/-- Select the sign vector of the row evaluations and read its gate (`1` means true). -/
def universal (σ : Type*) [Finite σ] (B : ℕ) (v : Slots σ B ⊕ σ → ℝ) : Prop :=
  ∃ s : Fin B → SignType, v (.inl (.inr s)) = 1 ∧
    ∀ i, sign (eval₂ (Int.castRingHom ℝ) v (universalTest σ B i)) = s i

theorem semialgebraic_universal (σ : Type*) [Finite σ] (B : ℕ) :
    Semialgebraic (Int.castRingHom ℝ) (universal σ B) := by
  apply Semialgebraic.finite_ex
  intro s
  apply Semialgebraic.and
  · simpa only [eval₂_X, eval₂_one] using Semialgebraic.poly_eq (Int.castRingHom ℝ)
      (X (.inl (.inr s)) : MvPolynomial (Slots σ B ⊕ σ) ℤ) 1
  · exact Semialgebraic.finite_all _ fun i => Semialgebraic.atom _ (universalTest σ B i) (· = s i)

section Coding

variable [Finite σ] {B : ℕ}

/-- The row polynomial over the ring containing the code. -/
def rowPolynomial (a : Slots σ B → K) (i : Fin B) : MvPolynomial σ K :=
  ∑ d : exponents σ B, monomial d.val (a (.inl (i, d)))

theorem totalDegree_rowPolynomial_le (a : Slots σ B → K) (i : Fin B) :
    (rowPolynomial a i).totalDegree ≤ B :=
  totalDegree_finsetSum_le fun d _ => (totalDegree_monomial_le _ _).trans (mem_exponents.mp d.property)

theorem eval₂_universalTest (h : K →+* ℝ) (a : Slots σ B → K) (x : σ → ℝ) (i : Fin B) :
    eval₂ (Int.castRingHom ℝ) (Sum.elim (h ∘ a) x) (universalTest σ B i) =
      eval₂ h x (rowPolynomial a i) := by
  simp [universalTest, rowPolynomial, eval₂_rename, Function.comp_def]

/-- This rule applies to *every* code, not only to the 0/1-gated codes constructed below. -/
theorem mem_fiber_universal (h : K →+* ℝ) (a : Slots σ B → K) (x : σ → ℝ) :
    x ∈ fiberSet (universal σ B) (h ∘ a) ↔
      h (a (.inr (fun i => sign (eval₂ h x (rowPolynomial a i))))) = 1 := by
  change (∃ s, h (a (.inr s)) = 1 ∧ ∀ i, _ = s i) ↔ _
  simp only [eval₂_universalTest]
  constructor
  · rintro ⟨s, hs, he⟩
    rwa [show (fun i => sign (eval₂ h x (rowPolynomial a i))) = s from funext he]
  · exact fun hs => ⟨_, hs, fun _ => rfl⟩

private theorem sum_coeff_exponents (p : MvPolynomial σ K) (hp : p.totalDegree ≤ B) :
    (∑ d : exponents σ B, monomial d.val (coeff d.val p)) = p := by
  classical
  rw [sum_coe_sort (exponents σ B) (fun d => monomial d (coeff d p))]
  refine (sum_subset (s₁ := p.support) ?_ ?_).symm.trans p.as_sum.symm
  · exact fun d hd => mem_exponents.mpr ((le_totalDegree hd).trans hp)
  · intro d _ hd
    simp [notMem_support_iff.mp hd]

omit [Finite σ] in
/-- Enumerate the dictionary and fill unused rows with the zero polynomial. No inhabitant
of the dictionary (or of `Fin B`) is required. -/
private theorem exists_rows {T : Finset (MvPolynomial σ K)} (hc : T.card ≤ B)
    (hd : ∀ p ∈ T, p.totalDegree ≤ B) :
    ∃ q : Fin B → MvPolynomial σ K, (∀ i, (q i).totalDegree ≤ B) ∧ ∀ p ∈ T, ∃ i, q i = p := by
  classical
  let q (i : Fin B) : MvPolynomial σ K :=
    if hi : i.val < T.card then (T.equivFin.symm ⟨i.val, hi⟩).val else 0
  refine ⟨q, fun i => ?_, fun p hp => ?_⟩
  · dsimp [q]
    split
    · exact hd _ (Subtype.property _)
    · simp
  · let j := T.equivFin ⟨p, hp⟩
    exact ⟨j.castLE hc, by simp [q, j]⟩

/-- Code an arbitrary controlled set over the original ring. Gate values only use `0,1`;
the decision to open a gate uses witnesses in the **real** set `S`. -/
theorem IsBoundedDictionary.exists_code {h : K →+* ℝ} {S : Set (σ → ℝ)}
    {T : Finset (MvPolynomial σ K)} (H : IsBoundedDictionary h S B T) :
    ∃ a : Slots σ B → K, fiberSet (universal σ B) (h ∘ a) = S := by
  classical
  obtain ⟨q, hdeg, hcover⟩ := exists_rows H.card_le H.degree_le
  let pattern (x : σ → ℝ) (i : Fin B) := sign (eval₂ h x (q i))
  let accepted (s : Fin B → SignType) := ∃ y ∈ S, pattern y = s
  have truth (x) : accepted (pattern x) ↔ x ∈ S := by
    constructor
    · rintro ⟨y, hy, e⟩
      apply (H.controls y x ?_).mp hy
      intro p hp
      obtain ⟨i, rfl⟩ := hcover p hp
      exact congrFun e i
    · exact fun hx => ⟨x, hx, rfl⟩
  let a : Slots σ B → K := Sum.elim (fun t => coeff t.2.val (q t.1))
    (fun s => if accepted s then 1 else 0)
  have row (i) : rowPolynomial a i = q i := sum_coeff_exponents (q i) (hdeg i)
  refine ⟨a, ?_⟩
  ext x
  simp only [mem_fiber_universal, row]
  change h (if accepted (pattern x) then 1 else 0) = 1 ↔ x ∈ S
  rw [truth]
  split <;> simp_all

/-- Every code indeed has the indicated format, even for arbitrary gate values in `K`. -/
theorem hasFormat_fiber_universal (h : K →+* ℝ) (a : Slots σ B → K) :
    HasFormat h (fiberSet (universal σ B) (h ∘ a)) B := by
  classical
  refine ⟨univ.image (rowPolynomial a), ⟨?_, ?_, ?_⟩⟩
  · simpa using (card_image_le (f := rowPolynomial a) (s := univ))
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact totalDegree_rowPolynomial_le a i
  · intro x y hxy
    rw [mem_fiber_universal, mem_fiber_universal]
    have e := funext fun i => hxy _ (mem_image_of_mem (rowPolynomial a) (mem_univ i))
    rw [e]

/-- Exact parametrization; this includes both constant predicates in format zero. -/
theorem hasFormat_iff_exists_code (h : K →+* ℝ) (S : Set (σ → ℝ)) (B : ℕ) :
    HasFormat h S B ↔ ∃ a : Slots σ B → K, fiberSet (universal σ B) (h ∘ a) = S := by
  constructor
  · rintro ⟨T, H⟩
    exact H.exists_code
  · rintro ⟨a, rfl⟩
    exact hasFormat_fiber_universal h a

end Coding

/-- Apply a set operator fiber by fiber, retaining the parameters as free real variables. -/
def operatorFamily (P : (ι ⊕ σ → ℝ) → Prop) (F : Set (σ → ℝ) → Set (τ → ℝ))
    (v : ι ⊕ τ → ℝ) : Prop := v ∘ Sum.inr ∈ F (fiberSet P (v ∘ Sum.inl))

@[simp] theorem fiberSet_operatorFamily (P : (ι ⊕ σ → ℝ) → Prop)
    (F : Set (σ → ℝ) → Set (τ → ℝ)) (a : ι → ℝ) :
    fiberSet (operatorFamily P F) a = F (fiberSet P a) := rfl

section Operators

variable [Finite σ] {B : ℕ} {F : Set (σ → ℝ) → Set (τ → ℝ)}

/-- The hypothesis is on **one integer family**, not a separate definability assertion for
each input. For this fixed operator and input format, choose `O` before `K`, `h` or `S`.
Both bounds in the output dictionary are `O`; its coefficients are in `K`. -/
theorem Semialgebraic.uniform_operatorFormat
    (hF : Semialgebraic (Int.castRingHom ℝ) (operatorFamily (universal σ B) F)) :
    ∃ O : ℕ, ∀ (K : Type w) [CommRing K] (h : K →+* ℝ) (S : Set (σ → ℝ)),
      HasFormat h S B → HasFormat h (F S) O := by
  obtain ⟨O, hO⟩ := hF.uniform_fiberDictionary (Int.castRingHom ℝ)
  refine ⟨O, fun K _ h S hS => ?_⟩
  obtain ⟨a, ha⟩ := (hasFormat_iff_exists_code h S B).mp hS
  simpa only [fiberSet_operatorFamily, ha] using
    hO K (Int.castRingHom K) h (RingHom.ext_int ..) a

/-- One degree bound for a nonzero relation on each entire empty-interior output. -/
theorem Semialgebraic.uniform_operatorRelation
    (hF : Semialgebraic (Int.castRingHom ℝ) (operatorFamily (universal σ B) F)) :
    ∃ D : ℕ, ∀ (K : Type w) [CommRing K] (h : K →+* ℝ) (S : Set (σ → ℝ)),
      HasFormat h S B → interior (F S) = ∅ → HasPolynomialRelation h (F S) D := by
  obtain ⟨O, hO⟩ := hF.uniform_operatorFormat
  refine ⟨O * O, fun K _ h S hS hi => ?_⟩
  obtain ⟨T, hT⟩ := hO K h S hS
  exact hT.relation_of_emptyInterior hi

/-- One quantifier-free output formula, even before choosing the code of the input. -/
theorem Semialgebraic.uniform_operatorQF
    (hF : Semialgebraic (Int.castRingHom ℝ) (operatorFamily (universal σ B) F)) :
    ∃ ψ : Formula ℤ (Slots σ B ⊕ τ), ψ.IsQF ∧
      ∀ (K : Type w) [CommRing K] (h : K →+* ℝ) (S : Set (σ → ℝ)), HasFormat h S B →
        ∃ a : Slots σ B → K, fiberSet (universal σ B) (h ∘ a) = S ∧
          ∀ y, y ∈ F S ↔ ψ.Realize (Int.castRingHom ℝ) (Sum.elim (h ∘ a) y) := by
  obtain ⟨ψ, hψ, he⟩ := (semialgebraic_iff_qfFormula _).mp hF
  refine ⟨ψ, hψ, fun K _ h S hS => ?_⟩
  obtain ⟨a, rfl⟩ := (hasFormat_iff_exists_code h S B).mp hS
  exact ⟨a, rfl, fun y => he (Sum.elim (h ∘ a) y)⟩

end Operators

/- Operators written with a test for the input set.

An input-set atom may be applied to any tuple of polynomial terms. Ordered-ring tests,
Boolean operations and real quantification can be interleaved with these atoms. -/

/-- First-order ordered-ring syntax with one additional `σ`-ary input-set predicate. -/
inductive SetFormula (K : Type u) [CommRing K] (σ : Type v) : Type t → Type (max u v (t + 1)) where
  | ring {τ : Type t} (φ : Formula K τ) : SetFormula K σ τ
  | mem {τ : Type t} (p : σ → MvPolynomial τ K) : SetFormula K σ τ
  | or {τ : Type t} : SetFormula K σ τ → SetFormula K σ τ → SetFormula K σ τ
  | not {τ : Type t} : SetFormula K σ τ → SetFormula K σ τ
  | ex {τ : Type t} : SetFormula K σ (Option τ) → SetFormula K σ τ

namespace SetFormula

/-- Interpretation as an operator on real sets; the quantifiers range over all reals. -/
def applySet (h : K →+* ℝ) {τ : Type t} : SetFormula K σ τ → Set (σ → ℝ) → Set (τ → ℝ)
  | .ring φ, _ => {x | φ.Realize h x}
  | .mem p, S => {x | (fun i => eval₂ h x (p i)) ∈ S}
  | .or φ ψ, S => φ.applySet h S ∪ ψ.applySet h S
  | .not φ, S => (φ.applySet h S)ᶜ
  | .ex φ, S => {x | ∃ z : ℝ, (fun i => i.elim z x) ∈ φ.applySet h S}

/-- Compile while the parameters of the input family are still free. -/
theorem semialgebraic_operatorFamily (h : K →+* ℝ) {P : (ι ⊕ σ → ℝ) → Prop}
    (hP : Semialgebraic h P) (φ : SetFormula K σ τ) :
    Semialgebraic h (operatorFamily P (φ.applySet h)) := by
  induction φ with
  | ring ψ => exact (ψ.semialgebraic h).reindex h Sum.inr
  | @mem τ p =>
    let q : ι ⊕ σ → MvPolynomial (ι ⊕ τ) K := Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (p i))
    apply (hP.polyMap h q).congr h
    intro v
    apply iff_of_eq (congrArg P ?_)
    funext j
    cases j <;> simp [q, eval₂_rename]
  | or _ _ ih₁ ih₂ => exact ih₁.or h ih₂
  | not _ ih => exact ih.not h
  | @ex τ ψ ih =>
    let j : ι ⊕ Option τ → Option (ι ⊕ τ) := Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
    apply ((ih.reindex h j).ex h).congr h
    intro v
    apply exists_congr
    intro z
    let vz : Option (ι ⊕ τ) → ℝ := fun i => i.elim z v
    have e : (vz ∘ j) ∘ Sum.inr = fun i : Option τ => i.elim z (v ∘ Sum.inr) := by
      funext i; cases i <;> rfl
    change (vz ∘ j) ∘ Sum.inr ∈ ψ.applySet h (fiberSet P (v ∘ Sum.inl)) ↔ _
    rw [e]

/-- Eliminate real quantifiers and the set predicate over the original coefficient ring. -/
theorem eliminate (h : K →+* ℝ) (φ : SetFormula K σ τ) {S : Set (σ → ℝ)}
    (hS : Semialgebraic h (· ∈ S)) :
    ∃ ψ : Formula K τ, ψ.IsQF ∧ ∀ y, y ∈ φ.applySet h S ↔ ψ.Realize h y := by
  apply (semialgebraic_iff_qfFormula h).mp
  have hP := hS.reindex h (Sum.inr : σ → Empty ⊕ σ)
  exact (φ.semialgebraic_operatorFamily h hP).reindex h (Sum.elim Empty.elim id)

/-- For fixed integer syntax the operator-format theorem has no definability premise. -/
theorem uniform_format [Finite σ] (φ : SetFormula ℤ σ τ) (B : ℕ) :
    ∃ O : ℕ, ∀ (K : Type w) [CommRing K] (h : K →+* ℝ) (S : Set (σ → ℝ)),
      HasFormat h S B → HasFormat h (φ.applySet (Int.castRingHom ℝ) S) O :=
  (φ.semialgebraic_operatorFamily _ (semialgebraic_universal σ B)).uniform_operatorFormat

end SetFormula

end Erdos1083.RQE
