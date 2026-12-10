import Submission.Proof.Work.RealQE

/-! # Finite real quantifier blocks and sign-pattern normal form

Only the bound block must be finite. The free variables may have any index type, and all
polynomials, including those in the quantifier-free output, have coefficients in the original
ring `K`. `Formula` uses `Option` for a binder (`none` is the new variable).

With the standalone QE core, replace the first line by `import Work.RealQE`; do not import
both versions of the core. The normal-form results assert existence, not an executable QE.
-/

noncomputable section

namespace Erdos1083.RQE

open MvPolynomial Finset SignType

universe u v

variable {K σ : Type*} [CommRing K] (h : K →+* ℝ)

/-- Existentially project a whole finite block, without choosing coordinates for the caller. -/
theorem Semialgebraic.exBlock {τ : Type*} [Finite τ] {P : (τ ⊕ σ → ℝ) → Prop}
    (hP : Semialgebraic h P) : Semialgebraic h (fun x => ∃ y : τ → ℝ, P (Sum.elim y x)) := by
  induction τ using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    let j := Sum.map e.symm (id : σ → σ)
    apply (ih (hP.reindex h j)).congr h
    intro x
    have join (y : α → ℝ) : Sum.elim y x ∘ j = Sum.elim (y ∘ e.symm) x := by
      funext i; cases i <;> rfl
    change (∃ y, P (Sum.elim y x ∘ j)) ↔ _
    simp only [join]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨_, hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y ∘ e, by simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using hy⟩
  | h_empty =>
    apply (hP.reindex h (Sum.elim PEmpty.elim id)).congr h
    intro x
    have join (y : PEmpty → ℝ) : x ∘ Sum.elim PEmpty.elim id = Sum.elim y x := by
      funext i
      rcases i with i | i
      · exact i.elim
      · rfl
    exact ⟨fun hx => ⟨PEmpty.elim, (join _).symm ▸ hx⟩, fun ⟨y, hy⟩ => join y ▸ hy⟩
  | @h_option α _ ih =>
    let j : Option α ⊕ σ → Option (α ⊕ σ) := Sum.elim (Option.map Sum.inl) (some ∘ Sum.inr)
    apply (ih ((hP.reindex h j).ex h)).congr h
    intro x
    have join (y : α → ℝ) (z : ℝ) : (fun i : Option (α ⊕ σ) => i.elim z (Sum.elim y x)) ∘ j =
        Sum.elim (fun i : Option α => i.elim z y) x := by
      funext i; rcases i with (_ | i) | i <;> rfl
    change (∃ y z, P ((fun i : Option (α ⊕ σ) => i.elim z (Sum.elim y x)) ∘ j)) ↔ _
    simp only [join]
    constructor
    · rintro ⟨y, z, hz⟩; exact ⟨_, hz⟩
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ some, y none, ?_⟩
      have η : (fun i : Option α => i.elim (y none) (y ∘ some)) = y := by
        funext i; cases i <;> rfl
      rwa [η]

/-- Universal finite blocks by complementation. -/
theorem Semialgebraic.allBlock {τ : Type*} [Finite τ] {P : (τ ⊕ σ → ℝ) → Prop}
    (hP : Semialgebraic h P) : Semialgebraic h (fun x => ∀ y : τ → ℝ, P (Sum.elim y x)) := by
  classical
  apply (((hP.not h).exBlock h).not h).congr h
  simp

/-- Project a finite right summand, retaining the left summand. -/
theorem Semialgebraic.exBlockRight {τ : Type*} [Finite τ] {P : (σ ⊕ τ → ℝ) → Prop}
    (hP : Semialgebraic h P) : Semialgebraic h (fun x => ∃ y : τ → ℝ, P (Sum.elim x y)) := by
  apply ((hP.reindex h Sum.swap).exBlock h).congr h
  intro x
  apply exists_congr
  intro y
  have e : Sum.elim y x ∘ Sum.swap = Sum.elim x y := by funext i; cases i <;> rfl
  exact iff_of_eq (congrArg P e)

theorem Semialgebraic.allBlockRight {τ : Type*} [Finite τ] {P : (σ ⊕ τ → ℝ) → Prop}
    (hP : Semialgebraic h P) : Semialgebraic h (fun x => ∀ y : τ → ℝ, P (Sum.elim x y)) := by
  classical
  apply (((hP.not h).exBlockRight h).not h).congr h
  simp

/-- Basic polynomial comparisons, with no order assumption on the coefficient ring. -/
theorem Semialgebraic.poly_lt (p q : MvPolynomial σ K) :
    Semialgebraic h (fun x => eval₂ h x p < eval₂ h x q) := by
  simpa only [sign_eq_neg_one_iff, eval₂_sub, sub_neg] using Semialgebraic.atom h (p - q) (· = -1)

theorem Semialgebraic.poly_eq (p q : MvPolynomial σ K) :
    Semialgebraic h (fun x => eval₂ h x p = eval₂ h x q) := by
  simpa only [sign_eq_zero_iff, eval₂_sub, sub_eq_zero] using Semialgebraic.atom h (p - q) (· = 0)

theorem Semialgebraic.poly_le (p q : MvPolynomial σ K) :
    Semialgebraic h (fun x => eval₂ h x p ≤ eval₂ h x q) := by
  simpa only [not_lt] using (Semialgebraic.poly_lt h q p).not h

/-- Conjoin a finite family; no hypothesis is required off `s`. -/
theorem Semialgebraic.finset_all {ι : Type*} (s : Finset ι) {P : ι → (σ → ℝ) → Prop}
    (hP : ∀ i ∈ s, Semialgebraic h (P i)) : Semialgebraic h (fun x => ∀ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert i s hi ih =>
    have H := (hP i (mem_insert_self ..)).and h (ih fun j hj => hP j (mem_insert_of_mem hj))
    exact H.congr h (fun x => by simp)

theorem Semialgebraic.finset_ex {ι : Type*} (s : Finset ι) {P : ι → (σ → ℝ) → Prop}
    (hP : ∀ i ∈ s, Semialgebraic h (P i)) : Semialgebraic h (fun x => ∃ i ∈ s, P i x) := by
  classical
  apply ((Semialgebraic.finset_all h s (fun i hi => (hP i hi).not h)).not h).congr h
  simp

theorem Semialgebraic.finite_all {ι : Type*} [Finite ι] {P : ι → (σ → ℝ) → Prop}
    (hP : ∀ i, Semialgebraic h (P i)) : Semialgebraic h (fun x => ∀ i, P i x) := by
  let _ := Fintype.ofFinite ι
  simpa using Semialgebraic.finset_all h univ (fun i _ => hP i)

theorem Semialgebraic.finite_ex {ι : Type*} [Finite ι] {P : ι → (σ → ℝ) → Prop}
    (hP : ∀ i, Semialgebraic h (P i)) : Semialgebraic h (fun x => ∃ i, P i x) := by
  let _ := Fintype.ofFinite ι
  simpa using Semialgebraic.finset_ex h univ (fun i _ => hP i)

/-- The finite vector of polynomial signs at a point. -/
def signPattern (T : Finset (MvPolynomial σ K)) (x : σ → ℝ) : T → SignType :=
  fun p => sign (eval₂ h x p.val)

theorem matches_iff_signPattern_eq {T : Finset (MvPolynomial σ K)} {x y : σ → ℝ} :
    Matches h T x y ↔ signPattern h T x = signPattern h T y :=
  ⟨fun H => funext fun p => H p p.property, fun H p hp => congrFun H ⟨p, hp⟩⟩

/-- An invariant sign dictionary is exactly a finite truth table of accepted patterns. -/
theorem semialgebraic_iff_signPatterns {P : (σ → ℝ) → Prop} : Semialgebraic h P ↔
    ∃ (T : Finset (MvPolynomial σ K)) (A : Finset (T → SignType)),
      ∀ x, P x ↔ signPattern h T x ∈ A := by
  classical
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, univ.filter (fun s => ∃ a, P a ∧ signPattern h T a = s), fun x => ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨a, ha, e⟩ => (hT a x ((matches_iff_signPattern_eq h).2 e)).1 ha⟩
  · rintro ⟨T, A, H⟩
    refine ⟨T, fun x y hxy => ?_⟩
    rw [H x, H y, (matches_iff_signPattern_eq h).1 hxy]

/-- Finite first-order syntax over `K`, indexed by the type of free variable names. -/
inductive Formula (K : Type u) [CommRing K] : Type v → Type (max u (v + 1)) where
  | lt {σ : Type v} (p q : MvPolynomial σ K) : Formula K σ
  | eq {σ : Type v} (p q : MvPolynomial σ K) : Formula K σ
  | or {σ : Type v} : Formula K σ → Formula K σ → Formula K σ
  | not {σ : Type v} : Formula K σ → Formula K σ
  | ex {σ : Type v} : Formula K (Option σ) → Formula K σ

namespace Formula

/-- Evaluate a formula using the fixed interpretation of its coefficients. -/
def Realize {σ : Type v} : Formula K σ → (σ → ℝ) → Prop
  | .lt p q, x => eval₂ h x p < eval₂ h x q
  | .eq p q, x => eval₂ h x p = eval₂ h x q
  | .or φ ψ, x => Realize φ x ∨ Realize ψ x
  | .not φ, x => ¬ Realize φ x
  | .ex φ, x => ∃ z : ℝ, Realize φ (fun i => i.elim z x)

/-- Every formula admits a finite polynomial sign dictionary. -/
theorem semialgebraic (φ : Formula K σ) : Semialgebraic h (φ.Realize h) := by
  induction φ with
  | lt p q => exact Semialgebraic.poly_lt h p q
  | eq p q => exact Semialgebraic.poly_eq h p q
  | or _ _ ih₁ ih₂ => exact ih₁.or h ih₂
  | not _ ih => exact ih.not h
  | ex _ ih => exact ih.ex h

/-- A syntactic check that no existential constructor occurs. -/
def IsQF {σ : Type v} : Formula K σ → Prop
  | .lt .. | .eq .. => True
  | .or φ ψ => φ.IsQF ∧ ψ.IsQF
  | .not φ => φ.IsQF
  | .ex _ => False

/-- Finite disjunction; the empty disjunction is `0 < 0`. -/
def anyOf {ι : Type*} (s : Finset ι) (f : ι → Formula K σ) : Formula K σ :=
  s.toList.foldr (fun i φ => (f i).or φ) (.lt 0 0)

@[simp] theorem realize_anyOf {ι : Type*} (s : Finset ι) (f : ι → Formula K σ) (x : σ → ℝ) :
    (anyOf s f).Realize h x ↔ ∃ i ∈ s, (f i).Realize h x := by
  have L (l : List ι) : (l.foldr (fun i φ => (f i).or φ) (.lt 0 0)).Realize h x ↔
      ∃ i ∈ l, (f i).Realize h x := by
    induction l with
    | nil => simp [Realize]
    | cons i l ih => simp [Realize, ih]
  simpa only [anyOf, mem_toList] using L s.toList

theorem isQF_anyOf {ι : Type*} (s : Finset ι) (f : ι → Formula K σ)
    (hf : ∀ i ∈ s, (f i).IsQF) : (anyOf s f).IsQF := by
  have L (l : List ι) (hl : ∀ i ∈ l, (f i).IsQF) :
      (l.foldr (fun i φ => (f i).or φ) (.lt 0 0)).IsQF := by
    induction l with
    | nil => trivial
    | cons i l ih => exact ⟨hl i (by simp), ih fun j hj => hl j (List.mem_cons_of_mem _ hj)⟩
  exact L s.toList (fun i hi => hf i (mem_toList.1 hi))

/-- Bounded conjunction, including the empty conjunction. -/
def allOf {ι : Type*} (s : Finset ι) (f : ι → Formula K σ) : Formula K σ :=
  (anyOf s (fun i => (f i).not)).not

@[simp] theorem realize_allOf {ι : Type*} (s : Finset ι) (f : ι → Formula K σ) (x : σ → ℝ) :
    (allOf s f).Realize h x ↔ ∀ i ∈ s, (f i).Realize h x := by
  classical
  simp [allOf, Realize]

theorem isQF_allOf {ι : Type*} (s : Finset ι) (f : ι → Formula K σ)
    (hf : ∀ i ∈ s, (f i).IsQF) : (allOf s f).IsQF :=
  isQF_anyOf s (fun i => (f i).not) hf

/-- A sign test written using only `<` or `=`. -/
def guard (p : MvPolynomial σ K) : SignType → Formula K σ
  | .zero => .eq p 0
  | .neg => .lt p 0
  | .pos => .lt 0 p

@[simp] theorem realize_guard (p : MvPolynomial σ K) (s : SignType) (x : σ → ℝ) :
    (guard p s).Realize h x ↔ sign (eval₂ h x p) = s := by
  cases s <;> simp [guard, Realize, sign_eq_zero_iff, sign_eq_neg_one_iff, sign_eq_one_iff]

@[simp] theorem isQF_guard (p : MvPolynomial σ K) (s : SignType) : (guard p s).IsQF := by
  cases s <;> trivial

/-- Disjunctive normal form: one conjunction of sign guards per accepted row. -/
def ofPatterns (T : Finset (MvPolynomial σ K)) (A : Finset (T → SignType)) : Formula K σ :=
  anyOf A fun s => allOf T.attach fun p => guard p.val (s p)

@[simp] theorem realize_ofPatterns (T : Finset (MvPolynomial σ K)) (A : Finset (T → SignType))
    (x : σ → ℝ) : (ofPatterns T A).Realize h x ↔ signPattern h T x ∈ A := by
  simp only [ofPatterns, realize_anyOf, realize_allOf, realize_guard, mem_attach, forall_const]
  constructor
  · rintro ⟨s, hs, H⟩
    rwa [show signPattern h T x = s from funext H]
  · exact fun hx => ⟨_, hx, fun _ => rfl⟩

theorem isQF_ofPatterns (T : Finset (MvPolynomial σ K)) (A : Finset (T → SignType)) :
    (ofPatterns T A).IsQF :=
  isQF_anyOf A _ fun s _ => isQF_allOf T.attach _ fun p _ => isQF_guard p.val (s p)

end Formula

/-- Semantic semialgebraicity is equivalent to definability even by quantifier-free syntax. -/
theorem semialgebraic_iff_qfFormula {P : (σ → ℝ) → Prop} : Semialgebraic h P ↔
    ∃ φ : Formula K σ, φ.IsQF ∧ ∀ x, P x ↔ φ.Realize h x := by
  constructor
  · intro hP
    obtain ⟨T, A, H⟩ := (semialgebraic_iff_signPatterns h).1 hP
    exact ⟨_, Formula.isQF_ofPatterns T A, fun x => (H x).trans (Formula.realize_ofPatterns h T A x).symm⟩
  · rintro ⟨φ, _, H⟩
    exact (φ.semialgebraic h).congr h fun x => (H x).symm

/-- Semantic quantifier elimination for finite formulas, without any new coefficient parameters. -/
theorem Formula.eliminate (φ : Formula K σ) :
    ∃ ψ : Formula K σ, ψ.IsQF ∧ ∀ x, φ.Realize h x ↔ ψ.Realize h x :=
  (semialgebraic_iff_qfFormula h).1 (φ.semialgebraic h)

end Erdos1083.RQE
