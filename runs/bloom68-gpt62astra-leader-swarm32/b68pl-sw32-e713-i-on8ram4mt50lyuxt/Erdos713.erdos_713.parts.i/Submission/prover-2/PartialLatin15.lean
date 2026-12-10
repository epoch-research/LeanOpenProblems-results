import Mathlib

namespace Erdos713.PartialLatin

/-- A ternary relation, functional in each of the three arguments once
values of the remaining two have been fixed. The three ambient types may
be different (row, column, and symbol pencils in a chart). -/
structure Chart (I X S : Type*) where
  E : I → X → S → Prop
  sym_unique : ∀ {i x a b}, E i x a → E i x b → a = b
  col_unique : ∀ {i x y a}, E i x a → E i y a → x = y
  row_unique : ∀ {i j x a}, E i x a → E j x a → i = j

variable {I X S Y : Type*}

/-- The two opposite corners carry a common symbol in each direction. -/
def Square (P : Chart I X S) (i j : I) (x : X) : Prop :=
  ∃ y a b, P.E i x a ∧ P.E j y a ∧ P.E i y b ∧ P.E j x b

/-- Number of (ordered) successful intercalate tests; in particular we
permit degenerate intercalates. A lower bound using only nondegenerate
ones is also a lower bound for this quantity. -/
noncomputable def successes (P : Chart I X S) :=
  Nat.card {u : I × I × X // Square P u.1 u.2.1 u.2.2}

/-- Unary mismatch count for maps on a finite input type. -/
noncomputable def faults {A B : Type*} (f g : A → B) :=
  Nat.card {a : A // f a ≠ g a}

/-- Simultaneously pad three chart pencils, renaming their labels by
injections, and leaving additional labels entirely unsupported. -/
def pad (P : Chart I X S) (e : I ↪ Y) (f : X ↪ Y) (g : S ↪ Y) : Chart Y Y Y where
  E i x a := ∃ i₀ x₀ a₀, e i₀ = i ∧ f x₀ = x ∧ g a₀ = a ∧ P.E i₀ x₀ a₀
  sym_unique := by
    rintro _ _ _ _ ⟨i,x,a,rfl,rfl,rfl,ha⟩ ⟨j,y,b,hj,hy,rfl,hb⟩
    have := e.injective hj; subst j; have := f.injective hy; subst y
    exact congrArg g (P.sym_unique ha hb)
  col_unique := by
    rintro _ _ _ _ ⟨i,x,a,rfl,rfl,rfl,ha⟩ ⟨j,y,b,hj,rfl,hb,h'y⟩
    have := e.injective hj; subst j; have := g.injective hb; subst b
    exact congrArg f (P.col_unique ha h'y)
  row_unique := by
    rintro _ _ _ _ ⟨i,x,a,rfl,rfl,rfl,ha⟩ ⟨j,y,b,rfl,hy,hb,h'j⟩
    have := f.injective hy; subst y; have := g.injective hb; subst b
    exact congrArg e (P.row_unique ha h'j)

theorem pad_of_cell (P : Chart I X S) (e : I ↪ Y) (f : X ↪ Y) (g : S ↪ Y)
    {i x a} (h : P.E i x a) : (pad P e f g).E (e i) (f x) (g a) :=
  ⟨_,_,_,rfl,rfl,rfl,h⟩

theorem square_pad_of_square (P : Chart I X S) (e : I ↪ Y) (f : X ↪ Y) (g : S ↪ Y)
    {i j x} (h : Square P i j x) : Square (pad P e f g) (e i) (e j) (f x) := by
  obtain ⟨y,a,b,h1,h2,h3,h4⟩ := h
  exact ⟨_,_,_,pad_of_cell P e f g h1, pad_of_cell P e f g h2,
    pad_of_cell P e f g h3, pad_of_cell P e f g h4⟩

theorem successes_pad_le [Finite Y] (P : Chart I X S) (e : I ↪ Y) (f : X ↪ Y) (g : S ↪ Y) :
    successes P ≤ successes (pad P e f g) := by
  apply Nat.card_le_card_of_injective (fun u ↦ ⟨(e u.1.1,e u.1.2.1,f u.1.2.2),
      square_pad_of_square P e f g u.2⟩)
  rintro ⟨⟨i,j,x⟩,hi⟩ ⟨⟨i',j',x'⟩,hi'⟩ h
  simpa using (congrArg Subtype.val h)

/-- Every partial bijection on a finite set agrees with a permutation. -/
private theorem complete_bijection [Finite X] (P : X → X → Prop)
    (hp : ∀ {x a b}, P x a → P x b → a = b)
    (hq : ∀ {x y a}, P x a → P y a → x = y) :
    ∃ σ : Equiv.Perm X, ∀ {x a}, P x a → σ x = a := by
  classical
  let A := {u : X × X // P u.1 u.2}
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun u : A ↦ u.1.1)
      (fun u : A ↦ u.1.2) (by
        rintro ⟨⟨x,a⟩,ha⟩ ⟨⟨y,b⟩,hb⟩ h; change x = y at h; subst y
        exact Subtype.ext (Prod.ext rfl (hp ha hb))) (by
        rintro ⟨⟨x,a⟩,ha⟩ ⟨⟨y,b⟩,hb⟩ h; change a = b at h; subst b
        exact Subtype.ext (Prod.ext (hq ha hb) rfl))
  exact ⟨σ, fun {x a} h ↦ hσ ⟨(x,a),h⟩⟩

/-- Simultaneous completions of all rows and all columns, agreeing on
all of the cells where the original partial chart prescribes values
(and potentially elsewhere). -/
theorem completions [Finite X] (P : Chart X X X) :
    ∃ R C : X → Equiv.Perm X,
      (∀ {i x s}, P.E i x s → R i x = s) ∧ (∀ {i x s}, P.E i x s → C x i = s) := by
  classical
  have rows (i) := complete_bijection (P.E i) (fun h h' ↦ P.sym_unique h h')
     (fun h h' ↦ P.col_unique h h')
  have cols (x) := complete_bijection (fun i s ↦ P.E i x s) (fun h h' ↦ P.sym_unique h h')
     (fun h h' ↦ P.row_unique h h')
  choose R hR using rows
  choose C hC using cols
  exact ⟨R,C,fun h ↦ hR _ h,fun h ↦ hC _ h⟩

/-- A valid intercalate imposes an exact square law even after filling
the previously undefined cells in each row. -/
theorem square_law {P : Chart X X X} {R : X → Equiv.Perm X}
    (hR : ∀ {i x s}, P.E i x s → R i x = s) {i j x} (h : Square P i j x) :
    (((R i)⁻¹ * R j) ^ 2) x = x := by
  obtain ⟨y,a,b,h1,h2,h3,h4⟩ := h
  have hy : ((R i)⁻¹ * R j) x = y := by
    change (R i).symm (R j x) = y
    rw [hR h4, ← hR h3, Equiv.symm_apply_apply]
  have hx : ((R i)⁻¹ * R j) y = x := by
    change (R i).symm (R j y) = x
    rw [hR h2, ← hR h1, Equiv.symm_apply_apply]
  simpa [pow_two, Equiv.Perm.mul_apply,hy] using hx

private theorem add_compl [Fintype X] (p : X → Prop) :
    Nat.card {x // p x} + Nat.card {x // ¬p x} = Nat.card X := by
  classical
  have h := Fintype.card_le_of_injective (fun x : {x // p x} ↦ x.1) Subtype.val_injective
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  omega

/-- A chart with `S` intercalates requires at most `(N³−S)/N` arbitrary
column repairs and at most `N³−S` square-law failures. Both estimates
refer to exactly the same completed row family. `hN` is not required. -/
theorem complete_with_budget [Fintype X] (P : Chart X X X) :
    ∃ R C : X → Equiv.Perm X,
      (∀ {i x s}, P.E i x s → R i x = s) ∧ (∀ {i x s}, P.E i x s → C x i = s) ∧
      (faults (fun u : X × X ↦ R u.1 u.2) (fun u ↦ C u.2 u.1) * Nat.card X +
        successes P ≤ (Nat.card X)^3) ∧
      (faults (fun u : X × X × X ↦ ((((R u.1)⁻¹ * R u.2.1)^2) u.2.2))
        (fun u ↦ u.2.2) + successes P ≤ (Nat.card X)^3) := by
  classical
  obtain ⟨R,C,hR,hC⟩ := completions P
  refine ⟨R,C,hR,hC,?_,?_⟩
  · let B := {p : X × X // R p.1 p.2 ≠ C p.2 p.1}
    let F := {u : X × X × X // ¬Square P u.1 u.2.1 u.2.2}
    let lift : B × X → F := fun ⟨p,j⟩ ↦ ⟨(p.1.1,j,p.1.2),fun h ↦ by
      obtain ⟨_,_,_,h1,_,_,_⟩ := h
      exact p.2 ((hR h1).trans (hC h1).symm)⟩
    have L := Nat.card_le_card_of_injective lift (by
      rintro ⟨⟨⟨i,x⟩,h₁⟩,j⟩ ⟨⟨⟨i',x'⟩,h₂⟩,j'⟩ h
      have he := congrArg Subtype.val h
      simp_all [lift])
    have h := add_compl (fun u : X × X × X ↦ Square P u.1 u.2.1 u.2.2)
    rw [Nat.card_prod] at L; simp only [Nat.card_prod] at h
    dsimp [faults,successes]; dsimp [B,F] at L
    linarith only [L,h, (show Nat.card X * (Nat.card X * Nat.card X) = Nat.card X ^ 3 by ring)]
  · have L := Nat.card_le_card_of_injective (α := {u : X × X × X //
        (((R u.1)⁻¹ * R u.2.1)^2) u.2.2 ≠ u.2.2}) (β := {u : X × X × X //
        ¬Square P u.1 u.2.1 u.2.2})
        (fun t ↦ ⟨t.1, fun h ↦ t.2 (square_law hR h)⟩)
        (fun _ _ h ↦ Subtype.ext (congrArg (fun v : {u : X × X × X // ¬Square P u.1 u.2.1 u.2.2} ↦ v.1) h))
    have h := add_compl (fun u : X × X × X ↦ Square P u.1 u.2.1 u.2.2)
    simp only [Nat.card_prod] at h; dsimp [faults,successes]
    linarith only [L,h,(show Nat.card X * (Nat.card X * Nat.card X) = Nat.card X ^ 3 by ring)]


open scoped BigOperators

/-- Unnormalized Hamming distance as a sum of failure indicators. -/
theorem faults_eq_sum {A B : Type*} [Fintype A] [DecidableEq B] (f g : A → B) :
    faults f g = ∑ a, if f a ≠ g a then 1 else 0 := by
  classical
  simp only [faults,Nat.card_eq_fintype_card,Fintype.card_subtype, Finset.card_filter]

/-- Fubini for mismatch counts. -/
theorem faults_prod {A B C : Type*} [Fintype A] [Fintype B] (f g : A × B → C) :
    faults f g = ∑ a, faults (fun b ↦ f (a,b)) (fun b ↦ g (a,b)) := by
  classical
  simp_rw [faults_eq_sum]
  rw [Fintype.sum_prod_type]

theorem faults_triang {A B : Type*} [Fintype A] (a b c : A → B) :
    faults a c ≤ faults a b + faults b c := by
  classical
  simp_rw [faults_eq_sum]; rw [← Finset.sum_add_distrib]
  gcongr with i hi
  by_cases h : a i = c i <;> by_cases h' : a i=b i <;> by_cases h'' : b i=c i <;> simp_all

theorem faults_symm {A B : Type*} (a b : A → B) : faults a b = faults b a := by
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ ↦ ne_comm))

/-- Column injectivity would separate *all* rows. After repairs,
only the entries on which a row and column completion disagree can
reduce this separation. -/
theorem row_separation [Fintype X] (R C : X → Equiv.Perm X) {i j : X} (h : i ≠ j) :
    Nat.card X ≤ faults (R i) (R j) +
      faults (R i) (fun x ↦ C x i) + faults (R j) (fun x ↦ C x j) := by
  have P : faults (fun x ↦ C x i) (fun x ↦ C x j) = Nat.card X := by
    classical
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ fun e ↦ h ((C x).injective e))
  have h₁ := faults_triang (fun x ↦ C x i) (R i) (fun x ↦ C x j)
  rw [P,faults_symm (fun x ↦ C x i)] at h₁
  have h₂ := faults_triang (R i) (R j) (fun x ↦ C x j)
  omega

/-- Count budgets in the form of iterated unnormalized Hamming sums. -/
theorem hamming_budgets [Fintype X] (P : Chart X X X) :
    ∃ R C : X → Equiv.Perm X,
      (∀ {i x s}, P.E i x s → R i x = s) ∧ (∀ {i x s}, P.E i x s → C x i = s) ∧
      ((∑ i, faults (R i) (fun x ↦ C x i)) * Nat.card X + successes P ≤ (Nat.card X)^3) ∧
      (∑ i, ∑ j, faults (fun x : X ↦ (((R i)⁻¹ * R j)^2) x) (fun x ↦ x)) + successes P ≤ (Nat.card X)^3 := by
  classical
  obtain ⟨R,C,hR,hC,B,S⟩ := complete_with_budget P
  refine ⟨R,C,hR,hC,?_,?_⟩
  · simpa only [faults_prod] using B
  · simpa only [faults_prod,id] using S

end Erdos713.PartialLatin
