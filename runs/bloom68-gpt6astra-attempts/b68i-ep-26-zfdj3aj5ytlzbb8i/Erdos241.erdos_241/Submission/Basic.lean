import FormalConjecturesUtil

/-!
# Elementary infrastructure for the strong B_h problem

Everything in this file is independent of `Submission.Spec`. In particular, these are
finite counting and maximization results, not a proof or disproof of an asymptotic
conjecture. Repetitions in the multisets defining `StrongBh` are allowed.
-/

namespace Erdos241.Basic

open Finset

/-- The strong B_h property: sums of multisets of exactly `r` elements of `A`
uniquely determine the multiset. Elements may be repeated. -/
def StrongBh (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- The empty set is strong B_h for every order, including zero. -/
@[simp] theorem strongBh_empty (r : ℕ) : StrongBh r ∅ := by
  intro m₁ m₂ _ _ h₁ h₂ _
  have hm₁ : m₁ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦
    Finset.notMem_empty x (h₁ x hx)
  have hm₂ : m₂ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦
    Finset.notMem_empty x (h₂ x hx)
  exact hm₁.trans hm₂.symm

/-- At order zero the only multiset under consideration is empty. -/
@[simp] theorem strongBh_zero (A : Finset ℕ) : StrongBh 0 A := by
  intro m₁ m₂ h₁ h₂ _ _ _
  exact (Multiset.card_eq_zero.mp h₁).trans (Multiset.card_eq_zero.mp h₂).symm

/-- Every finite set is strong B_1. -/
@[simp] theorem strongBh_one (A : Finset ℕ) : StrongBh 1 A := by
  intro m₁ m₂ h₁ h₂ _ _ hsum
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h₁
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp h₂
  simpa using hsum

/-- A singleton is strong B_h for every order. -/
@[simp] theorem strongBh_singleton (r a : ℕ) : StrongBh r {a} := by
  intro m₁ m₂ h₁ h₂ hA₁ hA₂ _
  have hm₁ : m₁ = Multiset.replicate r a :=
    Multiset.eq_replicate.mpr ⟨h₁, fun x hx ↦ Finset.mem_singleton.mp (hA₁ x hx)⟩
  have hm₂ : m₂ = Multiset.replicate r a :=
    Multiset.eq_replicate.mpr ⟨h₂, fun x hx ↦ Finset.mem_singleton.mp (hA₂ x hx)⟩
  exact hm₁.trans hm₂.symm

/-- Passing to a subset preserves the strong B_h property. -/
theorem StrongBh.mono {r : ℕ} {A B : Finset ℕ} (hB : StrongBh r B)
    (hAB : A ⊆ B) : StrongBh r A := by
  intro m₁ m₂ h₁ h₂ hA₁ hA₂ hsum
  exact hB m₁ m₂ h₁ h₂ (fun x hx ↦ hAB (hA₁ x hx))
    (fun x hx ↦ hAB (hA₂ x hx)) hsum

/-- Pad both multisets by copies of the same element to lower the order. -/
theorem StrongBh.of_le_of_nonempty {s r : ℕ} {A : Finset ℕ}
    (hA : StrongBh r A) (hsr : s ≤ r) (hne : A.Nonempty) : StrongBh s A := by
  obtain ⟨a, ha⟩ := hne
  intro m₁ m₂ h₁ h₂ hA₁ hA₂ hsum
  let p := Multiset.replicate (r - s) a
  have hp : ∀ x ∈ p, x ∈ A := by
    intro x hx
    exact (Multiset.eq_of_mem_replicate hx) ▸ ha
  have hcard₁ : (m₁ + p).card = r := by
    simp [p, h₁, Nat.add_sub_of_le hsr]
  have hcard₂ : (m₂ + p).card = r := by
    simp [p, h₂, Nat.add_sub_of_le hsr]
  have heq := hA (m₁ + p) (m₂ + p) hcard₁ hcard₂
    (fun x hx ↦ (Multiset.mem_add.mp hx).elim (hA₁ x) (hp x))
    (fun x hx ↦ (Multiset.mem_add.mp hx).elim (hA₂ x) (hp x))
    (by simpa only [Multiset.sum_add] using congrArg (· + p.sum) hsum)
  exact add_right_cancel heq

/-- The nonempty hypothesis can be removed: the empty case is automatic.
There is no cardinality requirement because repetitions are allowed. -/
theorem StrongBh.of_le {s r : ℕ} {A : Finset ℕ}
    (hA : StrongBh r A) (hsr : s ≤ r) : StrongBh s A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact strongBh_empty s
  · exact hA.of_le_of_nonempty hsr hne

/-- In particular, strong B_3 implies strong B_2. -/
theorem StrongBh.b3_to_b2 {A : Finset ℕ} (hA : StrongBh 3 A) : StrongBh 2 A :=
  hA.of_le (by decide)

/-- Stars and bars for the symmetric power of a finite set. -/
theorem card_sym_eq_choose {α : Type*} [DecidableEq α] (A : Finset α) (r : ℕ) :
    (A.sym r).card = (A.card + r - 1).choose r := by
  have h := congrArg Finset.card
    (Finset.sym_map (n := r) (Function.Embedding.subtype (fun x ↦ x ∈ A)) A.attach)
  rw [Finset.attach_map_val, Finset.card_map, Finset.attach_eq_univ,
    Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe] at h
  exact h

/-- An equivalent, finite formulation of the strong B_h property. -/
theorem strongBh_iff_sum_injOn_sym (r : ℕ) (A : Finset ℕ) :
    StrongBh r A ↔ Set.InjOn (fun m : Sym ℕ r ↦ (m : Multiset ℕ).sum) (A.sym r) := by
  constructor
  · intro h m₁ hm₁ m₂ hm₂ hsum
    apply Sym.ext
    exact h _ _ (Sym.card_coe) (Sym.card_coe)
      (Finset.mem_sym_iff.mp hm₁) (Finset.mem_sym_iff.mp hm₂) hsum
  · intro h m₁ m₂ h₁ h₂ hA₁ hA₂ hsum
    have heq : Sym.mk m₁ h₁ = Sym.mk m₂ h₂ :=
      h (Finset.mem_sym_iff.mpr hA₁) (Finset.mem_sym_iff.mpr hA₂) hsum
    exact congrArg Sym.toMultiset heq

/-- The sum map is injective on the symmetric power of a strong B_h set. -/
theorem StrongBh.sum_injOn_sym {r : ℕ} {A : Finset ℕ} (hA : StrongBh r A) :
    Set.InjOn (fun m : Sym ℕ r ↦ (m : Multiset ℕ).sum) (A.sym r) :=
  (strongBh_iff_sum_injOn_sym r A).mp hA

/-- The sum of `r` elements of `[1,N]` lies in `[r,r*N]`. -/
theorem sum_mem_Icc_of_mem_sym {N r : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) {m : Sym ℕ r} (hm : m ∈ A.sym r) :
    (m : Multiset ℕ).sum ∈ Icc r (r * N) := by
  have hb : ∀ x ∈ (m : Multiset ℕ), 1 ≤ x ∧ x ≤ N :=
    fun x hx ↦ Finset.mem_Icc.mp (hAN (Finset.mem_sym_iff.mp hm x hx))
  apply Finset.mem_Icc.mpr
  constructor
  · simpa using (Multiset.card_nsmul_le_sum (s := (m : Multiset ℕ))
      (a := 1) (fun x hx ↦ (hb x hx).1))
  · simpa using (Multiset.sum_le_card_nsmul (m : Multiset ℕ) N
      (fun x hx ↦ (hb x hx).2))

/-- General finite counting bound, valid even at `N = 0` or `r = 0`.
The subtraction is natural-number subtraction. -/
theorem StrongBh.choose_card_le {N r : ℕ} {A : Finset ℕ}
    (hA : StrongBh r A) (hAN : A ⊆ Icc 1 N) :
    (A.card + r - 1).choose r ≤ r * N + 1 - r := by
  have h := Finset.card_le_card_of_injOn
    (fun m : Sym ℕ r ↦ (m : Multiset ℕ).sum)
    (fun m hm ↦ sum_mem_Icc_of_mem_sym hAN hm) hA.sum_injOn_sym
  simpa only [card_sym_eq_choose, Nat.card_Icc] using h

/-- General scalar consequence of the counting bound. -/
theorem StrongBh.pow_card_le {N r : ℕ} {A : Finset ℕ}
    (hA : StrongBh r A) (hAN : A ⊆ Icc 1 N) :
    A.card ^ r ≤ r.factorial * (r * N + 1 - r) := by
  calc
    A.card ^ r ≤ A.card.ascFactorial r := Nat.pow_succ_le_ascFactorial _ _
    _ = r.factorial * (A.card + r - 1).choose r :=
      Nat.ascFactorial_eq_factorial_mul_choose' _ _
    _ ≤ r.factorial * (r * N + 1 - r) :=
      Nat.mul_le_mul_left _ (hA.choose_card_le hAN)

/-- The B_3 counting bound `choose (|A|+2) 3 ≤ 3*N-2`.
In fact no positivity assumption on `N` is needed. -/
theorem StrongBh.choose_three_le {N : ℕ} {A : Finset ℕ}
    (hA : StrongBh 3 A) (hAN : A ⊆ Icc 1 N) :
    (A.card + 2).choose 3 ≤ 3 * N - 2 := by
  simpa only [show A.card + 3 - 1 = A.card + 2 by omega,
    show 3 * N + 1 - 3 = 3 * N - 2 by omega] using hA.choose_card_le hAN

/-- A convenient polynomial upper bound for every eligible B_3 set. -/
theorem StrongBh.card_cube_le {N : ℕ} {A : Finset ℕ}
    (hA : StrongBh 3 A) (hAN : A ⊆ Icc 1 N) :
    A.card ^ 3 ≤ 18 * N := by
  have h := hA.pow_card_le hAN
  norm_num only [Nat.factorial] at h
  omega

/- ## Finite maxima

The maximum API below applies to any property of finite sets. The empty-set
hypothesis in the attainment result ensures that there is at least one candidate.
-/

/-- The largest cardinality of a subset of `U` satisfying `P`, or zero if there
are no candidates. -/
noncomputable def maxCard {α : Type*} [DecidableEq α]
    (U : Finset α) (P : Finset α → Prop) : ℕ :=
  open scoped Classical in
  (U.powerset.filter P).sup Finset.card

/-- Every candidate has cardinality at most the finite maximum. -/
theorem card_le_maxCard {α : Type*} [DecidableEq α]
    {U A : Finset α} {P : Finset α → Prop} (hAU : A ⊆ U) (hPA : P A) :
    A.card ≤ maxCard U P := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAU, hPA⟩)

/-- To bound the maximum it suffices, and is necessary, to bound every candidate. -/
theorem maxCard_le_iff {α : Type*} [DecidableEq α]
    {U : Finset α} {P : Finset α → Prop} {k : ℕ} :
    maxCard U P ≤ k ↔ ∀ A ⊆ U, P A → A.card ≤ k := by
  classical
  constructor
  · intro h A hAU hPA
    exact (card_le_maxCard hAU hPA).trans h
  · intro h
    exact Finset.sup_le fun A hA ↦
      h A (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
        (Finset.mem_filter.mp hA).2

/-- If the empty set is allowed, a maximizing candidate exists. -/
theorem exists_maxCard {α : Type*} [DecidableEq α]
    (U : Finset α) (P : Finset α → Prop) (hP : P ∅) :
    ∃ A : Finset α, A ⊆ U ∧ P A ∧ A.card = maxCard U P := by
  classical
  let S := U.powerset.filter P
  have hS : S.Nonempty := ⟨∅, by simp [S, hP]⟩
  obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup S hS Finset.card
  exact ⟨A, Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1,
    (Finset.mem_filter.mp hA).2, heq.symm⟩

/-- The ambient finite set is always an upper bound for candidate cardinalities. -/
theorem maxCard_le_card {α : Type*} [DecidableEq α]
    (U : Finset α) (P : Finset α → Prop) : maxCard U P ≤ U.card :=
  maxCard_le_iff.mpr fun _ hAU _ ↦ Finset.card_le_card hAU

/-- Enlarging the ambient finite set can only increase the maximum. -/
theorem maxCard_mono {α : Type*} [DecidableEq α]
    {U V : Finset α} {P : Finset α → Prop} (hUV : U ⊆ V) :
    maxCard U P ≤ maxCard V P :=
  maxCard_le_iff.mpr fun _ hAU hPA ↦ card_le_maxCard (hAU.trans hUV) hPA

/-- Weakening the candidate property can only increase the maximum. -/
theorem maxCard_mono_pred {α : Type*} [DecidableEq α]
    {U : Finset α} {P Q : Finset α → Prop} (hPQ : ∀ A, P A → Q A) :
    maxCard U P ≤ maxCard U Q :=
  maxCard_le_iff.mpr fun A hAU hPA ↦ card_le_maxCard hAU (hPQ A hPA)

/-- The strong B_h extremal function on `[1,N]`. This is definitionally the
expression defining `Erdos241.f` in the specification, but does not depend on it. -/
noncomputable def intervalMax (N r : ℕ) : ℕ :=
  maxCard (Icc 1 N) (StrongBh r)

/-- The literal expression from the specification. Thus, in a downstream file
where `Erdos241.f` is available, its equality to `intervalMax` is proved by `rfl`. -/
theorem intervalMax_eq_spec_expression (N r : ℕ) :
    intervalMax N r =
      (open scoped Classical in
        letI candidates := (Icc 1 N).powerset.filter (fun A ↦
          ∀ m₁ m₂ : Multiset ℕ,
            m₁.card = r → m₂.card = r →
            (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
            m₁.sum = m₂.sum → m₁ = m₂)
        candidates.sup card) := rfl

/-- The extremal strong B_h cardinality is attained. -/
theorem exists_intervalMax (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ StrongBh r A ∧ A.card = intervalMax N r :=
  exists_maxCard (Icc 1 N) (StrongBh r) (strongBh_empty r)

/-- Every eligible set is bounded by the interval extremal function. -/
theorem card_le_intervalMax {N r : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : StrongBh r A) : A.card ≤ intervalMax N r :=
  card_le_maxCard hAN hA

/-- The interval extremal function is at most `N`. -/
theorem intervalMax_le (N r : ℕ) : intervalMax N r ≤ N := by
  simpa [intervalMax, Nat.card_Icc] using maxCard_le_card (Icc 1 N) (StrongBh r)

/-- For a nonempty interval, a singleton is an eligible set. -/
theorem one_le_intervalMax {N : ℕ} (r : ℕ) (hN : 1 ≤ N) :
    1 ≤ intervalMax N r := by
  have hsub : ({1} : Finset ℕ) ⊆ Icc 1 N := by
    simpa using hN
  simpa using card_le_intervalMax hsub (strongBh_singleton r 1)

/-- Monotonicity in the interval endpoint. -/
theorem intervalMax_mono (r : ℕ) : Monotone (fun N ↦ intervalMax N r) := by
  intro N M hNM
  apply maxCard_mono
  intro x hx
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2.trans hNM⟩

/-- Increasing the order makes the strong B_h condition more restrictive. -/
theorem intervalMax_antitone (N : ℕ) : Antitone (intervalMax N) := by
  intro s r hsr
  exact maxCard_mono_pred fun _ hA ↦ hA.of_le hsr

/-- General counting bound for the attained maximum. -/
theorem intervalMax_choose_le (N r : ℕ) :
    (intervalMax N r + r - 1).choose r ≤ r * N + 1 - r := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_intervalMax N r
  rw [← hcard]
  exact hA.choose_card_le hAN

/-- General scalar bound for the attained maximum. -/
theorem intervalMax_pow_le (N r : ℕ) :
    intervalMax N r ^ r ≤ r.factorial * (r * N + 1 - r) := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_intervalMax N r
  rw [← hcard]
  exact hA.pow_card_le hAN

/-- The B_3 binomial bound for the function matching the specification. -/
theorem intervalMax_choose_three_le (N : ℕ) :
    (intervalMax N 3 + 2).choose 3 ≤ 3 * N - 2 := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_intervalMax N 3
  rw [← hcard]
  exact hA.choose_three_le hAN

/-- The B_3 cubic bound for the function matching the specification. -/
theorem intervalMax_cube_le (N : ℕ) : intervalMax N 3 ^ 3 ≤ 18 * N := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_intervalMax N 3
  rw [← hcard]
  exact hA.card_cube_le hAN

end Erdos241.Basic
