import Mathlib

/-!
Standalone partial results concerning Erdős problem 241.
This file does NOT import Submission.Spec and does NOT prove or disprove the
asymptotic conjecture. In particular it cannot depend on either sorry in that file.
The definition `f` below is copied verbatim, apart from its namespace, from the
supplied specification. Repetitions are allowed in all multisets.
-/

namespace Erdos241Research

open Finset

/-- The strong B_r property (not the weaker B_r^+ property). -/
def IsBh (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- Exact copy of the extremal function in Submission.Spec. -/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

lemma isBh_empty (r : ℕ) : IsBh r ∅ := by
  intro s t _ _ hs ht _
  have hs0 : s = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (by simpa using hs)
  have ht0 : t = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (by simpa using ht)
  rw [hs0, ht0]

lemma isBh_zero (A : Finset ℕ) : IsBh 0 A := by
  intro s t hs ht _ _ _
  rw [Multiset.card_eq_zero.mp hs, Multiset.card_eq_zero.mp ht]

lemma isBh_one (A : Finset ℕ) : IsBh 1 A := by
  intro s t hs ht _ _ hsum
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hs
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp ht
  simpa using hsum

lemma card_le_f {N r : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh r A) : A.card ≤ f N r := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAN, hA⟩)

/-- `sup` really is an attained maximum, including N = 0 and r = 0. -/
theorem f_attained (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsBh r A ∧ A.card = f N r := by
  classical
  let C := (Icc 1 N).powerset.filter (IsBh r)
  have hC : C.Nonempty := ⟨∅, by simp [C, isBh_empty]⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup C hC Finset.card
  have hAmem := Finset.mem_filter.mp hA
  exact ⟨A, Finset.mem_powerset.mp hAmem.1, hAmem.2, hmax.symm⟩

theorem f_le_N (N r : ℕ) : f N r ≤ N := by
  obtain ⟨A, hAN, _, hcard⟩ := f_attained N r
  rw [← hcard]
  simpa using Finset.card_le_card hAN

/-- Enlarging the interval cannot decrease the maximum. -/
theorem f_mono (r : ℕ) : Monotone (fun N ↦ f N r) := by
  intro N M hNM
  change f N r ≤ f M r
  obtain ⟨A, hAN, hA, hcard⟩ := f_attained N r
  rw [← hcard]
  apply card_le_f (A := A) _ hA
  intro a ha
  have h := Finset.mem_Icc.mp (hAN ha)
  exact Finset.mem_Icc.mpr ⟨h.1, h.2.trans hNM⟩

/-- The unrestricted parameter r = 0 needs to be excluded in a universal conjecture. -/
theorem f_zero (N : ℕ) : f N 0 = N := by
  apply Nat.le_antisymm (f_le_N N 0)
  simpa using card_le_f (Finset.Subset.refl (Icc 1 N)) (isBh_zero (Icc 1 N))

theorem f_one (N : ℕ) : f N 1 = N := by
  apply Nat.le_antisymm (f_le_N N 1)
  simpa using card_le_f (Finset.Subset.refl (Icc 1 N)) (isBh_one (Icc 1 N))


/-- Padding both sides by the same element proves all smaller B_k properties. -/
theorem isBh_of_le {k r : ℕ} {A : Finset ℕ} (hkr : k ≤ r) (hA : IsBh r A) :
    IsBh k A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact isBh_empty k
  intro s t hs ht hsm htm heq
  let p := Multiset.replicate (r - k) a
  have hp : p.card = r - k := by simp [p]
  have hpm : ∀ x ∈ p, x ∈ A := by
    intro x hx
    have hxa := (Multiset.mem_replicate.mp hx).2
    simpa [hxa] using ha
  have hst : s + p = t + p := hA (s + p) (t + p)
    (by simp [hs, hp, Nat.add_sub_of_le hkr])
    (by simp [ht, hp, Nat.add_sub_of_le hkr])
    (by simpa only [Multiset.mem_add, or_imp, forall_and] using And.intro hsm hpm)
    (by simpa only [Multiset.mem_add, or_imp, forall_and] using And.intro htm hpm)
    (by simp [heq])
  exact add_right_cancel hst

/-- A doubled/translated construction can be B_3^+, but never B_3 when it
contains two distinct original elements and their common positive translate. -/
theorem not_isBh_three_two_translates {A : Finset ℕ} {a b M : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (haM : a + M ∈ A) (hbM : b + M ∈ A)
    (hab : a ≠ b) (hM : 0 < M) : ¬ IsBh 3 A := by
  intro hA
  have h2 := isBh_of_le (k := 2) (by decide : 2 ≤ 3) hA
  have heq : ({a + M, b} : Multiset ℕ) = {a, b + M} :=
    h2 {a + M, b} {a, b + M} (by simp) (by simp)
      (by simpa using And.intro haM hb) (by simpa using And.intro ha hbM)
      (by simp; omega)
  have hmem : a + M ∈ ({a, b + M} : Multiset ℕ) :=
    heq ▸ (by simp : a + M ∈ ({a + M, b} : Multiset ℕ))
  have hcase : a + M = a ∨ a + M = b + M := by simpa using hmem
  rcases hcase with h | h <;> omega

open Filter
open scoped Asymptotics

/-- The extra r = 0 case of a universal version is false; this is NOT a
counterexample to the r = 3 conjecture. Lean's real division has 1 / 0 = 0. -/
theorem not_asymptotic_at_zero :
    ¬ ((fun N ↦ (f N 0 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / (0 : ℕ)))) := by
  intro h
  have h' : (fun N : ℕ ↦ (N : ℝ)) ~[atTop] (fun _ ↦ (1 : ℝ)) := by
    simpa [f_zero] using h
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)) 1 h'.tendsto_const

/-- The sum map on length-r multisets over A is injective, so stars and bars
bounds their number by the number of integers in [r,r*N]. -/
theorem counting_bound {N r : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh r A) :
    (A.card + r - 1).choose r ≤ r * N + 1 - r := by
  classical
  let vals (s : Sym A r) : Multiset ℕ := s.val.map Subtype.val
  have hcard (s : Sym A r) : (vals s).card = r := by
    simp [vals]
  have hmem (s : Sym A r) : ∀ x ∈ vals s, x ∈ A := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact a.property
  have hbounds (s : Sym A r) : (vals s).sum ∈ Icc r (r * N) := by
    apply Finset.mem_Icc.mpr
    constructor
    · have := Multiset.card_nsmul_le_sum (s := vals s) (a := 1)
        (fun x hx ↦ (Finset.mem_Icc.mp (hAN (hmem s x hx))).1)
      simpa [hcard s] using this
    · have := Multiset.sum_le_card_nsmul (vals s) N
        (fun x hx ↦ (Finset.mem_Icc.mp (hAN (hmem s x hx))).2)
      simpa [hcard s] using this
  let sumMap : Sym A r → ↥(Icc r (r * N)) :=
    fun s ↦ ⟨(vals s).sum, hbounds s⟩
  have hinj : Function.Injective sumMap := by
    intro s t heq
    apply Subtype.ext
    apply Multiset.map_injective Subtype.val_injective
    exact hA (vals s) (vals t) (hcard s) (hcard t) (hmem s) (hmem t)
      (congrArg Subtype.val heq)
  have := Fintype.card_le_of_injective sumMap hinj
  simpa [Sym.card_sym_eq_choose, Fintype.card_coe, Nat.card_Icc] using this

theorem f_counting_bound (N r : ℕ) :
    (f N r + r - 1).choose r ≤ r * N + 1 - r := by
  obtain ⟨A, hAN, hA, hcard⟩ := f_attained N r
  simpa [hcard] using counting_bound hAN hA

theorem f_three_binomial_bound (N : ℕ) :
    (f N 3 + 2).choose 3 ≤ 3 * N - 2 := by
  have h := f_counting_bound N 3
  simpa [show f N 3 + 3 - 1 = f N 3 + 2 by omega,
    show 3 * N + 1 - 3 = 3 * N - 2 by omega] using h

/-- A fully explicit (non-sharp) exponent-1/3 upper bound. -/
theorem f_three_cubic_bound (N : ℕ) : (f N 3) ^ 3 ≤ 18 * N := by
  let k := f N 3
  have hc : (k + 2).choose 3 ≤ 3 * N :=
    (f_three_binomial_bound N).trans (Nat.sub_le _ _)
  have hid := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 3
  have hid' : k * (k + 1) * (k + 2) = 6 * (k + 2).choose 3 := by
    simpa [Nat.descFactorial_succ, Nat.factorial, Nat.add_sub_cancel,
      Nat.add_sub_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hid
  nlinarith

/-- The algebraic heart of the Bose-Chowla construction. Equal products of r
linear factors evaluated at an element of degree at least r give equal multisets.
The leading terms cancel, so their difference has degree STRICTLY less than r. -/
theorem bose_chowla_core {K L : Type*} [Field K] [Field L] [Algebra K L]
    (θ : L) {r : ℕ} (hθ : (r : WithBot ℕ) ≤ (minpoly K θ).degree)
    {s t : Multiset K} (hs : s.card = r) (ht : t.card = r)
    (heq : (s.map (fun a ↦ θ - algebraMap K L a)).prod =
      (t.map (fun a ↦ θ - algebraMap K L a)).prod) : s = t := by
  classical
  let P : Polynomial K := (s.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod
  let Q : Polynomial K := (t.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod
  have hP : P.Monic := Polynomial.monic_multisetProd_X_sub_C s
  have hQ : Q.Monic := Polynomial.monic_multisetProd_X_sub_C t
  have hPd : P.degree = (r : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hP.ne_zero]
    simp [P, hs]
  have hQd : Q.degree = (r : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hQ.ne_zero]
    simp [Q, ht]
  have heval : Polynomial.aeval θ (P - Q) = 0 := by
    simpa [P, Q, map_multiset_prod, Multiset.map_map, Function.comp_def,
      sub_eq_zero] using heq
  have hpq : P = Q := by
    apply sub_eq_zero.mp
    by_contra hnz
    have hlo := minpoly.degree_le_of_ne_zero K θ hnz heval
    have hhi : (P - Q).degree < (r : WithBot ℕ) := by
      rw [← hPd]
      exact Polynomial.degree_sub_lt_left (hPd.trans hQd.symm) hP.ne_zero
        (hP.leadingCoeff.trans hQ.leadingCoeff.symm)
    exact (not_lt_of_ge (hθ.trans hlo)) hhi
  have := congrArg Polynomial.roots hpq
  simpa [P, Q] using this

/-- Discrete logarithms satisfying the Bose-Chowla equation form a B_r set. -/
theorem bose_chowla_log_image {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype K] (θ : L) {r : ℕ}
    (hθ : (r : WithBot ℕ) ≤ (minpoly K θ).degree)
    (log : K → ℕ) (hlog : ∀ a, θ ^ log a = θ - algebraMap K L a) :
    IsBh r (Finset.univ.image log) := by
  classical
  let inv := Function.invFun log
  have hinv {n : ℕ} (hn : n ∈ Finset.univ.image log) : log (inv n) = n := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hn
    exact Function.invFun_eq ⟨a, ha⟩
  have prod_pow (m : Multiset ℕ) : (m.map (fun n ↦ θ ^ n)).prod = θ ^ m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [ih, pow_add]
  have prod_linear (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ Finset.univ.image log) :
      ((m.map inv).map (fun a ↦ θ - algebraMap K L a)).prod = θ ^ m.sum := by
    rw [Multiset.map_map]
    calc
      _ = (m.map (fun n ↦ θ ^ n)).prod := by
        congr 1
        apply Multiset.map_congr rfl
        intro n hn
        simp only [Function.comp_apply]
        rw [← hlog, hinv (hm n hn)]
      _ = θ ^ m.sum := prod_pow m
  have map_back (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ Finset.univ.image log) :
      (m.map inv).map log = m := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id m]
    exact Multiset.map_congr rfl (fun n hn ↦ hinv (hm n hn))
  intro s t hs ht hsm htm heq
  have hst : s.map inv = t.map inv :=
    bose_chowla_core θ hθ (by simpa using hs) (by simpa using ht)
      (by rw [prod_linear s hsm, prod_linear t htm, heq])
  calc
    s = (s.map inv).map log := (map_back s hsm).symm
    _ = (t.map inv).map log := congrArg (Multiset.map log) hst
    _ = t := map_back t htm

/-- A finite, bounded logarithm construction yields an actual lower bound for f. -/
theorem bose_chowla_lower_of_logs {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype K] (θ : L) {N r : ℕ}
    (hθ : (r : WithBot ℕ) ≤ (minpoly K θ).degree)
    (log : K → ℕ) (hlog : ∀ a, θ ^ log a = θ - algebraMap K L a)
    (hbound : ∀ a, log a ∈ Icc 1 N) : Fintype.card K ≤ f N r := by
  classical
  have hinj : Function.Injective log := by
    intro a b hab
    apply (algebraMap K L).injective
    have hp := congrArg (fun n ↦ θ ^ n) hab
    rw [hlog a, hlog b] at hp
    exact sub_right_inj.mp hp
  have hAN : Finset.univ.image log ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
    exact hbound a
  have h := card_le_f hAN (bose_chowla_log_image θ hθ log hlog)
  simpa [Finset.card_image_of_injective _ hinj] using h

/-- The Bose-Chowla lower bound from any nontrivial finite-field extension.
This is a theorem about the SAME strong multiset property as the specification. -/
theorem bose_chowla_finite_field (K L : Type*) [Field K] [Field L]
    [Fintype K] [Fintype L] [Algebra K L] {r : ℕ}
    (hr : 2 ≤ r) (hdim : Module.finrank K L = r) :
    Fintype.card K ≤ f (Fintype.card L - 2) r := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Lˣ)
  let θ : L := g
  have hgen : IntermediateField.adjoin K ({θ} : Set L) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = 0
    · subst x; exact IntermediateField.zero_mem _
    obtain ⟨n, hn⟩ := hg (Units.mk0 x hx)
    have hpow : θ ^ n = x := congrArg Units.val hn
    rw [← hpow]
    exact pow_mem (IntermediateField.subset_adjoin K {θ} (Set.mem_singleton θ)) n
  have hdeg : (minpoly K θ).degree = (r : WithBot ℕ) := by
    simpa [hdim] using (Field.primitive_element_iff_minpoly_degree_eq K θ).mp hgen
  have hnotbase (a : K) : θ ≠ algebraMap K L a := by
    intro heq
    have hd1 : (minpoly K θ).degree = 1 := by
      rw [heq, minpoly.eq_X_sub_C]
      simp
    rw [hdeg] at hd1
    have : r = 1 := WithBot.coe_injective hd1
    omega
  have hlogs (a : K) : ∃ n : ℕ, n ∈ Icc 1 (Fintype.card L - 2) ∧
      θ ^ n = θ - algebraMap K L a := by
    have hnz : θ - algebraMap K L a ≠ 0 := sub_ne_zero.mpr (hnotbase a)
    obtain ⟨e, he⟩ := hg (Units.mk0 (θ - algebraMap K L a) hnz)
    let n := e % Fintype.card Lˣ
    have hpow : θ ^ n = θ - algebraMap K L a := by
      have he' : g ^ n = Units.mk0 (θ - algebraMap K L a) hnz := by
        rw [show n = e % Fintype.card Lˣ from rfl, pow_mod_card]
        exact he
      exact congrArg Units.val he'
    have hn0 : n ≠ 0 := by
      intro heq
      have heq' := hpow
      rw [heq, pow_zero] at heq'
      apply hnotbase (a + 1)
      rw [map_add, map_one]
      linear_combination -heq'
    have hnlt : n < Fintype.card Lˣ := Nat.mod_lt _ Fintype.card_pos
    have hcard : Fintype.card Lˣ = Fintype.card L - 1 := Fintype.card_units L
    refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hpow⟩
    omega
  choose log hbound hlog using hlogs
  exact bose_chowla_lower_of_logs θ hdeg.ge log hlog hbound

/-- In particular, for every prime p and r ≥ 2, f(p^r - 2, r) ≥ p. -/
theorem bose_chowla_prime (p r : ℕ) (hp : p.Prime) (hr : 2 ≤ r) :
    p ≤ f (p ^ r - 2) r := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p r) := Fintype.ofFinite _
  have hdim : Module.finrank (ZMod p) (GaloisField p r) = r :=
    GaloisField.finrank p (by omega)
  have hcard : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r (by omega)]
  simpa [hcard, ZMod.card] using
    bose_chowla_finite_field (ZMod p) (GaloisField p r) hr hdim

/-- Bertrand's postulate and the construction give a uniform coarse lower bound. -/
theorem lower_at_scaled_cubes (n : ℕ) : n ≤ f ((2 * n) ^ 3) 3 := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  have hlow := bose_chowla_prime p 3 hp (by decide)
  have hsize : p ^ 3 - 2 ≤ (2 * n) ^ 3 :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hpn 3)
  exact hnp.le.trans (hlow.trans (f_mono 3 hsize))

/-- Together with f_three_cubic_bound this gives explicit two-sided bounds of
order N^(1/3). The constants here do NOT prove the constant-one conjecture. -/
theorem f_three_lower_cubic_bound (N : ℕ) : N < 8 * (f N 3 + 1) ^ 3 := by
  have hnot : ¬ (2 * (f N 3 + 1)) ^ 3 ≤ N := by
    intro hle
    have h := (lower_at_scaled_cubes (f N 3 + 1)).trans (f_mono 3 hle)
    change f N 3 + 1 ≤ f N 3 at h
    omega
  have h := Nat.lt_of_not_ge hnot
  simpa [mul_pow] using h


end Erdos241Research
