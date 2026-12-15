import FormalConjecturesUtil

/-!
# Multivariate Étale Bézout Bound over Arbitrary Fields

This file proves an elementary deterministic upper bound (`etaleBezoutBound`) on the number of
non-singular common zeros (where the Jacobian determinant is nonzero) of a system of `M`
polynomials in `M` variables of bounded degree over any field `K`, without using algebraic
closures, Bézout's theorem, or the Lang–Weil bound.
-/

open Polynomial Finset

namespace Erdos571

universe u

/-- Auxiliary bundled definition of iterated univariate polynomial rings over `K`. -/
noncomputable abbrev IterPolyAux (K : Type u) [CommRing K] : ℕ → Σ (R : Type u), CommRing R
  | 0 => ⟨K, inferInstance⟩
  | m + 1 =>
    ⟨@Polynomial (IterPolyAux K m).1 (IterPolyAux K m).2.toSemiring,
     @Polynomial.commRing (IterPolyAux K m).1 (IterPolyAux K m).2⟩

/-- Iterated univariate polynomial ring in `m` variables over a commutative ring `K`:
`IterPoly K 0 = K` and `IterPoly K (m + 1) = Polynomial (IterPoly K m)`. -/
noncomputable abbrev IterPoly (K : Type u) [CommRing K] (m : ℕ) : Type u :=
  (IterPolyAux K m).1

namespace IterPoly

variable {K : Type u} [CommRing K]

noncomputable instance instCommRing (m : ℕ) : CommRing (IterPoly K m) :=
  (IterPolyAux K m).2

noncomputable instance instInhabited (m : ℕ) : Inhabited (IterPoly K m) := ⟨0⟩

noncomputable instance instDecidableEq [DecidableEq K] : ∀ m : ℕ, DecidableEq (IterPoly K m)
  | 0 => inferInstanceAs (DecidableEq K)
  | m + 1 => by
    letI : DecidableEq (IterPoly K m) := instDecidableEq m
    exact inferInstanceAs (DecidableEq (Polynomial (IterPoly K m)))

/-- Embedding of `IterPoly K m` as constant polynomials in `IterPoly K (m + 1)`. -/
noncomputable def lift {m : ℕ} : IterPoly K m →+* IterPoly K (m + 1) :=
  Polynomial.C

/-- Evaluation of `IterPoly K m` at a point `z : Fin m → K`. -/
noncomputable def eval : ∀ {m : ℕ}, (Fin m → K) → (IterPoly K m →+* K)
  | 0, _ => RingHom.id K
  | _ + 1, z => Polynomial.eval₂RingHom (eval (Fin.init z)) (z (Fin.last _))

lemma eval_zero {m : ℕ} (z : Fin m → K) : eval z (0 : IterPoly K m) = 0 :=
  map_zero (eval z)

lemma eval_one {m : ℕ} (z : Fin m → K) : eval z (1 : IterPoly K m) = 1 :=
  map_one (eval z)

lemma eval_add {m : ℕ} (z : Fin m → K) (P Q : IterPoly K m) :
    eval z (P + Q) = eval z P + eval z Q :=
  map_add (eval z) P Q

lemma eval_sub {m : ℕ} (z : Fin m → K) (P Q : IterPoly K m) :
    eval z (P - Q) = eval z P - eval z Q :=
  map_sub (eval z) P Q

lemma eval_mul {m : ℕ} (z : Fin m → K) (P Q : IterPoly K m) :
    eval z (P * Q) = eval z P * eval z Q :=
  map_mul (eval z) P Q

lemma eval_lift {m : ℕ} (z : Fin (m + 1) → K) (P : IterPoly K m) :
    eval z (lift P) = eval (Fin.init z) P := by
  change Polynomial.eval₂ (eval (Fin.init z)) (z (Fin.last m)) (Polynomial.C P) = _
  exact Polynomial.eval₂_C _ _

lemma eval_succ {m : ℕ} (z : Fin (m + 1) → K) (P : IterPoly K (m + 1)) :
    eval z P = (P.map (eval (Fin.init z))).eval (z (Fin.last m)) := by
  change Polynomial.eval₂ (eval (Fin.init z)) (z (Fin.last m)) P = _
  rw [Polynomial.eval_map]

@[simp]
lemma eval_C {m : ℕ} (z : Fin (m + 1) → K) (c : IterPoly K m) :
    eval z (Polynomial.C c) = eval (Fin.init z) c := by
  rw [eval_succ, Polynomial.map_C, Polynomial.eval_C]

@[simp]
lemma eval_X {m : ℕ} (z : Fin (m + 1) → K) :
    eval z (Polynomial.X : IterPoly K (m + 1)) = z (Fin.last m) := by
  rw [eval_succ, Polynomial.map_X, Polynomial.eval_X]

/-- 1-variable slice ring homomorphism fixing all coordinates of `z : Fin m → K` except `i`,
which becomes the indeterminate `Polynomial.X`. -/
noncomputable def slice : ∀ {m : ℕ}, (Fin m → K) → Fin m → (IterPoly K m →+* Polynomial K)
  | 0, _, i => Fin.elim0 i
  | m + 1, z, i =>
    if h : i = Fin.last m then
      Polynomial.mapRingHom (eval (Fin.init z))
    else
      let i' : Fin m := ⟨i.val, by
        have := i.isLt
        have : i.val ≠ m := fun heq => h (Fin.ext heq)
        omega⟩
      Polynomial.eval₂RingHom (slice (Fin.init z) i') (Polynomial.C (z (Fin.last m)))

lemma eval_slice {m : ℕ} (z : Fin m → K) (i : Fin m) (P : IterPoly K m) :
    (slice z i P).eval (z i) = eval z P := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp [slice]
    split_ifs with h
    · subst h
      rw [eval_succ]
      rfl
    · let i' : Fin m := ⟨i.val, by
        have := i.isLt
        have : i.val ≠ m := fun heq => h (Fin.ext heq)
        omega⟩
      have hzi : z i = (Fin.init z) i' := rfl
      rw [hzi]
      have hcomp : (Polynomial.evalRingHom (Fin.init z i')).comp
          (Polynomial.eval₂RingHom (slice (Fin.init z) i') (Polynomial.C (z (Fin.last m)))) =
          eval z := by
        ext : 1
        · ext c
          simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          exact (ih (Fin.init z) i' c).trans (eval_C z c).symm
        · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval_C]
          exact (eval_X z).symm
      exact DFunLike.congr_fun hcomp P

/-- Evaluated partial derivative `∂P/∂z_i (z) ∈ K` defined via the 1-variable slice. -/
noncomputable def pderivAt {m : ℕ} (z : Fin m → K) (i : Fin m) (P : IterPoly K m) : K :=
  (slice z i P).derivative.eval (z i)

/-- Evaluated gradient vector `∇P(z) : Fin m → K`. -/
noncomputable def gradAt {m : ℕ} (z : Fin m → K) (P : IterPoly K m) : Fin m → K :=
  fun i => pderivAt z i P

lemma gradAt_zero {m : ℕ} (z : Fin m → K) : gradAt z (0 : IterPoly K m) = 0 := by
  ext i
  simp [gradAt, pderivAt]

lemma gradAt_C {m : ℕ} (z : Fin (m + 1) → K) (P : IterPoly K m) (i : Fin m) :
    gradAt z (lift P) (Fin.castSucc i) = gradAt (Fin.init z) P i := by
  dsimp [gradAt, pderivAt, slice, lift]
  have hne : Fin.castSucc i ≠ Fin.last m := Fin.castSucc_ne_last i
  rw [if_neg hne]
  change (Polynomial.eval₂ (slice (Fin.init z) i) (Polynomial.C (z (Fin.last m)))
    (Polynomial.C P)).derivative.eval (z (Fin.castSucc i)) = _
  rw [Polynomial.eval₂_C]
  rfl

lemma gradAt_lift_last {m : ℕ} (z : Fin (m + 1) → K) (P : IterPoly K m) :
    gradAt z (lift P) (Fin.last m) = 0 := by
  dsimp [gradAt, pderivAt, slice, lift]
  rw [dif_pos rfl]
  change (Polynomial.map (eval (Fin.init z))
    (Polynomial.C P)).derivative.eval (z (Fin.last m)) = 0
  rw [Polynomial.map_C, Polynomial.derivative_C, Polynomial.eval_zero]

lemma gradAt_add {m : ℕ} (z : Fin m → K) (P Q : IterPoly K m) :
    gradAt z (P + Q) = gradAt z P + gradAt z Q := by
  ext i
  simp [gradAt, pderivAt, map_add, Polynomial.eval_add]

lemma gradAt_sub {m : ℕ} (z : Fin m → K) (P Q : IterPoly K m) :
    gradAt z (P - Q) = gradAt z P - gradAt z Q := by
  ext i
  simp [gradAt, pderivAt, map_sub, Polynomial.eval_sub]

lemma gradAt_mul {m : ℕ} (z : Fin m → K) (P Q : IterPoly K m) :
    gradAt z (P * Q) = eval z P • gradAt z Q + eval z Q • gradAt z P := by
  ext i
  dsimp [gradAt, pderivAt]
  rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_mul, eval_slice, eval_slice]
  simp [add_comm, mul_comm]

lemma gradAt_mul_of_eval_right_zero {m : ℕ} (z : Fin m → K) (P Q : IterPoly K m)
    (hQ : eval z Q = 0) :
    gradAt z (P * Q) = eval z P • gradAt z Q := by
  rw [gradAt_mul, hQ, zero_smul, add_zero]

lemma gradAt_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → IterPoly K m) (z : Fin m → K) :
    gradAt z (∑ x ∈ s, f x) = ∑ x ∈ s, gradAt z (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradAt_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, gradAt_add, ih, Finset.sum_insert ha]

/-- Constant embedding `K →+* IterPoly K m`. -/
noncomputable def constPoly : ∀ {m : ℕ}, K →+* IterPoly K m
  | 0 => RingHom.id K
  | _ + 1 => Polynomial.C.comp constPoly

@[simp]
lemma eval_constPoly {m : ℕ} (z : Fin m → K) (c : K) :
    eval z (constPoly c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change eval z (Polynomial.C (constPoly c)) = c
    rw [eval_C, ih]

@[simp]
lemma slice_constPoly {m : ℕ} (z : Fin m → K) (j : Fin m) (c : K) :
    slice z j (constPoly c) = Polynomial.C c := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    dsimp [slice, constPoly]
    split_ifs with h
    · rw [Polynomial.coe_mapRingHom, Polynomial.map_C, eval_constPoly]
    · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact ih _ _

@[simp]
lemma pderivAt_constPoly {m : ℕ} (z : Fin m → K) (j : Fin m) (c : K) :
    pderivAt z j (constPoly c) = 0 := by
  simp [pderivAt]

@[simp]
lemma gradAt_constPoly {m : ℕ} (z : Fin m → K) (c : K) :
    gradAt z (constPoly c) = 0 := by
  ext j
  simp [gradAt]

/-- The `i`-th coordinate variable as an element of `IterPoly K m`. -/
noncomputable def varPoly : ∀ {m : ℕ}, Fin m → IterPoly K m
  | 0, i => Fin.elim0 i
  | m + 1, i =>
    if h : i = Fin.last m then
      Polynomial.X
    else
      let i' : Fin m := ⟨i.val, by
        have := i.isLt
        have : i.val ≠ m := fun heq => h (Fin.ext heq)
        omega⟩
      lift (varPoly i')

@[simp]
lemma eval_varPoly {m : ℕ} (z : Fin m → K) (i : Fin m) :
    eval z (varPoly i) = z i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp [varPoly]
    split_ifs with h
    · subst h
      exact eval_X z
    · rw [eval_lift, ih]
      rfl

lemma pderivAt_X_last {m : ℕ} (z : Fin (m + 1) → K) :
    pderivAt z (Fin.last m) (Polynomial.X : IterPoly K (m + 1)) = 1 := by
  dsimp [pderivAt, slice]
  rw [dif_pos rfl]
  change (Polynomial.map (eval (Fin.init z)) Polynomial.X).derivative.eval (z (Fin.last m)) = 1
  rw [Polynomial.map_X, Polynomial.derivative_X, Polynomial.eval_one]

lemma pderivAt_X_ne_last {m : ℕ} (z : Fin (m + 1) → K) (j : Fin (m + 1)) (hj : j ≠ Fin.last m) :
    pderivAt z j (Polynomial.X : IterPoly K (m + 1)) = 0 := by
  dsimp [pderivAt, slice]
  rw [dif_neg hj]
  let j' : Fin m := ⟨j.val, by
    have := j.isLt
    have : j.val ≠ m := fun heq => hj (Fin.ext heq)
    omega⟩
  change (Polynomial.eval₂ (slice (Fin.init z) j') (Polynomial.C (z (Fin.last m)))
    Polynomial.X).derivative.eval (z j) = 0
  rw [Polynomial.eval₂_X, Polynomial.derivative_C, Polynomial.eval_zero]

@[simp]
lemma pderivAt_varPoly {m : ℕ} (z : Fin m → K) (j i : Fin m) :
    pderivAt z j (varPoly i) = if i = j then 1 else 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    dsimp [varPoly]
    by_cases hi : i = Fin.last m <;> by_cases hij : i = j
    · rw [dif_pos hi, if_pos hij]
      subst hi; subst hij
      exact pderivAt_X_last z
    · rw [dif_pos hi, if_neg hij]
      subst hi
      exact pderivAt_X_ne_last z j (Ne.symm hij)
    · rw [dif_neg hi, if_pos hij]
      let i' : Fin m := ⟨i.val, by
        have := i.isLt
        have : i.val ≠ m := fun heq => hi (Fin.ext heq)
        omega⟩
      have hjcast : Fin.castSucc i' = j := (Fin.ext rfl).trans hij
      rw [← hjcast]
      change gradAt z (lift (varPoly i')) (Fin.castSucc i') = 1
      rw [gradAt_C]
      change pderivAt (Fin.init z) i' (varPoly i') = 1
      rw [ih, if_pos rfl]
    · rw [dif_neg hi, if_neg hij]
      by_cases hj : j = Fin.last m
      · subst hj
        exact gradAt_lift_last z _
      · let i' : Fin m := ⟨i.val, by
          have := i.isLt
          have : i.val ≠ m := fun heq => hi (Fin.ext heq)
          omega⟩
        let j' : Fin m := ⟨j.val, by
          have := j.isLt
          have : j.val ≠ m := fun heq => hj (Fin.ext heq)
          omega⟩
        have hjcast : Fin.castSucc j' = j := Fin.ext rfl
        have hij' : i' ≠ j' := fun heq => hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val heq))
        rw [← hjcast]
        change gradAt z (lift (varPoly i')) (Fin.castSucc j') = 0
        rw [gradAt_C]
        change pderivAt (Fin.init z) j' (varPoly i') = 0
        rw [ih, if_neg hij']

/-- Recursive degree bound: `DegBound D P` means `P` has degree at most `D` in each of the
`m` variables. -/
def DegBound : ∀ {m : ℕ}, ℕ → IterPoly K m → Prop
  | 0, _, _ => True
  | _ + 1, D, P => P.natDegree ≤ D ∧ ∀ k : ℕ, DegBound D (P.coeff k)

lemma degBound_zero {m : ℕ} (D : ℕ) : DegBound D (0 : IterPoly K m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨by simp, fun k => ?_⟩
    rw [Polynomial.coeff_zero]
    exact ih

lemma degBound_mono {m : ℕ} {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) {P : IterPoly K m}
    (hP : DegBound D₁ P) : DegBound D₂ P := by
  induction m with
  | zero => trivial
  | succ m ih =>
    exact ⟨le_trans hP.1 h, fun k => ih (hP.2 k)⟩

lemma degBound_C {m : ℕ} {D : ℕ} {c : IterPoly K m} (hc : DegBound D c) :
    @DegBound K _ (m + 1) D (Polynomial.C c) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · exact degBound_zero D

lemma degBound_lift {m : ℕ} {D : ℕ} {c : IterPoly K m} (hc : DegBound D c) :
    DegBound D (lift c) :=
  degBound_C hc

lemma degBound_constPoly {m : ℕ} (D : ℕ) (c : K) :
    DegBound D (constPoly c : IterPoly K m) := by
  induction m with
  | zero => trivial
  | succ m ih => exact degBound_C ih

lemma degBound_one {m : ℕ} (D : ℕ) : DegBound D (1 : IterPoly K m) := by
  have h := degBound_constPoly (m := m) D (1 : K)
  rwa [map_one] at h

lemma degBound_X_pow {m : ℕ} {d D : ℕ} (hd : d ≤ D) :
    @DegBound K _ (m + 1) D ((Polynomial.X : IterPoly K (m + 1)) ^ d) := by
  refine ⟨le_trans (Polynomial.natDegree_X_pow_le d) hd, fun k => ?_⟩
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact degBound_one D
  · exact degBound_zero D

lemma degBound_varPoly {m : ℕ} {D : ℕ} (hD : 1 ≤ D) (i : Fin m) :
    DegBound D (varPoly i : IterPoly K m) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp [varPoly]
    split_ifs with h
    · simpa using degBound_X_pow (m := m) hD
    · exact degBound_lift (ih _)

lemma degBound_add {m : ℕ} {D : ℕ} {P Q : IterPoly K m}
    (hP : DegBound D P) (hQ : DegBound D Q) : DegBound D (P + Q) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨le_trans (Polynomial.natDegree_add_le P Q) (max_le hP.1 hQ.1), fun k => ?_⟩
    rw [Polynomial.coeff_add]
    exact ih (hP.2 k) (hQ.2 k)

lemma degBound_neg {m : ℕ} {D : ℕ} {P : IterPoly K m}
    (hP : DegBound D P) : DegBound D (-P) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨by rw [Polynomial.natDegree_neg]; exact hP.1, fun k => ?_⟩
    rw [Polynomial.coeff_neg]
    exact ih (hP.2 k)

lemma degBound_sub {m : ℕ} {D : ℕ} {P Q : IterPoly K m}
    (hP : DegBound D P) (hQ : DegBound D Q) : DegBound D (P - Q) := by
  rw [sub_eq_add_neg]
  exact degBound_add hP (degBound_neg hQ)

lemma degBound_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → IterPoly K m) (D : ℕ)
    (hf : ∀ x ∈ s, DegBound D (f x)) : DegBound D (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact degBound_zero D
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact degBound_add (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma degBound_mul {m : ℕ} {D₁ D₂ : ℕ} {P Q : IterPoly K m}
    (hP : DegBound D₁ P) (hQ : DegBound D₂ Q) : DegBound (D₁ + D₂) (P * Q) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨le_trans (Polynomial.natDegree_mul_le) ( add_le_add hP.1 hQ.1), fun k => ?_⟩
    rw [Polynomial.coeff_mul]
    exact degBound_sum _ _ (D₁ + D₂) (fun ij _ => ih (hP.2 ij.1) (hQ.2 ij.2))

lemma degBound_pow {m : ℕ} {D : ℕ} {P : IterPoly K m} (hP : DegBound D P) (n : ℕ) :
    DegBound (n * D) (P ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact degBound_one 0
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact degBound_mul ih hP

/- ### Single-Variable Pseudo-Remainder Elimination Step -/

/-- Remove the degree-`d` term of `P : IterPoly K (m + 1)`. -/
noncomputable def tailPoly {m : ℕ} (P : IterPoly K (m + 1)) (d : ℕ) : IterPoly K (m + 1) :=
  P - Polynomial.C (P.coeff d) * Polynomial.X ^ d

lemma natDegree_tailPoly_le {m : ℕ} {P : IterPoly K (m + 1)} {d : ℕ}
    (hP : P.natDegree ≤ d + 1) :
    (tailPoly P (d + 1)).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  dsimp [tailPoly]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hEq : N = d + 1
  · subst hEq
    simp
  · have hgt : d + 1 < N := by omega
    rw [if_neg hEq, mul_zero, sub_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt)

lemma degBound_coeff_tailPoly {m : ℕ} {D : ℕ} {P : IterPoly K (m + 1)}
    (hP : ∀ k : ℕ, DegBound D (P.coeff k)) (d k : ℕ) :
    DegBound D ((tailPoly P d).coeff k) := by
  dsimp [tailPoly]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs
  · rw [mul_one]
    exact degBound_sub (hP k) (hP d)
  · rw [mul_zero, sub_zero]
    exact hP k

lemma eval_tailPoly_eq_zero {m : ℕ} {z : Fin (m + 1) → K} {P : IterPoly K (m + 1)} {d : ℕ}
    (hP : eval z P = 0) (hc : eval (Fin.init z) (P.coeff d) = 0) :
    eval z (tailPoly P d) = 0 := by
  dsimp [tailPoly]
  rw [map_sub, map_mul, eval_C, hc, zero_mul, sub_zero, hP]

lemma gradAt_eq_tailPoly_add {m : ℕ} {z : Fin (m + 1) → K} {P : IterPoly K (m + 1)} {d : ℕ}
    (hc : eval (Fin.init z) (P.coeff d) = 0) :
    gradAt z P = gradAt z (tailPoly P d) +
      eval z ((Polynomial.X : IterPoly K (m + 1)) ^ d) • gradAt z (lift (P.coeff d)) := by
  have hdecomp : P = tailPoly P d + (Polynomial.X : IterPoly K (m + 1)) ^ d * lift (P.coeff d) := by
    dsimp [tailPoly, lift]
    ring
  conv_lhs => rw [hdecomp]
  rw [gradAt_add, gradAt_mul_of_eval_right_zero]
  rw [eval_lift, hc]

/-- Pseudo-remainder eliminating the degree-`d_B` term of `B` using the degree-`d_A` term of `A`. -/
noncomputable def pseudoRem {m : ℕ} (A : IterPoly K (m + 1)) (d_A : ℕ)
    (B : IterPoly K (m + 1)) (d_B : ℕ) : IterPoly K (m + 1) :=
  Polynomial.C (A.coeff d_A) * B -
    Polynomial.C (B.coeff d_B) * (A * Polynomial.X ^ (d_B - d_A))

lemma natDegree_pseudoRem_le {m : ℕ} {A B : IterPoly K (m + 1)} {d_A d_B : ℕ}
    (hle : d_A ≤ d_B + 1) (hA : A.natDegree ≤ d_A) (hB : B.natDegree ≤ d_B + 1) :
    (pseudoRem A d_A B (d_B + 1)).natDegree ≤ d_B := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  dsimp [pseudoRem]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow']
  have hs : d_B + 1 - d_A ≤ N := by omega
  rw [if_pos hs]
  by_cases hEq : N = d_B + 1
  · subst hEq
    have hsub : d_B + 1 - (d_B + 1 - d_A) = d_A := by omega
    rw [hsub, mul_comm, sub_self]
  · have hgtB : d_B + 1 < N := by omega
    have hgtA : d_A < N - (d_B + 1 - d_A) := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hgtB),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA hgtA),
      mul_zero, mul_zero, sub_zero]

lemma degBound_coeff_pseudoRem {m : ℕ} {D : ℕ} {A B : IterPoly K (m + 1)} {d_A d_B : ℕ}
    (hA : ∀ k : ℕ, DegBound D (A.coeff k)) (hB : ∀ k : ℕ, DegBound D (B.coeff k)) (k : ℕ) :
    DegBound (D + D) ((pseudoRem A d_A B d_B).coeff k) := by
  dsimp [pseudoRem]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow']
  refine degBound_sub (degBound_mul (hA d_A) (hB k)) (degBound_mul (hB d_B) ?_)
  split_ifs
  · exact hA _
  · exact degBound_zero D

lemma eval_pseudoRem_eq_zero {m : ℕ} {z : Fin (m + 1) → K} {A B : IterPoly K (m + 1)}
    {d_A d_B : ℕ} (hA : eval z A = 0) (hB : eval z B = 0) :
    eval z (pseudoRem A d_A B d_B) = 0 := by
  dsimp [pseudoRem]
  rw [map_sub, map_mul, hB, mul_zero, map_mul, map_mul, hA, zero_mul, mul_zero, sub_zero]

lemma gradAt_eq_of_pseudoRem {K : Type u} [Field K] {m : ℕ} {z : Fin (m + 1) → K}
    {A B : IterPoly K (m + 1)} {d_A d_B : ℕ}
    (hA : eval z A = 0) (hB : eval z B = 0) (hcA : eval (Fin.init z) (A.coeff d_A) ≠ 0) :
    gradAt z B =
      (eval (Fin.init z) (A.coeff d_A))⁻¹ • gradAt z (pseudoRem A d_A B d_B) +
      ((eval (Fin.init z) (A.coeff d_A))⁻¹ *
        eval z (Polynomial.C (B.coeff d_B) * (Polynomial.X : IterPoly K (m + 1)) ^ (d_B - d_A))) •
        gradAt z A := by
  have h1 : pseudoRem A d_A B d_B =
      Polynomial.C (A.coeff d_A) * B -
      (Polynomial.C (B.coeff d_B) * (Polynomial.X : IterPoly K (m + 1)) ^ (d_B - d_A)) * A := by
    dsimp [pseudoRem]
    ring
  have hgrad : gradAt z (pseudoRem A d_A B d_B) =
      eval (Fin.init z) (A.coeff d_A) • gradAt z B -
      eval z (Polynomial.C (B.coeff d_B) * (Polynomial.X : IterPoly K (m + 1)) ^ (d_B - d_A)) •
        gradAt z A := by
    rw [h1, gradAt_sub, gradAt_mul_of_eval_right_zero z _ B hB,
      gradAt_mul_of_eval_right_zero z _ A hA, eval_C]
  rw [hgrad, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hcA, one_smul, sub_add_cancel]

/-- Weight of a formal-degree polynomial list `ps`: `∑_{(P, d) ∈ ps} (d + 1)`.
Decreases by `1` on every step of `elimVar`. -/
def weight {m : ℕ} (ps : List (IterPoly K (m + 1) × ℕ)) : ℕ :=
  (ps.map (fun pd => pd.2 + 1)).sum

@[simp]
lemma weight_nil {m : ℕ} : weight ([] : List (IterPoly K (m + 1) × ℕ)) = 0 := rfl

@[simp]
lemma weight_cons {m : ℕ} (P : IterPoly K (m + 1)) (d : ℕ)
    (rest : List (IterPoly K (m + 1) × ℕ)) :
    weight ((P, d) :: rest) = (d + 1) + weight rest := rfl

/-- Single-variable pseudo-remainder elimination tree for the top variable `X_m`. -/
noncomputable def elimVar {m : ℕ} :
    ℕ → List (IterPoly K m) → List (IterPoly K (m + 1) × ℕ) →
      List (List (IterPoly K m) × Option (IterPoly K (m + 1) × ℕ))
  | 0, cs, _ => [(cs, none)]
  | _ + 1, cs, [] => [(cs, none)]
  | fuel + 1, cs, (P, 0) :: rest =>
    elimVar fuel (P.coeff 0 :: cs) rest
  | fuel + 1, cs, [(P, d + 1)] =>
    (cs, some (P, d + 1)) ::
      elimVar fuel (P.coeff (d + 1) :: cs) [(tailPoly P (d + 1), d)]
  | fuel + 1, cs, (P₁, d₁ + 1) :: (P₂, 0) :: rest =>
    elimVar fuel (P₂.coeff 0 :: cs) ((P₁, d₁ + 1) :: rest)
  | fuel + 1, cs, (P₁, d₁ + 1) :: (P₂, d₂ + 1) :: rest =>
    if d₁ ≤ d₂ then
      elimVar fuel (P₁.coeff (d₁ + 1) :: cs) ((tailPoly P₁ (d₁ + 1), d₁) :: (P₂, d₂ + 1) :: rest) ++
        elimVar fuel cs ((P₁, d₁ + 1) :: (pseudoRem P₁ (d₁ + 1) P₂ (d₂ + 1), d₂) :: rest)
    else
      elimVar fuel (P₂.coeff (d₂ + 1) :: cs) ((tailPoly P₂ (d₂ + 1), d₂) :: (P₁, d₁ + 1) :: rest) ++
        elimVar fuel cs ((P₂, d₂ + 1) :: (pseudoRem P₂ (d₂ + 1) P₁ (d₁ + 1), d₁) :: rest)

lemma elimVar_length_le {m : ℕ} (fuel : ℕ) (cs : List (IterPoly K m))
    (ps : List (IterPoly K (m + 1) × ℕ)) :
    (elimVar fuel cs ps).length ≤ 2 ^ fuel := by
  induction fuel generalizing cs ps with
  | zero => simp [elimVar]
  | succ fuel ih =>
    rcases ps with _ | ⟨⟨P₁, _ | d₁⟩, rest₁⟩
    · simp only [elimVar, List.length_singleton]
      exact Nat.one_le_two_pow
    · dsimp [elimVar]
      exact le_trans (ih _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ fuel))
    · rcases rest₁ with _ | ⟨⟨P₂, _ | d₂⟩, rest⟩
      · dsimp [elimVar]
        have h1 := ih (P₁.coeff (d₁ + 1) :: cs) [(tailPoly P₁ (d₁ + 1), d₁)]
        have h2 : 1 ≤ 2 ^ fuel := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      · dsimp [elimVar]
        exact le_trans (ih _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ fuel))
      · dsimp [elimVar]
        split_ifs
        · rw [List.length_append, Nat.pow_succ]
          have h1 := ih (P₁.coeff (d₁ + 1) :: cs) ((tailPoly P₁ (d₁ + 1), d₁) :: (P₂, d₂ + 1) :: rest)
          have h2 := ih cs ((P₁, d₁ + 1) :: (pseudoRem P₁ (d₁ + 1) P₂ (d₂ + 1), d₂) :: rest)
          omega
        · rw [List.length_append, Nat.pow_succ]
          have h1 := ih (P₂.coeff (d₂ + 1) :: cs) ((tailPoly P₂ (d₂ + 1), d₂) :: (P₁, d₁ + 1) :: rest)
          have h2 := ih cs ((P₂, d₂ + 1) :: (pseudoRem P₂ (d₂ + 1) P₁ (d₁ + 1), d₁) :: rest)
          omega

lemma elimVar_bounds {m : ℕ} (fuel D B : ℕ) (cs : List (IterPoly K m))
    (ps : List (IterPoly K (m + 1) × ℕ))
    (hcs : ∀ c ∈ cs, DegBound D c)
    (hps : ∀ pd ∈ ps, pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ B ∧ ∀ k : ℕ, DegBound D (pd.1.coeff k))
    {cs' : List (IterPoly K m)} {piv : Option (IterPoly K (m + 1) × ℕ)}
    (hmem : (cs', piv) ∈ elimVar fuel cs ps) :
    cs'.length ≤ cs.length + fuel ∧
      (∀ c ∈ cs', DegBound (2 ^ fuel * D) c) ∧
      (∀ A d_A, piv = some (A, d_A) → 1 ≤ d_A ∧ d_A ≤ B ∧ A.natDegree ≤ d_A) := by
  induction fuel generalizing D cs ps with
  | zero =>
    simp only [elimVar, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    refine ⟨by omega, ?_, by simp⟩
    intro c hc
    rw [pow_zero, one_mul]
    exact hcs c hc
  | succ fuel ih =>
    have hpow : 2 ^ fuel * (2 * D) = 2 ^ (fuel + 1) * D := by ring
    have hmono : ∀ {Q : IterPoly K m}, DegBound D Q → DegBound (2 * D) Q :=
      fun hQ => degBound_mono (by omega) hQ
    rcases ps with _ | ⟨⟨P₁, _ | d₁⟩, rest₁⟩
    · simp only [elimVar, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨by omega, fun c hc => degBound_mono (by
        have : 1 ≤ 2 ^ (fuel + 1) := Nat.one_le_two_pow
        exact Nat.le_mul_of_pos_left D (by omega)) (hcs c hc), by simp⟩
    · dsimp [elimVar] at hmem
      have hP₁ := hps (P₁, 0) List.mem_cons_self
      have hcs1 : ∀ c ∈ P₁.coeff 0 :: cs, DegBound (2 * D) c := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hmono (hP₁.2.2 0)
        · exact hmono (hcs c hc)
      have hps1 : ∀ pd ∈ rest₁,
          pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ B ∧ ∀ k : ℕ, DegBound (2 * D) (pd.1.coeff k) := by
        intro pd hpd
        have h := hps pd (List.mem_cons_of_mem _ hpd)
        exact ⟨h.1, h.2.1, fun k => hmono (h.2.2 k)⟩
      obtain ⟨hlen, hdeg, hpiv⟩ := ih (2 * D) (P₁.coeff 0 :: cs) rest₁ hcs1 hps1 hmem
      rw [hpow] at hdeg
      exact ⟨by simp at hlen; omega, hdeg, hpiv⟩
    · rcases rest₁ with _ | ⟨⟨P₂, _ | d₂⟩, rest⟩
      · dsimp [elimVar] at hmem
        have hP₁ := hps (P₁, d₁ + 1) List.mem_cons_self
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.injEq _ _ _ _ |>.mp hhead with ⟨rfl, rfl⟩
          refine ⟨by omega, fun c hc => degBound_mono (by
            have : 1 ≤ 2 ^ (fuel + 1) := Nat.one_le_two_pow
            exact Nat.le_mul_of_pos_left D (by omega)) (hcs c hc), ?_⟩
          intro A d_A hEq
          injection hEq with hEq
          rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
          exact ⟨by omega, hP₁.2.1, hP₁.1⟩
        · have hcs1 : ∀ c ∈ P₁.coeff (d₁ + 1) :: cs, DegBound (2 * D) c := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hmono (hP₁.2.2 (d₁ + 1))
            · exact hmono (hcs c hc)
          have hps1 : ∀ pd ∈ [(tailPoly P₁ (d₁ + 1), d₁)],
              pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ B ∧ ∀ k : ℕ, DegBound (2 * D) (pd.1.coeff k) := by
            intro pd hpd
            rcases List.mem_singleton.mp hpd with rfl
            exact ⟨natDegree_tailPoly_le hP₁.1, by omega,
              fun k => hmono (degBound_coeff_tailPoly hP₁.2.2 (d₁ + 1) k)⟩
          obtain ⟨hlen, hdeg, hpiv⟩ := ih (2 * D) _ _ hcs1 hps1 htail
          rw [hpow] at hdeg
          exact ⟨by simp at hlen; omega, hdeg, hpiv⟩
      · dsimp [elimVar] at hmem
        have hP₁ := hps (P₁, d₁ + 1) List.mem_cons_self
        have hP₂ := hps (P₂, 0) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hcs1 : ∀ c ∈ P₂.coeff 0 :: cs, DegBound (2 * D) c := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hmono (hP₂.2.2 0)
          · exact hmono (hcs c hc)
        have hps1 : ∀ pd ∈ (P₁, d₁ + 1) :: rest,
            pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ B ∧ ∀ k : ℕ, DegBound (2 * D) (pd.1.coeff k) := by
          intro pd hpd
          rcases List.mem_cons.mp hpd with rfl | hpd
          · exact ⟨hP₁.1, hP₁.2.1, fun k => hmono (hP₁.2.2 k)⟩
          · have h := hps pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
            exact ⟨h.1, h.2.1, fun k => hmono (h.2.2 k)⟩
        obtain ⟨hlen, hdeg, hpiv⟩ := ih (2 * D) _ _ hcs1 hps1 hmem
        rw [hpow] at hdeg
        exact ⟨by simp at hlen; omega, hdeg, hpiv⟩
      · dsimp [elimVar] at hmem
        have hP₁ := hps (P₁, d₁ + 1) List.mem_cons_self
        have hP₂ := hps (P₂, d₂ + 1) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrest : ∀ pd ∈ rest,
            pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ B ∧ ∀ k : ℕ, DegBound (2 * D) (pd.1.coeff k) := by
          intro pd hpd
          have h := hps pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
          exact ⟨h.1, h.2.1, fun k => hmono (h.2.2 k)⟩
        split_ifs at hmem with hdle
        · rcases List.mem_append.mp hmem with hmem1 | hmem2
          · have hcs1 : ∀ c ∈ P₁.coeff (d₁ + 1) :: cs, DegBound (2 * D) c := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · exact hmono (hP₁.2.2 (d₁ + 1))
              · exact hmono (hcs c hc)
            have hps1 : ∀ pd ∈ (tailPoly P₁ (d₁ + 1), d₁) :: (P₂, d₂ + 1) :: rest,
                pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ B ∧ ∀ k : ℕ, DegBound (2 * D) (pd.1.coeff k) := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact ⟨natDegree_tailPoly_le hP₁.1, by omega,
                  fun k => hmono (degBound_coeff_tailPoly hP₁.2.2 (d₁ + 1) k)⟩
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact ⟨hP₂.1, hP₂.2.1, fun k => hmono (hP₂.2.2 k)⟩
                · exact hrest pd hpd
            obtain ⟨hlen, hdeg, hpiv⟩ := ih (2 * D) _ _ hcs1 hps1 hmem1
            rw [hpow] at hdeg
            exact ⟨by simp at hlen; omega, hdeg, hpiv⟩
          · have hcs1 : ∀ c ∈ cs, DegBound (2 * D) c := fun c hc => hmono (hcs c hc)
            have hps1 : ∀ pd ∈ (P₁, d₁ + 1) :: (pseudoRem P₁ (d₁ + 1) P₂ (d₂ + 1), d₂) :: rest,
                pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ B ∧ ∀ k : ℕ, DegBound (2 * D) (pd.1.coeff k) := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact ⟨hP₁.1, hP₁.2.1, fun k => hmono (hP₁.2.2 k)⟩
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · refine ⟨natDegree_pseudoRem_le (by omega) hP₁.1 hP₂.1, by omega, fun k => ?_⟩
                  rw [two_mul]
                  exact degBound_coeff_pseudoRem hP₁.2.2 hP₂.2.2 k
                · exact hrest pd hpd
            obtain ⟨hlen, hdeg, hpiv⟩ := ih (2 * D) _ _ hcs1 hps1 hmem2
            rw [hpow] at hdeg
            exact ⟨by omega, hdeg, hpiv⟩
        · rcases List.mem_append.mp hmem with hmem1 | hmem2
          · have hcs1 : ∀ c ∈ P₂.coeff (d₂ + 1) :: cs, DegBound (2 * D) c := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · exact hmono (hP₂.2.2 (d₂ + 1))
              · exact hmono (hcs c hc)
            have hps1 : ∀ pd ∈ (tailPoly P₂ (d₂ + 1), d₂) :: (P₁, d₁ + 1) :: rest,
                pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ B ∧ ∀ k : ℕ, DegBound (2 * D) (pd.1.coeff k) := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact ⟨natDegree_tailPoly_le hP₂.1, by omega,
                  fun k => hmono (degBound_coeff_tailPoly hP₂.2.2 (d₂ + 1) k)⟩
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact ⟨hP₁.1, hP₁.2.1, fun k => hmono (hP₁.2.2 k)⟩
                · exact hrest pd hpd
            obtain ⟨hlen, hdeg, hpiv⟩ := ih (2 * D) _ _ hcs1 hps1 hmem1
            rw [hpow] at hdeg
            exact ⟨by simp at hlen; omega, hdeg, hpiv⟩
          · have hcs1 : ∀ c ∈ cs, DegBound (2 * D) c := fun c hc => hmono (hcs c hc)
            have hps1 : ∀ pd ∈ (P₂, d₂ + 1) :: (pseudoRem P₂ (d₂ + 1) P₁ (d₁ + 1), d₁) :: rest,
                pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ B ∧ ∀ k : ℕ, DegBound (2 * D) (pd.1.coeff k) := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact ⟨hP₂.1, hP₂.2.1, fun k => hmono (hP₂.2.2 k)⟩
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · refine ⟨natDegree_pseudoRem_le (by omega) hP₂.1 hP₁.1, by omega, fun k => ?_⟩
                  rw [two_mul]
                  exact degBound_coeff_pseudoRem hP₂.2.2 hP₁.2.2 k
                · exact hrest pd hpd
            obtain ⟨hlen, hdeg, hpiv⟩ := ih (2 * D) _ _ hcs1 hps1 hmem2
            rw [hpow] at hdeg
            exact ⟨by omega, hdeg, hpiv⟩

/-- Set of gradient vectors at `z` associated with a state `(cs, ps)`. -/
def stateGrads {m : ℕ} (z : Fin (m + 1) → K) (cs : List (IterPoly K m))
    (ps : List (IterPoly K (m + 1) × ℕ)) : Set (Fin (m + 1) → K) :=
  { v | (∃ c ∈ cs, v = gradAt z (lift c)) ∨ (∃ pd ∈ ps, v = gradAt z pd.1) }

/-- Set of gradient vectors at `z` associated with a leaf `(cs', piv)`. -/
def leafGrads {m : ℕ} (z : Fin (m + 1) → K) (cs' : List (IterPoly K m))
    (piv : Option (IterPoly K (m + 1) × ℕ)) : Set (Fin (m + 1) → K) :=
  { v | (∃ c ∈ cs', v = gradAt z (lift c)) ∨ (∃ pd, piv = some pd ∧ v = gradAt z pd.1) }

lemma span_trans_subset {V : Type*} [AddCommGroup V] [Module K V]
    {S₁ S₂ S₃ : Set V} (h12 : S₁ ⊆ Submodule.span K S₂)
    (h23 : S₂ ⊆ Submodule.span K S₃) :
    S₁ ⊆ Submodule.span K S₃ :=
  fun _ hx => Submodule.span_le.mpr h23 (h12 hx)

lemma elimVar_spec {K : Type u} [Field K] {m : ℕ} (fuel : ℕ) (z : Fin (m + 1) → K)
    (cs : List (IterPoly K m)) (ps : List (IterPoly K (m + 1) × ℕ))
    (hw : weight ps ≤ fuel)
    (hdeg : ∀ pd ∈ ps, pd.1.natDegree ≤ pd.2)
    (hcs : ∀ c ∈ cs, eval (Fin.init z) c = 0)
    (hps : ∀ pd ∈ ps, eval z pd.1 = 0) :
    ∃ cs' piv, (cs', piv) ∈ elimVar fuel cs ps ∧
      (∀ c ∈ cs', eval (Fin.init z) c = 0) ∧
      (∀ A d_A, piv = some (A, d_A) → eval z A = 0 ∧ eval (Fin.init z) (A.coeff d_A) ≠ 0) ∧
      stateGrads z cs ps ⊆ Submodule.span K (leafGrads z cs' piv) := by
  induction fuel generalizing cs ps with
  | zero =>
    rcases ps with _ | ⟨⟨P₁, d₁⟩, rest⟩
    · refine ⟨cs, none, by simp [elimVar], hcs, by simp, ?_⟩
      intro v hv
      apply Submodule.subset_span
      rcases hv with ⟨c, hc, rfl⟩ | ⟨pd, hpd, _⟩
      · exact Or.inl ⟨c, hc, rfl⟩
      · cases hpd
    · simp [weight] at hw
  | succ fuel ih =>
    rcases ps with _ | ⟨⟨P₁, _ | d₁⟩, rest₁⟩
    · refine ⟨cs, none, by simp [elimVar], hcs, by simp, ?_⟩
      intro v hv
      apply Submodule.subset_span
      rcases hv with ⟨c, hc, rfl⟩ | ⟨pd, hpd, _⟩
      · exact Or.inl ⟨c, hc, rfl⟩
      · cases hpd
    · dsimp [elimVar]
      have hP₁_deg : P₁.natDegree ≤ 0 := hdeg (P₁, 0) List.mem_cons_self
      have hP₁_eq : P₁ = lift (P₁.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hP₁_deg
      have hP₁_zero : eval (Fin.init z) (P₁.coeff 0) = 0 := by
        rw [← eval_lift z, ← hP₁_eq]
        exact hps (P₁, 0) List.mem_cons_self
      have hw1 : weight rest₁ ≤ fuel := by simp [weight] at hw ⊢; omega
      have hdeg1 : ∀ pd ∈ rest₁, pd.1.natDegree ≤ pd.2 :=
        fun pd hpd => hdeg pd (List.mem_cons_of_mem _ hpd)
      have hcs1 : ∀ c ∈ P₁.coeff 0 :: cs, eval (Fin.init z) c = 0 := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hP₁_zero
        · exact hcs c hc
      have hps1 : ∀ pd ∈ rest₁, eval z pd.1 = 0 :=
        fun pd hpd => hps pd (List.mem_cons_of_mem _ hpd)
      obtain ⟨cs', piv, hmem, hcs', hpiv', hspan⟩ := ih (P₁.coeff 0 :: cs) rest₁ hw1 hdeg1 hcs1 hps1
      refine ⟨cs', piv, hmem, hcs', hpiv', span_trans_subset ?_ hspan⟩
      intro v hv
      apply Submodule.subset_span
      rcases hv with ⟨c, hc, rfl⟩ | ⟨pd, hpd, rfl⟩
      · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, rfl⟩
      · rcases List.mem_cons.mp hpd with rfl | hpd
        · exact Or.inl ⟨P₁.coeff 0, List.mem_cons_self, by rw [← hP₁_eq]⟩
        · exact Or.inr ⟨pd, hpd, rfl⟩
    · rcases rest₁ with _ | ⟨⟨P₂, _ | d₂⟩, rest⟩
      · dsimp [elimVar]
        have hP₁_deg : P₁.natDegree ≤ d₁ + 1 := hdeg (P₁, d₁ + 1) List.mem_cons_self
        have hP₁_zero : eval z P₁ = 0 := hps (P₁, d₁ + 1) List.mem_cons_self
        by_cases hc : eval (Fin.init z) (P₁.coeff (d₁ + 1)) = 0
        · have hw1 : weight [(tailPoly P₁ (d₁ + 1), d₁)] ≤ fuel := by
            simp [weight] at hw ⊢; omega
          have hdeg1 : ∀ pd ∈ [(tailPoly P₁ (d₁ + 1), d₁)], pd.1.natDegree ≤ pd.2 := by
            intro pd hpd
            rcases List.mem_singleton.mp hpd with rfl
            exact natDegree_tailPoly_le hP₁_deg
          have hcs1 : ∀ c ∈ P₁.coeff (d₁ + 1) :: cs, eval (Fin.init z) c = 0 := by
            intro c hcm
            rcases List.mem_cons.mp hcm with rfl | hcm
            · exact hc
            · exact hcs c hcm
          have hps1 : ∀ pd ∈ [(tailPoly P₁ (d₁ + 1), d₁)], eval z pd.1 = 0 := by
            intro pd hpd
            rcases List.mem_singleton.mp hpd with rfl
            exact eval_tailPoly_eq_zero hP₁_zero hc
          obtain ⟨cs', piv, hmem, hcs', hpiv', hspan⟩ := ih _ _ hw1 hdeg1 hcs1 hps1
          refine ⟨cs', piv, List.mem_cons_of_mem _ hmem, hcs', hpiv', span_trans_subset ?_ hspan⟩
          intro v hv
          rcases hv with ⟨c, hcm, rfl⟩ | ⟨pd, hpd, rfl⟩
          · exact Submodule.subset_span (Or.inl ⟨c, List.mem_cons_of_mem _ hcm, rfl⟩)
          · rcases List.mem_singleton.mp hpd with rfl
            rw [gradAt_eq_tailPoly_add hc]
            refine Submodule.add_mem _ (Submodule.subset_span (Or.inr ⟨(tailPoly P₁ (d₁ + 1), d₁),
              List.mem_singleton.mpr rfl, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span
              (Or.inl ⟨P₁.coeff (d₁ + 1), List.mem_cons_self, rfl⟩)))
        · refine ⟨cs, some (P₁, d₁ + 1), List.mem_cons_self, hcs, ?_, ?_⟩
          · intro A d_A hEq
            injection hEq with hEq
            rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
            exact ⟨hP₁_zero, hc⟩
          · intro v hv
            apply Submodule.subset_span
            rcases hv with ⟨c, hcm, rfl⟩ | ⟨pd, hpd, rfl⟩
            · exact Or.inl ⟨c, hcm, rfl⟩
            · rcases List.mem_singleton.mp hpd with rfl
              exact Or.inr ⟨(P₁, d₁ + 1), rfl, rfl⟩
      · dsimp [elimVar]
        have hP₂_deg : P₂.natDegree ≤ 0 :=
          hdeg (P₂, 0) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hP₂_eq : P₂ = lift (P₂.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hP₂_deg
        have hP₂_zero : eval (Fin.init z) (P₂.coeff 0) = 0 := by
          rw [← eval_lift z, ← hP₂_eq]
          exact hps (P₂, 0) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hw1 : weight ((P₁, d₁ + 1) :: rest) ≤ fuel := by
          simp [weight] at hw ⊢; omega
        have hdeg1 : ∀ pd ∈ (P₁, d₁ + 1) :: rest, pd.1.natDegree ≤ pd.2 := by
          intro pd hpd
          rcases List.mem_cons.mp hpd with rfl | hpd
          · exact hdeg _ List.mem_cons_self
          · exact hdeg pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
        have hcs1 : ∀ c ∈ P₂.coeff 0 :: cs, eval (Fin.init z) c = 0 := by
          intro c hcm
          rcases List.mem_cons.mp hcm with rfl | hcm
          · exact hP₂_zero
          · exact hcs c hcm
        have hps1 : ∀ pd ∈ (P₁, d₁ + 1) :: rest, eval z pd.1 = 0 := by
          intro pd hpd
          rcases List.mem_cons.mp hpd with rfl | hpd
          · exact hps _ List.mem_cons_self
          · exact hps pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
        obtain ⟨cs', piv, hmem, hcs', hpiv', hspan⟩ := ih _ _ hw1 hdeg1 hcs1 hps1
        refine ⟨cs', piv, hmem, hcs', hpiv', span_trans_subset ?_ hspan⟩
        intro v hv
        apply Submodule.subset_span
        rcases hv with ⟨c, hcm, rfl⟩ | ⟨pd, hpd, rfl⟩
        · exact Or.inl ⟨c, List.mem_cons_of_mem _ hcm, rfl⟩
        · rcases List.mem_cons.mp hpd with rfl | hpd
          · exact Or.inr ⟨(P₁, d₁ + 1), List.mem_cons_self, rfl⟩
          · rcases List.mem_cons.mp hpd with rfl | hpd
            · exact Or.inl ⟨P₂.coeff 0, List.mem_cons_self, by rw [← hP₂_eq]⟩
            · exact Or.inr ⟨pd, List.mem_cons_of_mem _ hpd, rfl⟩
      · dsimp [elimVar]
        have hP₁_deg : P₁.natDegree ≤ d₁ + 1 := hdeg (P₁, d₁ + 1) List.mem_cons_self
        have hP₂_deg : P₂.natDegree ≤ d₂ + 1 :=
          hdeg (P₂, d₂ + 1) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hP₁_zero : eval z P₁ = 0 := hps (P₁, d₁ + 1) List.mem_cons_self
        have hP₂_zero : eval z P₂ = 0 :=
          hps (P₂, d₂ + 1) (List.mem_cons_of_mem _ List.mem_cons_self)
        split_ifs with hdle
        · by_cases hc₁ : eval (Fin.init z) (P₁.coeff (d₁ + 1)) = 0
          · have hw1 : weight ((tailPoly P₁ (d₁ + 1), d₁) :: (P₂, d₂ + 1) :: rest) ≤ fuel := by
              simp [weight] at hw ⊢; omega
            have hdeg1 : ∀ pd ∈ (tailPoly P₁ (d₁ + 1), d₁) :: (P₂, d₂ + 1) :: rest,
                pd.1.natDegree ≤ pd.2 := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact natDegree_tailPoly_le hP₁_deg
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact hP₂_deg
                · exact hdeg pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
            have hcs1 : ∀ c ∈ P₁.coeff (d₁ + 1) :: cs, eval (Fin.init z) c = 0 := by
              intro c hcm
              rcases List.mem_cons.mp hcm with rfl | hcm
              · exact hc₁
              · exact hcs c hcm
            have hps1 : ∀ pd ∈ (tailPoly P₁ (d₁ + 1), d₁) :: (P₂, d₂ + 1) :: rest,
                eval z pd.1 = 0 := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact eval_tailPoly_eq_zero hP₁_zero hc₁
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact hP₂_zero
                · exact hps pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
            obtain ⟨cs', piv, hmem, hcs', hpiv', hspan⟩ := ih _ _ hw1 hdeg1 hcs1 hps1
            refine ⟨cs', piv, List.mem_append_left _ hmem, hcs', hpiv', span_trans_subset ?_ hspan⟩
            intro v hv
            rcases hv with ⟨c, hcm, rfl⟩ | ⟨pd, hpd, rfl⟩
            · exact Submodule.subset_span (Or.inl ⟨c, List.mem_cons_of_mem _ hcm, rfl⟩)
            · rcases List.mem_cons.mp hpd with rfl | hpd
              · rw [gradAt_eq_tailPoly_add hc₁]
                refine Submodule.add_mem _ (Submodule.subset_span (Or.inr ⟨_,
                  List.mem_cons_self, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span
                  (Or.inl ⟨P₁.coeff (d₁ + 1), List.mem_cons_self, rfl⟩)))
              · exact Submodule.subset_span (Or.inr ⟨pd, List.mem_cons_of_mem _ hpd, rfl⟩)
          · have hw1 : weight ((P₁, d₁ + 1) :: (pseudoRem P₁ (d₁ + 1) P₂ (d₂ + 1), d₂) :: rest) ≤
                fuel := by simp [weight] at hw ⊢; omega
            have hdeg1 : ∀ pd ∈ (P₁, d₁ + 1) :: (pseudoRem P₁ (d₁ + 1) P₂ (d₂ + 1), d₂) :: rest,
                pd.1.natDegree ≤ pd.2 := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact hP₁_deg
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact natDegree_pseudoRem_le (by omega) hP₁_deg hP₂_deg
                · exact hdeg pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
            have hps1 : ∀ pd ∈ (P₁, d₁ + 1) :: (pseudoRem P₁ (d₁ + 1) P₂ (d₂ + 1), d₂) :: rest,
                eval z pd.1 = 0 := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact hP₁_zero
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact eval_pseudoRem_eq_zero hP₁_zero hP₂_zero
                · exact hps pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
            obtain ⟨cs', piv, hmem, hcs', hpiv', hspan⟩ := ih _ _ hw1 hdeg1 hcs hps1
            refine ⟨cs', piv, List.mem_append_right _ hmem, hcs', hpiv', span_trans_subset ?_ hspan⟩
            intro v hv
            rcases hv with ⟨c, hcm, rfl⟩ | ⟨pd, hpd, rfl⟩
            · exact Submodule.subset_span (Or.inl ⟨c, hcm, rfl⟩)
            · rcases List.mem_cons.mp hpd with rfl | hpd
              · exact Submodule.subset_span (Or.inr ⟨(P₁, d₁ + 1), List.mem_cons_self, rfl⟩)
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · rw [gradAt_eq_of_pseudoRem hP₁_zero hP₂_zero hc₁]
                  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
                    (Or.inr ⟨(pseudoRem P₁ (d₁ + 1) P₂ (d₂ + 1), d₂),
                      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)))
                    (Submodule.smul_mem _ _ (Submodule.subset_span
                      (Or.inr ⟨(P₁, d₁ + 1), List.mem_cons_self, rfl⟩)))
                · exact Submodule.subset_span (Or.inr ⟨pd,
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd), rfl⟩)
        · by_cases hc₂ : eval (Fin.init z) (P₂.coeff (d₂ + 1)) = 0
          · have hw1 : weight ((tailPoly P₂ (d₂ + 1), d₂) :: (P₁, d₁ + 1) :: rest) ≤ fuel := by
              simp [weight] at hw ⊢; omega
            have hdeg1 : ∀ pd ∈ (tailPoly P₂ (d₂ + 1), d₂) :: (P₁, d₁ + 1) :: rest,
                pd.1.natDegree ≤ pd.2 := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact natDegree_tailPoly_le hP₂_deg
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact hP₁_deg
                · exact hdeg pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
            have hcs1 : ∀ c ∈ P₂.coeff (d₂ + 1) :: cs, eval (Fin.init z) c = 0 := by
              intro c hcm
              rcases List.mem_cons.mp hcm with rfl | hcm
              · exact hc₂
              · exact hcs c hcm
            have hps1 : ∀ pd ∈ (tailPoly P₂ (d₂ + 1), d₂) :: (P₁, d₁ + 1) :: rest,
                eval z pd.1 = 0 := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact eval_tailPoly_eq_zero hP₂_zero hc₂
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact hP₁_zero
                · exact hps pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
            obtain ⟨cs', piv, hmem, hcs', hpiv', hspan⟩ := ih _ _ hw1 hdeg1 hcs1 hps1
            refine ⟨cs', piv, List.mem_append_left _ hmem, hcs', hpiv', span_trans_subset ?_ hspan⟩
            intro v hv
            rcases hv with ⟨c, hcm, rfl⟩ | ⟨pd, hpd, rfl⟩
            · exact Submodule.subset_span (Or.inl ⟨c, List.mem_cons_of_mem _ hcm, rfl⟩)
            · rcases List.mem_cons.mp hpd with rfl | hpd
              · exact Submodule.subset_span (Or.inr ⟨(P₁, d₁ + 1),
                  List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · rw [gradAt_eq_tailPoly_add hc₂]
                  refine Submodule.add_mem _ (Submodule.subset_span (Or.inr ⟨_,
                    List.mem_cons_self, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span
                    (Or.inl ⟨P₂.coeff (d₂ + 1), List.mem_cons_self, rfl⟩)))
                · exact Submodule.subset_span (Or.inr ⟨pd,
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd), rfl⟩)
          · have hw1 : weight ((P₂, d₂ + 1) :: (pseudoRem P₂ (d₂ + 1) P₁ (d₁ + 1), d₁) :: rest) ≤
                fuel := by simp [weight] at hw ⊢; omega
            have hdeg1 : ∀ pd ∈ (P₂, d₂ + 1) :: (pseudoRem P₂ (d₂ + 1) P₁ (d₁ + 1), d₁) :: rest,
                pd.1.natDegree ≤ pd.2 := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact hP₂_deg
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact natDegree_pseudoRem_le (by omega) hP₂_deg hP₁_deg
                · exact hdeg pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
            have hps1 : ∀ pd ∈ (P₂, d₂ + 1) :: (pseudoRem P₂ (d₂ + 1) P₁ (d₁ + 1), d₁) :: rest,
                eval z pd.1 = 0 := by
              intro pd hpd
              rcases List.mem_cons.mp hpd with rfl | hpd
              · exact hP₂_zero
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact eval_pseudoRem_eq_zero hP₂_zero hP₁_zero
                · exact hps pd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd))
            obtain ⟨cs', piv, hmem, hcs', hpiv', hspan⟩ := ih _ _ hw1 hdeg1 hcs hps1
            refine ⟨cs', piv, List.mem_append_right _ hmem, hcs', hpiv', span_trans_subset ?_ hspan⟩
            intro v hv
            rcases hv with ⟨c, hcm, rfl⟩ | ⟨pd, hpd, rfl⟩
            · exact Submodule.subset_span (Or.inl ⟨c, hcm, rfl⟩)
            · rcases List.mem_cons.mp hpd with rfl | hpd
              · rw [gradAt_eq_of_pseudoRem hP₂_zero hP₁_zero hc₂]
                refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
                  (Or.inr ⟨(pseudoRem P₂ (d₂ + 1) P₁ (d₁ + 1), d₁),
                    List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span
                    (Or.inr ⟨(P₂, d₂ + 1), List.mem_cons_self, rfl⟩)))
              · rcases List.mem_cons.mp hpd with rfl | hpd
                · exact Submodule.subset_span (Or.inr ⟨(P₂, d₂ + 1), List.mem_cons_self, rfl⟩)
                · exact Submodule.subset_span (Or.inr ⟨pd,
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpd), rfl⟩)

/- ### Triangular Systems and Multi-Variable Elimination -/

/-- A triangular polynomial system in `m` variables over `K`. -/
abbrev TriSys (K : Type u) [CommRing K] : ℕ → Type u
  | 0 => PUnit
  | m + 1 => TriSys K m × IterPoly K (m + 1) × ℕ

/-- Satisfaction of a triangular system `T : TriSys K m` at `z : Fin m → K`. -/
def TriSat : ∀ {m : ℕ}, (Fin m → K) → TriSys K m → Prop
  | 0, _, _ => True
  | _ + 1, z, (T₀, A, d_A) =>
    TriSat (Fin.init z) T₀ ∧ 1 ≤ d_A ∧ A.natDegree ≤ d_A ∧
      eval z A = 0 ∧ eval (Fin.init z) (A.coeff d_A) ≠ 0

/-- Degree product bound of a triangular system `T : TriSys K m`. -/
def triBound : ∀ {m : ℕ}, TriSys K m → ℕ
  | 0, _ => 1
  | _ + 1, (T₀, _, d_A) => triBound T₀ * d_A

lemma card_triSat_le {K : Type u} [Field K] [Fintype K] [DecidableEq K] :
    ∀ {m : ℕ} (T : TriSys K m) [DecidablePred (fun z : Fin m → K => TriSat z T)],
      (Finset.univ.filter (fun z : Fin m → K => TriSat z T)).card ≤ triBound T
  | 0, PUnit.unit, _ => by
    exact le_trans (Finset.card_filter_le _ _) (by simp [triBound])
  | m + 1, (T₀, A, d_A), _ => by
    have : DecidablePred (fun z₀ : Fin m → K => TriSat z₀ T₀) := Classical.decPred _
    by_cases hd : A.natDegree ≤ d_A
    · let S₀ : Finset (Fin m → K) := Finset.univ.filter (fun z₀ => TriSat z₀ T₀)
      let R : (Fin m → K) → Finset (Fin (m + 1) → K) := fun z₀ =>
        ((A.map (eval z₀)).roots.toFinset).image (Fin.snoc z₀)
      have hsub : Finset.univ.filter (fun z : Fin (m + 1) → K => TriSat z (T₀, A, d_A)) ⊆
          S₀.biUnion R := by
        intro z hz
        rw [Finset.mem_filter] at hz
        rcases hz.2 with ⟨hz₀, _, _, hevalA, hlead⟩
        rw [Finset.mem_biUnion]
        refine ⟨Fin.init z, ?_, ?_⟩
        · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hz₀
        · simp only [R, Finset.mem_image, Multiset.mem_toFinset, Polynomial.mem_roots']
          refine ⟨z (Fin.last m), ⟨?_, ?_⟩, Fin.snoc_init_self z⟩
          · intro hzero
            have hcoeff : (A.map (eval (Fin.init z))).coeff d_A = 0 := by
              rw [hzero, Polynomial.coeff_zero]
            rw [Polynomial.coeff_map] at hcoeff
            exact hlead hcoeff
          · rw [Polynomial.IsRoot.def, ← eval_succ]
            exact hevalA
      have hcardR : ∀ z₀ ∈ S₀, (R z₀).card ≤ d_A := by
        intro z₀ _
        have h1 : (R z₀).card ≤ ((A.map (eval z₀)).roots.toFinset).card := Finset.card_image_le
        have h2 : (A.map (eval z₀)).roots.toFinset.card ≤ (A.map (eval z₀)).roots.card :=
          Multiset.toFinset_card_le _
        have h3 : (A.map (eval z₀)).roots.card ≤ (A.map (eval z₀)).natDegree :=
          Polynomial.card_roots' _
        have h4 : (A.map (eval z₀)).natDegree ≤ d_A :=
          le_trans Polynomial.natDegree_map_le hd
        omega
      calc (Finset.univ.filter (fun z : Fin (m + 1) → K => TriSat z (T₀, A, d_A))).card
        _ ≤ (S₀.biUnion R).card := Finset.card_le_card hsub
        _ ≤ ∑ z₀ ∈ S₀, (R z₀).card := Finset.card_biUnion_le
        _ ≤ ∑ _z₀ ∈ S₀, d_A := Finset.sum_le_sum hcardR
        _ = S₀.card * d_A := by simp
        _ ≤ triBound T₀ * d_A := Nat.mul_le_mul_right d_A (card_triSat_le T₀)
    · have hempty : Finset.univ.filter (fun z : Fin (m + 1) → K => TriSat z (T₀, A, d_A)) = ∅ := by
        ext z
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, hdeg, _, _⟩
        exact hd hdeg
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

/-- Multi-variable elimination producing a list of full triangular systems. -/
noncomputable def elimAll : ∀ (m _L _D : ℕ), List (IterPoly K m) → List (TriSys K m)
  | 0, _, _, _ => [PUnit.unit]
  | m + 1, L, D, ps =>
    let fuel := L * (D + 1)
    let D_next := 2 ^ fuel * D
    let leaves := elimVar fuel [] (ps.map (fun P => (P, D)))
    leaves.flatMap (fun (cs', piv) =>
      match piv with
      | none => []
      | some (A, d_A) =>
        (elimAll m fuel D_next cs').map (fun T₀ => (T₀, A, d_A)))

/-- Upper bound on `(elimAll m L D ps).length`. -/
def maxTriCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | m + 1, L, D =>
    let fuel := L * (D + 1)
    let D_next := 2 ^ fuel * D
    2 ^ fuel * maxTriCount m fuel D_next

/-- Upper bound on `triBound T` for any `T ∈ elimAll m L D ps`. -/
def maxTriDegree : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | m + 1, L, D =>
    let fuel := L * (D + 1)
    let D_next := 2 ^ fuel * D
    maxTriDegree m fuel D_next * D

lemma length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (C : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ C) :
    (l.flatMap f).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

lemma elimAll_length_le (m L D : ℕ) (ps : List (IterPoly K m)) :
    (elimAll m L D ps).length ≤ maxTriCount m L D := by
  induction m generalizing L D with
  | zero => simp [elimAll, maxTriCount]
  | succ m ih =>
    dsimp [elimAll, maxTriCount]
    set fuel := L * (D + 1)
    set D_next := 2 ^ fuel * D
    have hflat : ((elimVar fuel [] (ps.map (fun P => (P, D)))).flatMap (fun (cs', piv) =>
        match piv with
        | none => []
        | some (A, d_A) => (elimAll m fuel D_next cs').map (fun T₀ => (T₀, A, d_A)))).length ≤
        (elimVar fuel [] (ps.map (fun P => (P, D)))).length * maxTriCount m fuel D_next := by
      apply length_flatMap_le
      rintro ⟨cs', _ | ⟨A, d_A⟩⟩ _
      · simp
      · simp only [List.length_map]
        exact ih fuel D_next cs'
    exact le_trans hflat (Nat.mul_le_mul_right _ (elimVar_length_le fuel [] _))

lemma elimAll_triBound_le (m L D : ℕ) (ps : List (IterPoly K m))
    (hps : ∀ P ∈ ps, DegBound D P)
    {T : TriSys K m} (hT : T ∈ elimAll m L D ps) :
    triBound T ≤ maxTriDegree m L D := by
  induction m generalizing L D with
  | zero =>
    rcases T with ⟨⟩
    simp [triBound, maxTriDegree]
  | succ m ih =>
    dsimp [elimAll, maxTriDegree] at hT ⊢
    set fuel := L * (D + 1)
    set D_next := 2 ^ fuel * D
    rw [List.mem_flatMap] at hT
    rcases hT with ⟨⟨cs', piv⟩, hmem, hT⟩
    have hps_map : ∀ pd ∈ ps.map (fun P => (P, D)),
        pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ D ∧ ∀ k : ℕ, DegBound D (pd.1.coeff k) := by
      intro pd hpd
      rw [List.mem_map] at hpd
      rcases hpd with ⟨P, hP, rfl⟩
      have hdeg := hps P hP
      exact ⟨hdeg.1, le_rfl, hdeg.2⟩
    obtain ⟨_, hcs_deg, hpiv⟩ := elimVar_bounds fuel D D [] _ (by simp) hps_map hmem
    rcases piv with _ | ⟨A, d_A⟩
    · simp at hT
    · dsimp at hT
      rw [List.mem_map] at hT
      rcases hT with ⟨T₀, hT₀, rfl⟩
      have hd_A := (hpiv A d_A rfl).2.1
      have hT₀_le := ih fuel D_next cs' hcs_deg hT₀
      dsimp [triBound]
      exact Nat.mul_le_mul hT₀_le hd_A

/-- `RankDefSpan z ps` means there is an `m`-tuple of vectors `V : Fin m → (Fin m → K)`
with at least one zero vector `V r₀ = 0` whose span contains `gradAt z P` for all `P ∈ ps`. -/
def RankDefSpan {m : ℕ} (z : Fin m → K) (ps : List (IterPoly K m)) : Prop :=
  ∃ (V : Fin m → (Fin m → K)) (r₀ : Fin m),
    V r₀ = 0 ∧ ∀ P ∈ ps, gradAt z P ∈ Submodule.span K (Set.range V)

/-- Linear map extending a vector in `Fin m → K` by `0` at the last coordinate `Fin.last m`. -/
def extendZero {m : ℕ} : (Fin m → K) →ₗ[K] (Fin (m + 1) → K) where
  toFun u k := if hk : k.val < m then u ⟨k.val, hk⟩ else 0
  map_add' u v := by
    ext k
    dsimp
    split_ifs <;> simp
  map_smul' c u := by
    ext k
    dsimp
    split_ifs <;> simp

lemma gradAt_lift_eq_extendZero {m : ℕ} (z : Fin (m + 1) → K) (c : IterPoly K m) :
    gradAt z (lift c) = extendZero (gradAt (Fin.init z) c) := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · dsimp [extendZero]
    rw [dif_neg (Nat.lt_irrefl m), gradAt_lift_last]
  · intro i
    dsimp [extendZero]
    rw [if_pos i.isLt, gradAt_C]

lemma rankDefSpan_of_piv_none {m : ℕ} (z : Fin (m + 1) → K) (D : ℕ)
    (cs' : List (IterPoly K m)) (ps : List (IterPoly K (m + 1)))
    (hspan : stateGrads z [] (ps.map (fun P => (P, D))) ⊆ Submodule.span K (leafGrads z cs' none)) :
    RankDefSpan z ps := by
  classical
  let V : Fin (m + 1) → (Fin (m + 1) → K) :=
    fun j => if j = Fin.last m then 0 else Pi.single j 1
  refine ⟨V, Fin.last m, by simp [V], ?_⟩
  have hleaf : leafGrads z cs' none ⊆ Submodule.span K (Set.range V) := by
    intro v hv
    rcases hv with ⟨c, _, rfl⟩ | ⟨pd, hpd, _⟩
    · have hlast : gradAt z (lift c) (Fin.last m) = 0 := gradAt_lift_last z c
      have hsum : gradAt z (lift c) = ∑ j : Fin (m + 1), gradAt z (lift c) j • V j := by
        ext k
        rw [Finset.sum_apply]
        dsimp [V]
        by_cases hk : k = Fin.last m
        · subst hk
          rw [hlast]
          symm
          apply Finset.sum_eq_zero
          intro j _
          split_ifs with hj
          · simp
          · simp [hj]
        · rw [Finset.sum_eq_single k]
          · simp [hk]
          · intro j _ hjk
            split_ifs with hj
            · simp
            · simp [Ne.symm hjk]
          · intro hk_mem
            exact absurd (Finset.mem_univ k) hk_mem
      rw [hsum]
      exact Submodule.sum_mem _ (fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    · simp at hpd
  have hsub := span_trans_subset hspan hleaf
  intro P hP
  apply hsub
  exact Or.inr ⟨(P, D), List.mem_map_of_mem hP, rfl⟩

lemma rankDefSpan_of_piv_some {m : ℕ} (z : Fin (m + 1) → K) (D : ℕ)
    (cs' : List (IterPoly K m)) (A : IterPoly K (m + 1)) (d_A : ℕ)
    (ps : List (IterPoly K (m + 1)))
    (hspan : stateGrads z [] (ps.map (fun P => (P, D))) ⊆
      Submodule.span K (leafGrads z cs' (some (A, d_A))))
    (hrank : RankDefSpan (Fin.init z) cs') :
    RankDefSpan z ps := by
  rcases hrank with ⟨V₀, r₀, hV₀, hcs_span⟩
  let V : Fin (m + 1) → (Fin (m + 1) → K) :=
    fun j => if hj : j.val < m then extendZero (V₀ ⟨j.val, hj⟩) else gradAt z A
  refine ⟨V, Fin.castSucc r₀, ?_, ?_⟩
  · dsimp [V]
    rw [if_pos r₀.isLt, hV₀, map_zero]
  · have hleaf : leafGrads z cs' (some (A, d_A)) ⊆ Submodule.span K (Set.range V) := by
      intro v hv
      rcases hv with ⟨c, hc, rfl⟩ | ⟨pd, hpd, rfl⟩
      · rw [gradAt_lift_eq_extendZero]
        have hmem := hcs_span c hc
        have hmap : Submodule.map extendZero (Submodule.span K (Set.range V₀)) ≤
            Submodule.span K (Set.range V) := by
          rw [Submodule.map_span_le]
          rintro _ ⟨i, rfl⟩
          apply Submodule.subset_span
          refine ⟨Fin.castSucc i, ?_⟩
          dsimp [V]
          rw [if_pos i.isLt]
        exact hmap (Submodule.mem_map_of_mem hmem)
      · injection hpd with hpd
        subst hpd
        apply Submodule.subset_span
        refine ⟨Fin.last m, ?_⟩
        dsimp [V]
        rw [dif_neg (Nat.lt_irrefl m)]
    have hsub := span_trans_subset hspan hleaf
    intro P hP
    apply hsub
    exact Or.inr ⟨(P, D), List.mem_map_of_mem hP, rfl⟩

lemma weight_map_const {m : ℕ} (ps : List (IterPoly K (m + 1))) (D : ℕ) :
    weight (ps.map (fun P => (P, D))) = ps.length * (D + 1) := by
  induction ps with
  | nil => simp [weight]
  | cons P rest ih =>
    change (D + 1) + weight (rest.map (fun P => (P, D))) = (rest.length + 1) * (D + 1)
    rw [ih]
    ring

lemma elimAll_spec {K : Type u} [Field K] :
    ∀ (m L D : ℕ) (z : Fin m → K) (ps : List (IterPoly K m)),
      ps.length ≤ L →
      (∀ P ∈ ps, DegBound D P) →
      (∀ P ∈ ps, eval z P = 0) →
      (∃ T ∈ elimAll m L D ps, TriSat z T) ∨ RankDefSpan z ps
  | 0, _, _, _, _, _, _, _ =>
    Or.inl ⟨PUnit.unit, by simp [elimAll], trivial⟩
  | m + 1, L, D, z, ps, hlen, hdeg, hzero => by
    dsimp [elimAll]
    set fuel := L * (D + 1)
    set D_next := 2 ^ fuel * D
    have hw : weight (ps.map (fun P => (P, D))) ≤ fuel := by
      rw [weight_map_const]
      exact Nat.mul_le_mul_right (D + 1) hlen
    have hps_map : ∀ pd ∈ ps.map (fun P => (P, D)),
        pd.1.natDegree ≤ pd.2 ∧ pd.2 ≤ D ∧ ∀ k : ℕ, DegBound D (pd.1.coeff k) := by
      intro pd hpd
      rw [List.mem_map] at hpd
      rcases hpd with ⟨P, hP, rfl⟩
      have hd := hdeg P hP
      exact ⟨hd.1, le_rfl, hd.2⟩
    have hdeg_map : ∀ pd ∈ ps.map (fun P => (P, D)), pd.1.natDegree ≤ pd.2 :=
      fun pd hpd => (hps_map pd hpd).1
    have hzero_map : ∀ pd ∈ ps.map (fun P => (P, D)), eval z pd.1 = 0 := by
      intro pd hpd
      rw [List.mem_map] at hpd
      rcases hpd with ⟨P, hP, rfl⟩
      exact hzero P hP
    obtain ⟨cs', piv, hmem, hcs_zero, hpiv_zero, hspan⟩ :=
      elimVar_spec fuel z [] (ps.map (fun P => (P, D))) hw hdeg_map (by simp) hzero_map
    obtain ⟨hcs_len, hcs_deg, hpiv_deg⟩ :=
      elimVar_bounds fuel D D [] _ (by simp) hps_map hmem
    simp only [List.length_nil, zero_add] at hcs_len
    rcases piv with _ | ⟨A, d_A⟩
    · exact Or.inr (rankDefSpan_of_piv_none z D cs' ps hspan)
    · rcases elimAll_spec m fuel D_next (Fin.init z) cs' hcs_len hcs_deg hcs_zero with
        ⟨T₀, hT₀, hSat₀⟩ | hrank
      · left
        refine ⟨(T₀, A, d_A), ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨(cs', some (A, d_A)), hmem, ?_⟩
          dsimp
          exact List.mem_map_of_mem hT₀
        · obtain ⟨hd_pos, _, hd_nat⟩ := hpiv_deg A d_A rfl
          obtain ⟨hA_zero, hA_lead⟩ := hpiv_zero A d_A rfl
          exact ⟨hSat₀, hd_pos, hd_nat, hA_zero, hA_lead⟩
      · exact Or.inr (rankDefSpan_of_piv_some z D cs' A d_A ps hspan hrank)

lemma mem_span_range_exists_sum {m : ℕ} (V : Fin m → (Fin m → K)) (w : Fin m → K)
    (hw : w ∈ Submodule.span K (Set.range V)) :
    ∃ c : Fin m → K, w = ∑ r : Fin m, c r • V r := by
  classical
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨r₀, rfl⟩
    refine ⟨Pi.single r₀ 1, ?_⟩
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr
      simp [Pi.single_eq_of_ne hr]
    · intro hmem
      exact absurd (Finset.mem_univ r₀) hmem
  | zero =>
    exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨cx, rfl⟩
    rcases ihy with ⟨cy, rfl⟩
    refine ⟨cx + cy, ?_⟩
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul a x _ ihx =>
    rcases ihx with ⟨cx, rfl⟩
    refine ⟨a • cx, ?_⟩
    simp [Pi.smul_apply, mul_smul, Finset.smul_sum]

/-- The `M × M` Jacobian matrix of a polynomial system `Q : Fin M → IterPoly K M` at `z`. -/
noncomputable def jacobianAt {M : ℕ} (Q : Fin M → IterPoly K M) (z : Fin M → K) :
    Matrix (Fin M) (Fin M) K :=
  fun i j => pderivAt z j (Q i)

lemma det_jacobianAt_eq_zero_of_rankDefSpan {M : ℕ} (Q : Fin M → IterPoly K M)
    (z : Fin M → K) (hrank : RankDefSpan z (List.ofFn Q)) :
    (jacobianAt Q z).det = 0 := by
  rcases hrank with ⟨V, r₀, hVr₀, hspan⟩
  have hex : ∀ i : Fin M, ∃ c : Fin M → K, gradAt z (Q i) = ∑ r : Fin M, c r • V r := by
    intro i
    exact mem_span_range_exists_sum V (gradAt z (Q i))
      (hspan (Q i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  choose C hC using hex
  have hmul : jacobianAt Q z = Matrix.of C * Matrix.of V := by
    ext i j
    change gradAt z (Q i) j = ∑ r : Fin M, C i r * V r j
    rw [hC i, Finset.sum_apply]
    rfl
  rw [hmul, Matrix.det_mul]
  have hdetV : (Matrix.of V).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero r₀ (fun j => congrFun hVr₀ j)
  rw [hdetV, mul_zero]

/-- Deterministic upper bound on the number of non-singular common zeros of `M` polynomials
in `M` variables of degree at most `D` in each variable. -/
def etaleBezoutBound (M D : ℕ) : ℕ :=
  maxTriCount M M D * maxTriDegree M M D

lemma card_filter_exists_mem_le {α β : Type*} [Fintype α] [DecidableEq α]
    (l : List β) (P : β → α → Prop) [ ∀ b, DecidablePred (P b)]
    (B : ℕ) (hB : ∀ b ∈ l, (Finset.univ.filter (P b)).card ≤ B) :
    (Finset.univ.filter (fun a : α => ∃ b ∈ l, P b a)).card ≤ l.length * B := by
  induction l with
  | nil =>
    have hempty : (Finset.univ.filter (fun a : α => ∃ b ∈ ([] : List β), P b a)) = ∅ := by
      ext a
      simp
    rw [hempty, Finset.card_empty]
    simp
  | cons b₀ l ih =>
    have hsub : Finset.univ.filter (fun a : α => ∃ b ∈ b₀ :: l, P b a) ⊆
        Finset.univ.filter (P b₀) ∪ Finset.univ.filter (fun a : α => ∃ b ∈ l, P b a) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        Finset.mem_union] at ha ⊢
      rcases ha with ⟨b, rfl | hb, hP⟩
      · exact Or.inl hP
      · exact Or.inr ⟨b, hb, hP⟩
    have hcard1 := Finset.card_le_card hsub
    have hcard2 := Finset.card_union_le (Finset.univ.filter (P b₀))
      (Finset.univ.filter (fun a : α => ∃ b ∈ l, P b a))
    have hb₀ := hB b₀ List.mem_cons_self
    have hl := ih (fun b hb => hB b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- **Multivariate Étale Bézout Theorem over Arbitrary Finite Fields**:
The number of non-singular common zeros `z : Fin M → K` (where `eval z (Q i) = 0` for all `i`
and `(jacobianAt Q z).det ≠ 0`) of `M` polynomials of degree at most `D` in each variable is at
most `etaleBezoutBound M D`. -/
theorem card_regular_zeros_le {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (M D : ℕ) (Q : Fin M → IterPoly K M)
    (hDeg : ∀ i : Fin M, DegBound D (Q i))
    [DecidablePred (fun z : Fin M → K =>
      (∀ i : Fin M, eval z (Q i) = 0) ∧ (jacobianAt Q z).det ≠ 0)] :
    (Finset.univ.filter (fun z : Fin M → K =>
      (∀ i : Fin M, eval z (Q i) = 0) ∧ (jacobianAt Q z).det ≠ 0)).card ≤
      etaleBezoutBound M D := by
  have : ∀ T : TriSys K M, DecidablePred (fun z : Fin M → K => TriSat z T) :=
    fun _ => Classical.decPred _
  let ts := elimAll M M D (List.ofFn Q)
  have hps_deg : ∀ P ∈ List.ofFn Q, DegBound D P := by
    intro P hP
    rcases List.mem_ofFn.mp hP with ⟨i, rfl⟩
    exact hDeg i
  have hsub : Finset.univ.filter (fun z : Fin M → K =>
      (∀ i : Fin M, eval z (Q i) = 0) ∧ (jacobianAt Q z).det ≠ 0) ⊆
      Finset.univ.filter (fun z : Fin M → K => ∃ T ∈ ts, TriSat z T) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    rcases hz.2 with ⟨hzero, hdet⟩
    refine ⟨Finset.mem_univ z, ?_⟩
    have hps_zero : ∀ P ∈ List.ofFn Q, eval z P = 0 := by
      intro P hP
      rcases List.mem_ofFn.mp hP with ⟨i, rfl⟩
      exact hzero i
    rcases elimAll_spec M M D z (List.ofFn Q) (by simp) hps_deg hps_zero with htri | hrank
    · exact htri
    · exact absurd (det_jacobianAt_eq_zero_of_rankDefSpan Q z hrank) hdet
  have hcard1 := Finset.card_le_card hsub
  have hcard2 : (Finset.univ.filter (fun z : Fin M → K => ∃ T ∈ ts, TriSat z T)).card ≤
      ts.length * maxTriDegree M M D := by
    apply card_filter_exists_mem_le ts (fun T z => TriSat z T) (maxTriDegree M M D)
    intro T hT
    exact le_trans (card_triSat_le T) (elimAll_triBound_le M M D (List.ofFn Q) hps_deg hT)
  have hlen : ts.length ≤ maxTriCount M M D := elimAll_length_le M M D (List.ofFn Q)
  exact le_trans hcard1 (le_trans hcard2 (Nat.mul_le_mul_right _ hlen))

/- ### Polynomial Substitution and Product / Hermite Helpers -/

lemma degBound_prod {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → IterPoly K m) (D : ℕ)
    (hf : ∀ x ∈ s, DegBound D (f x)) :
    DegBound (s.card * D) (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.zero_mul, Finset.prod_empty]
    exact degBound_one 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact degBound_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma gradAt_mul_sq_zero {m : ℕ} (z : Fin m → K) (A L : IterPoly K m)
    (hL : eval z L = 0) :
    gradAt z (A * (L * L)) = 0 := by
  have hLL_eval : eval z (L * L) = 0 := by rw [map_mul, hL, mul_zero]
  have hLL_grad : gradAt z (L * L) = 0 := by
    rw [gradAt_mul_of_eval_right_zero z L L hL, hL, zero_smul]
  rw [gradAt_mul_of_eval_right_zero z A (L * L) hLL_eval, hLL_grad, smul_zero]

lemma gradAt_mul_sq_one {m : ℕ} (z : Fin m → K) (A L : IterPoly K m)
    (hA : eval z A = 0) (hL : eval z L = 1) :
    gradAt z (A * (L * L)) = gradAt z A := by
  have hLL_eval : eval z (L * L) = 1 := by rw [map_mul, hL, mul_one]
  rw [gradAt_mul, hA, zero_smul, zero_add, hLL_eval, one_smul]

/-- Substitute a tuple of polynomials `vars : Fin m → IterPoly K n` into `P : IterPoly K m`. -/
noncomputable def substPoly {n : ℕ} :
    ∀ {m : ℕ}, (Fin m → IterPoly K n) → (IterPoly K m →+* IterPoly K n)
  | 0, _ => constPoly
  | _ + 1, vars => Polynomial.eval₂RingHom (substPoly (Fin.init vars)) (vars (Fin.last _))

@[simp]
lemma substPoly_C {n m : ℕ} (vars : Fin (m + 1) → IterPoly K n) (c : IterPoly K m) :
    substPoly vars (Polynomial.C c) = substPoly (Fin.init vars) c := by
  change Polynomial.eval₂ (substPoly (Fin.init vars)) (vars (Fin.last m)) (Polynomial.C c) = _
  exact Polynomial.eval₂_C _ _

@[simp]
lemma substPoly_X {n m : ℕ} (vars : Fin (m + 1) → IterPoly K n) :
    substPoly vars (Polynomial.X : IterPoly K (m + 1)) = vars (Fin.last m) := by
  change Polynomial.eval₂ (substPoly (Fin.init vars)) (vars (Fin.last m)) Polynomial.X = _
  exact Polynomial.eval₂_X _ _

@[simp]
lemma substPoly_constPoly {n m : ℕ} (vars : Fin m → IterPoly K n) (c : K) :
    substPoly vars (constPoly c) = constPoly c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change substPoly vars (Polynomial.C (constPoly c)) = constPoly c
    rw [substPoly_C, ih]

@[simp]
lemma substPoly_varPoly {n m : ℕ} (vars : Fin m → IterPoly K n) (i : Fin m) :
    substPoly vars (varPoly i) = vars i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp [varPoly]
    split_ifs with h
    · subst h
      exact substPoly_X vars
    · change substPoly vars (Polynomial.C (varPoly _)) = vars i
      rw [substPoly_C, ih]
      rfl

lemma eval_substPoly {n m : ℕ} (z : Fin n → K) (vars : Fin m → IterPoly K n) (P : IterPoly K m) :
    eval z (substPoly vars P) = eval (fun i => eval z (vars i)) P := by
  induction m with
  | zero =>
    exact eval_constPoly z P
  | succ m ih =>
    have hcomp : (eval z).comp (substPoly vars) = eval (fun i => eval z (vars i)) := by
      ext : 1
      · ext c
        simp only [RingHom.comp_apply]
        exact (congrArg (eval z) (substPoly_C vars c)).trans
          ((ih (Fin.init vars) c).trans (eval_C (fun i => eval z (vars i)) c).symm)
      · simp only [RingHom.comp_apply]
        exact (congrArg (eval z) (substPoly_X vars)).trans
          (eval_X (fun i => eval z (vars i))).symm
    exact DFunLike.congr_fun hcomp P

lemma degBound_substPoly {n m : ℕ} {D : ℕ} (vars : Fin m → IterPoly K n)
    (hvars : ∀ i : Fin m, DegBound 1 (vars i)) {P : IterPoly K m} (hP : DegBound D P) :
    DegBound (m * D) (substPoly vars P) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact degBound_constPoly 0 P
  | succ m ih =>
    change DegBound ((m + 1) * D) (Polynomial.eval₂ (substPoly (Fin.init vars)) (vars (Fin.last m)) P)
    rw [Polynomial.eval₂_eq_sum_range]
    rw [Nat.succ_mul]
    apply degBound_sum
    intro k hk
    rw [Finset.mem_range] at hk
    have hkD : k ≤ D := le_trans (Nat.le_of_lt_succ hk) hP.1
    have hcoeff : DegBound (m * D) (substPoly (Fin.init vars) (P.coeff k)) :=
      ih (Fin.init vars) (fun i => hvars (Fin.castSucc i)) (hP.2 k)
    have hpow : DegBound D ((vars (Fin.last m)) ^ k) := by
      have h1 := degBound_pow (hvars (Fin.last m)) k
      rw [mul_one] at h1
      exact degBound_mono hkD h1
    exact degBound_mul hcoeff hpow

/-- Additive subgroup of polynomials in `IterPoly K m` with `DegBound D`. -/
noncomputable def boundedPolySubgroup (K : Type u) [CommRing K] (m D : ℕ) :
    AddSubgroup (IterPoly K m) where
  carrier := { P | DegBound D P }
  zero_mem' := degBound_zero D
  add_mem' hP hQ := degBound_add hP hQ
  neg_mem' hP := degBound_neg hP

/-- Type of polynomials in `IterPoly K m` of degree at most `D` in each variable. -/
noncomputable abbrev BoundedPoly (K : Type u) [CommRing K] (m D : ℕ) : Type u :=
  boundedPolySubgroup K m D

noncomputable instance instFintypeBoundedPoly [Fintype K] [DecidableEq K] :
    ∀ (m D : ℕ), Fintype (BoundedPoly K m D)
  | 0, D =>
    Fintype.ofInjective (fun P : BoundedPoly K 0 D => (P.1 : K))
      (fun _ _ h => Subtype.ext h)
  | m + 1, D => by
    letI : Fintype (BoundedPoly K m D) := instFintypeBoundedPoly m D
    let f : BoundedPoly K (m + 1) D → (Fin (D + 1) → BoundedPoly K m D) :=
      fun P k => ⟨P.1.coeff k.val, P.2.2 k.val⟩
    refine Fintype.ofInjective f ?_
    intro P Q hPQ
    apply Subtype.ext
    ext k
    by_cases hk : k ≤ D
    · have h := congrFun hPQ ⟨k, Nat.lt_succ_of_le hk⟩
      exact congrArg Subtype.val h
    · have hkP : P.1.natDegree < k := lt_of_le_of_lt P.2.1 (by omega)
      have hkQ : Q.1.natDegree < k := lt_of_le_of_lt Q.2.1 (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkP,
        Polynomial.coeff_eq_zero_of_natDegree_lt hkQ]

end IterPoly

end Erdos571
