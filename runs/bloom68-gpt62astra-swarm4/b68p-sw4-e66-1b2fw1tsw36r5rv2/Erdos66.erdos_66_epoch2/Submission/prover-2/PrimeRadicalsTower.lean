import Mathlib

/-!
# An integral order with prescribed square roots

For `s : Fin m → ℤ`, `Order s` successively adjoins roots of `X² - s i`.
Its displayed integral basis has `2^m` elements even without any independence
assumption. For independent rational squareclasses the order embeds in a
characteristic-zero field; in particular it is a domain.
-/

namespace PrimeRadicals

noncomputable section

/-- The bundled rings of the integral tower, starting with `ℤ`. -/
def orderRing : {m : ℕ} → (Fin m → ℤ) → CommRingCat.{0}
  | 0, _ => CommRingCat.of ℤ
  | n + 1, s =>
    let R := orderRing (fun i : Fin n ↦ s i.succ)
    CommRingCat.of (QuadraticAlgebra R (s 0 : R) 0)

/-- The underlying ring of the multiquadratic order. -/
abbrev Order {m : ℕ} (s : Fin m → ℤ) : Type := orderRing s

instance {m : ℕ} (s : Fin m → ℤ) : CharZero (Order s) := by
  induction m with
  | zero => exact (inferInstance : CharZero ℤ)
  | succ n ih =>
    let t := fun i : Fin n ↦ s i.succ
    let : CharZero (Order t) := ih t
    exact (inferInstance : CharZero (QuadraticAlgebra (Order t) (s 0 : Order t) 0))

/-- The iterated monomial basis, reindexed by `Fin (2^m)`. -/
def basis {m : ℕ} (s : Fin m → ℤ) : Module.Basis (Fin (2 ^ m)) ℤ (Order s) := by
  induction m with
  | zero => exact Module.Basis.singleton (Fin 1) ℤ
  | succ n ih =>
    let t := fun i : Fin n ↦ s i.succ
    let c := QuadraticAlgebra.basis (s 0 : Order t) 0
    exact ((ih t).smulTower c).reindex (finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm))

instance {m : ℕ} (s : Fin m → ℤ) : Module.Free ℤ (Order s) := .of_basis (basis s)
instance {m : ℕ} (s : Fin m → ℤ) : Module.Finite ℤ (Order s) := .of_basis (basis s)

@[simp] theorem finrank_order {m : ℕ} (s : Fin m → ℤ) : Module.finrank ℤ (Order s) = 2 ^ m := by
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis (basis s)

/-- The distinguished integral square roots. -/
def root : {m : ℕ} → (s : Fin m → ℤ) → Fin m → Order s
  | 0, _, i => Fin.elim0 i
  | n + 1, s, i =>
    let t := fun j : Fin n ↦ s j.succ
    Fin.cases (motive := fun _ ↦ QuadraticAlgebra (Order t) (s 0 : Order t) 0)
      QuadraticAlgebra.omega (fun j ↦ QuadraticAlgebra.C (root t j)) i

private theorem omega_sq {R : Type*} [CommRing R] (a : ℤ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra R (a : R) 0) ^ 2 = (a : ℤ) := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
  rfl

private theorem C_sq {R : Type*} [CommRing R] (a b : ℤ) (x : R) (h : x ^ 2 = (b : R)) :
    (QuadraticAlgebra.C x : QuadraticAlgebra R (a : R) 0) ^ 2 = (b : ℤ) := by
  rw [← QuadraticAlgebra.C_pow, h]
  rfl

@[simp] theorem root_sq {m : ℕ} (s : Fin m → ℤ) (i : Fin m) : root s i ^ 2 = (s i : Order s) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let t := fun j : Fin n ↦ s j.succ
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact omega_sq (R := Order t) (s 0)
    · exact C_sq (s 0) (t j) _ (ih t j)

theorem root_ne_zero {m : ℕ} (s : Fin m → ℤ) (i : Fin m) (hi : s i ≠ 0) : root s i ≠ 0 := by
  intro hz
  exact (Int.cast_ne_zero.mpr hi : (s i : Order s) ≠ 0) (by simpa [hz] using (root_sq s i).symm)

/-- The square relation survives every specialization, not only `eval`. -/
@[simp] theorem map_root_sq {m : ℕ} (s : Fin m → ℤ) {F : Type*} [CommRing F]
    (f : Order s →+* F) (i : Fin m) : f (root s i) ^ 2 = (s i : F) := by
  rw [← map_pow, root_sq, map_intCast]

/-- Each nonempty subproduct is a nonsquare in `ℚ`; this also excludes zero radicands. -/
def Independent {m : ℕ} (s : Fin m → ℤ) : Prop :=
  ∀ I : Finset (Fin m), I.Nonempty → ¬ IsSquare (∏ i ∈ I, (s i : ℚ))

variable {m : ℕ}

theorem Independent.ne_zero {s : Fin m → ℤ} (h : Independent s) (i : Fin m) : s i ≠ 0 := by
  intro hi
  exact h {i} (Finset.singleton_nonempty i) (by simp [hi])

private theorem independent_tail {s : Fin (m + 1) → ℤ} (h : Independent s) :
    Independent (fun i : Fin m ↦ s i.succ) := by
  intro I hI
  simpa [Finset.prod_map] using h (I.map (Fin.succEmb m)) hI.map

private theorem notMem_map_succ (I : Finset (Fin m)) : (0 : Fin (m+1)) ∉ I.map (Fin.succEmb m) := by
  simp [Finset.mem_map]

/-- Coordinatewise base change of a quadratic algebra with integer radicand. -/
private def stepMap {R K : Type*} [CommRing R] [CommRing K] (a : ℤ) (f : R →+* K) :
    QuadraticAlgebra R (a : R) 0 →+* QuadraticAlgebra K (a : K) 0 where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

/-- A field containing our integral tower, with a squareclass test for base integers. -/
private structure FieldModel (s : Fin m → ℤ) where
  K : Type
  [fieldK : Field K]
  [charK : CharZero K]
  incl : Order s →+* K
  inj : Function.Injective incl
  test : ∀ b : ℤ, IsSquare (b : K) → ∃ I : Finset (Fin m), IsSquare ((b : ℚ) * ∏ i ∈ I, (s i : ℚ))

attribute [local instance] FieldModel.fieldK FieldModel.charK

/-- If the square of `x + y√a` is in the base field, either `x = 0` or `y = 0`.
Multiplying by `a` in the former case avoids division. -/
private theorem square_step {K : Type*} [Field K] [CharZero K] (a b : ℤ)
    (h : IsSquare (b : QuadraticAlgebra K (a : K) 0)) :
    IsSquare (b : K) ∨ IsSquare ((b * a : ℤ) : K) := by
  obtain ⟨z, hz⟩ := h
  have hre := congrArg QuadraticAlgebra.re hz
  have him := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_mul] at hre
  simp only [QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_mul, zero_mul, add_zero] at him
  have hxy : (2 : K) * (z.re * z.im) = 0 := by linear_combination -him
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left (by norm_num)) with hx | hy
  · right
    refine ⟨(a : K) * z.im, ?_⟩
    rw [Int.cast_mul, hre, hx]
    ring
  · exact Or.inl ⟨z.re, by simpa [hy] using hre⟩

private theorem exists_fieldModel (s : Fin m → ℤ) (h : Independent s) : Nonempty (FieldModel s) := by
  induction m with
  | zero =>
    exact ⟨{ K := ℚ, incl := Int.castRingHom ℚ, inj := Int.cast_injective,
             test := fun b hb ↦ ⟨∅, by simpa using hb⟩ }⟩
  | succ n ih =>
    let t := fun i : Fin n ↦ s i.succ
    obtain ⟨M⟩ := ih t (independent_tail h)
    have hns : ¬ IsSquare (s 0 : M.K) := by
      intro hs
      obtain ⟨I, hI⟩ := M.test _ hs
      apply h (insert 0 (I.map (Fin.succEmb n))) (Finset.insert_nonempty ..)
      simpa [Finset.prod_insert (notMem_map_succ I), Finset.prod_map, t] using hI
    let : Fact (∀ r : M.K, r ^ 2 ≠ (s 0 : M.K) + 0 * r) :=
      ⟨fun r hr ↦ hns ⟨r, by simpa [pow_two] using hr.symm⟩⟩
    let L := QuadraticAlgebra M.K (s 0 : M.K) 0
    refine ⟨{ K := L, incl := stepMap (s 0) M.incl, inj := ?_, test := ?_ }⟩
    · intro x y hxy
      exact QuadraticAlgebra.ext (M.inj (congrArg QuadraticAlgebra.re hxy))
        (M.inj (congrArg QuadraticAlgebra.im hxy))
    · intro b hb
      rcases square_step (s 0) b hb with h₁ | h₂
      · obtain ⟨I, hI⟩ := M.test b h₁
        exact ⟨I.map (Fin.succEmb n), by simpa [Finset.prod_map, t] using hI⟩
      · obtain ⟨I, hI⟩ := M.test _ h₂
        refine ⟨insert 0 (I.map (Fin.succEmb n)), ?_⟩
        simpa [Finset.prod_insert (notMem_map_succ I), Finset.prod_map, t, mul_assoc] using hI

/-- Install this with `letI := isDomain_of_independent s h`. -/
theorem isDomain_of_independent (s : Fin m → ℤ) (h : Independent s) : IsDomain (Order s) := by
  obtain ⟨M⟩ := exists_fieldModel s h
  exact Function.Injective.isDomain M.incl M.inj

end

end PrimeRadicals
