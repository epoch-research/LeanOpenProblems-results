import FormalConjecturesUtil

/-!
# A square-root order with simultaneous reduction maps

For a finite list of integer radicands this constructs a finite free integer domain whose
rationalization is a field containing square roots of every radicand. At any odd prime where
the radicands are nonzero squares the order admits maps to the residue field. Over its quadratic
extension a finite family of reduction maps jointly detects reduction of the coefficient vector.
-/

namespace Erdos66.RadicalOrder

open Function

noncomputable section

/-- Evaluation of `re + im ω` at any square root of the radicand. -/
def quadEval {R E : Type*} [CommRing R] [CommRing E] (f : R →+* E) {d : R} (v : E)
    (hv : v ^ 2 = f d) : QuadraticAlgebra R d 0 →+* E where
  toFun z := f z.re + f z.im * v
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by simp; ring
  map_mul' x y := by simp; rw [← hv]; ring

@[simp] theorem quadEval_apply {R E : Type*} [CommRing R] [CommRing E] (f : R →+* E)
    {d : R} (v : E) (hv : v^2 = f d) (z : QuadraticAlgebra R d 0) :
    quadEval f v hv z = f z.re + f z.im * v := rfl

/-- The componentwise embedding into the quadratic algebra over a larger ring. -/
def quadMap {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) (d : ℤ) :
    QuadraticAlgebra R (d : R) 0 →+* QuadraticAlgebra K (d : K) 0 where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] theorem quadMap_re {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (d : ℤ) (z : QuadraticAlgebra R (d : R) 0) : (quadMap f d z).re = f z.re := rfl

@[simp] theorem quadMap_im {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (d : ℤ) (z : QuadraticAlgebra R (d : R) 0) : (quadMap f d z).im = f z.im := rfl

private def baseCoords : ℤ ≃ₗ[ℤ] (Unit → ℤ) where
  toFun a _ := a
  invFun a := a ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extendCoords {R I : Type*} [CommRing R] (b : R ≃ₗ[ℤ] (I → ℤ)) (d : R) :
    QuadraticAlgebra R d 0 ≃ₗ[ℤ] ((I ⊕ I) → ℤ) where
  toFun z := Sum.elim (b z.re) (b z.im)
  invFun z := ⟨b.symm (z ∘ Sum.inl), b.symm (z ∘ Sum.inr)⟩
  left_inv z := by ext <;> simp [Function.comp_def]
  right_inv z := by ext i; cases i <;> simp
  map_add' _ _ := by ext i; cases i <;> simp
  map_smul' a z := by
    ext i
    cases i with
    | inl i => exact congrFun (b.map_smul a z.re) i
    | inr i => exact congrFun (b.map_smul a z.im) i

/-- A finite free order in a characteristic-zero field. The `evals` property avoids
any appeal to number-field ideal factorization or to splitting-prime theorems. -/
structure Model (ds : List ℤ) : Type 1 where
  R : Type
  K : Type
  I : Type
  [instR : CommRing R]
  [instK : Field K]
  [instChar : CharZero K]
  [instFI : Fintype I]
  [instNI : Nonempty I]
  emb : R →+* K
  emb_inj : Injective emb
  coords : R ≃ₗ[ℤ] (I → ℤ)
  clears : ∀ x : K, ∃ z : ℤ, z ≠ 0 ∧ ∃ y : R, emb y = (z : K) * x
  roots : ∀ d ∈ ds, IsSquare (d : K)
  evals : ∀ (E : Type) [Field E], (2 : E) ≠ 0 →
    (∀ d ∈ ds, (d : E) ≠ 0 ∧ IsSquare (d : E)) →
    ∃ f : I → (R →+* E), ∀ x : R, (∀ i, f i x = 0) → ∀ j, (coords x j : E) = 0

attribute [instance] Model.instR Model.instK Model.instChar Model.instFI Model.instNI

instance Model.instDomain {ds} (M : Model ds) : IsDomain M.R := M.emb_inj.isDomain M.emb

/-- Integral basis corresponding to the chosen coefficient coordinates. -/
def Model.basis {ds} (M : Model ds) : Module.Basis M.I ℤ M.R := Module.Basis.ofEquivFun M.coords

private def empty : Model [] where
  R := ℤ
  K := ℚ
  I := Unit
  emb := Int.castRingHom ℚ
  emb_inj := Int.cast_injective
  coords := baseCoords
  clears x := by
    refine ⟨x.den, by exact_mod_cast x.den_nz, x.num, ?_⟩
    change (x.num : ℚ) = ((x.den : ℤ) : ℚ) * x
    rw [Int.cast_natCast, mul_comm]
    exact ((div_eq_iff (by exact_mod_cast x.den_nz : (x.den : ℚ) ≠ 0)).mp (Rat.num_div_den x))
  roots := by simp
  evals E _ _ _ := ⟨fun _ => Int.castRingHom E, fun x h _ => h ()⟩

private def skip {ds} (M : Model ds) (d : ℤ) (hsq : IsSquare (d : M.K)) :
    Model (d :: ds) where
  __ := M
  roots := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact hsq
    · exact M.roots _ he
  evals E _ ht he := M.evals E ht fun z hz => he _ (List.mem_cons_of_mem _ hz)

private def extend {ds} (M : Model ds) (d : ℤ) (hns : ¬ IsSquare (d : M.K)) :
    Model (d :: ds) := by
  classical
  letI : Fact (∀ x : M.K, x^2 ≠ (d : M.K) + 0 * x) := ⟨by
    intro x h
    apply hns
    exact (isSquare_iff_exists_sq _).mpr ⟨x, (by simpa using h.symm)⟩⟩
  let R' := QuadraticAlgebra M.R (d : M.R) 0
  let K' := QuadraticAlgebra M.K (d : M.K) 0
  let f := quadMap M.emb d
  refine {
    R := R'
    K := K'
    I := M.I ⊕ M.I
    emb := f
    emb_inj := ?_
    coords := extendCoords M.coords (d : M.R)
    clears := ?_
    roots := ?_
    evals := ?_ }
  · intro x y h
    exact QuadraticAlgebra.ext (M.emb_inj (congrArg QuadraticAlgebra.re h))
      (M.emb_inj (congrArg QuadraticAlgebra.im h))
  · intro x
    obtain ⟨b,hb,y,hy⟩ := M.clears x.re
    obtain ⟨c,hc,z,hz⟩ := M.clears x.im
    refine ⟨b*c,mul_ne_zero hb hc,⟨(c : M.R)*y, (b : M.R)*z⟩, ?_⟩
    apply QuadraticAlgebra.ext
    · change M.emb (c * y) = ((b*c : ℤ) : M.K) * x.re + _ * 0 * x.im
      simp [hy]; ring
    · change M.emb (b * z) = ((b*c : ℤ) : M.K) * x.im + 0 * x.re + _ * 0 * x.im
      simp [hz]; ring
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine (isSquare_iff_exists_sq _).mpr ⟨(⟨0,1⟩ : K'),?_⟩
      rw [pow_two]; apply QuadraticAlgebra.ext
      · change (e : M.K) = 0 * 0 + (e : M.K) * 1 * 1; ring
      · change (0 : M.K) = 0 * 1 + 1 * 0 + 0 * 1 * 1; ring
    · obtain ⟨r,hr⟩ := (M.roots e he).exists_sq
      refine (isSquare_iff_exists_sq _).mpr ⟨(⟨r,0⟩ : K'),?_⟩
      rw [pow_two]; apply QuadraticAlgebra.ext
      · change (e : M.K) = r * r + (d : M.K) * 0 * 0; rw [hr]; ring
      · change (0 : M.K) = r * 0 + 0 * r + 0 * 0 * 0; ring
  · intro E _ ht hd
    obtain ⟨ed,rs⟩ := hd d (List.mem_cons_self ..)
    obtain ⟨r,rr⟩ := rs.exists_sq
    have rn : r ≠ 0 := by intro h; simp [rr,h] at ed
    obtain ⟨f0,hf0⟩ := M.evals E ht (fun t ht' => hd _ (List.mem_cons_of_mem _ ht'))
    let f1 : M.I → (R' →+* E) := fun i => quadEval (f0 i) r (by simpa using rr.symm)
    let f2 : M.I → (R' →+* E) := fun i => quadEval (f0 i) (-r) (by simpa using rr.symm)
    refine ⟨Sum.elim f1 f2, ?_⟩
    intro x hx
    have hh (i : M.I) : f0 i x.re = 0 ∧ f0 i x.im = 0 := by
      have hp : f0 i x.re + f0 i x.im * r = 0 := hx (.inl i)
      have hm : f0 i x.re + f0 i x.im * (-r) = 0 := hx (.inr i)
      have h2 : 2 * f0 i x.im * r = 0 := by linear_combination hp - hm
      have hi := ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right rn)).resolve_left ht)
      exact ⟨by simpa [hi] using hp, hi⟩
    intro j
    cases j with
    | inl j => exact hf0 x.re (fun i => (hh i).1) j
    | inr j => exact hf0 x.im (fun i => (hh i).2) j

/-- The square-root order exists for arbitrary radicands, without requiring that their square
classes be independent. -/
def model (ds : List ℤ) : Model ds := by
  classical
  induction ds with
  | nil => exact empty
  | cons d ds M =>
    by_cases hd : IsSquare (d : M.K)
    · exact skip M d hd
    · exact extend M d hd

/-- Integers become squares over a quadratic extension of any finite prime field of odd
characteristic. -/
theorem int_isSquare_galoisField_sq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (z : ℤ) : IsSquare (z : GaloisField p 2) := by
  classical
  let E := GaloisField p 2
  let _ : Fintype E := Fintype.ofFinite E
  by_cases hz : (z : E) = 0
  · rw [hz]; exact ⟨0, by simp⟩
  apply (FiniteField.isSquare_iff (by rwa [ringChar.eq E p]) hz).mpr
  have hc : Fintype.card E = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
  have hpow : (z : ZMod p) ^ (p - 1) = 1 := by
    apply ZMod.pow_card_sub_one_eq_one
    intro h
    apply hz
    simpa using congrArg (algebraMap (ZMod p) E) h
  have hpow' : (z : E) ^ (p - 1) = 1 := by
    simpa using congrArg (algebraMap (ZMod p) E) hpow
  obtain ⟨a,ha⟩ := hp.out.odd_of_ne_two hp2
  have hd : p ^ 2 / 2 = (p - 1) * (a+1) := by
    rw [ha]; have hA : (2*a+1)^2 = ((2*a)*(a+1))*2+1 := by ring
    rw [hA]; simp; omega
  rw [hc,hd,pow_mul,hpow',one_pow]

/-- The main reduction homomorphism when the chosen prime realizes all radicands as squares. -/
theorem Model.hasReduction {ds : List ℤ} (M : Model ds) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hs : ∀ d ∈ ds, (d : ZMod p) ≠ 0 ∧ IsSquare (d : ZMod p)) :
    Nonempty (M.R →+* ZMod p) := by
  have ht : (2 : ZMod p) ≠ 0 := by
    have hchar := ringChar.eq (ZMod p) p
    exact Ring.two_ne_zero (by rwa [hchar])
  obtain ⟨f,hf⟩ := M.evals (ZMod p) ht hs
  exact ⟨f (Classical.choice M.instNI)⟩

/-- All basis coefficients divisible by `p` if all the chosen simultaneous evaluations vanish. -/
theorem Model.hasAuxMaps {ds : List ℤ} (M : Model ds) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hs : ∀ d ∈ ds, ¬(p : ℤ) ∣ d) :
    ∃ f : M.I → (M.R →+* GaloisField p 2),
      ∀ x : M.R, (∀ i, f i x = 0) → ∀ j, (p : ℤ) ∣ M.coords x j := by
  let E := GaloisField p 2
  have hchar := ringChar.eq E p
  have ht : (2 : E) ≠ 0 := Ring.two_ne_zero (by rwa [hchar])
  obtain ⟨f,hf⟩ := M.evals E ht (fun d hd =>
    ⟨(mt (CharP.intCast_eq_zero_iff E p d).mp (hs d hd)), int_isSquare_galoisField_sq p hp2 d⟩)
  exact ⟨f, fun x h j => (CharP.intCast_eq_zero_iff E p _).mp (hf x h j)⟩

/-- Simultaneous denominator clearance puts a finite family in the order. -/
theorem Model.clear_family {ds : List ℤ} (M : Model ds) {J : Type*} [Fintype J]
    (u : J → M.K) : ∃ d : ℤ, d ≠ 0 ∧ ∃ a : J → M.R, ∀ j, M.emb (a j) = d * u j := by
  classical
  choose b hb y hy using fun j => M.clears (u j)
  let D : ℤ := ∏ j, b j
  refine ⟨D, Finset.prod_ne_zero_iff.mpr (fun j _ => hb j),
    fun j => (↑(∏ k ∈ Finset.univ.erase j, b k) : M.R) * y j, ?_⟩
  intro j
  have he : (∏ k ∈ Finset.univ.erase j, b k) * b j = D := by
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  simp only [map_mul,map_intCast,hy,← mul_assoc,← Int.cast_mul,he]

end
end Erdos66.RadicalOrder
