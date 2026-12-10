import Mathlib

/-! # Degree-one terminal step for a finite-pin certificate

Everything is over a field; neither complex conjugation nor a real form is used.
`ExceptionalParity` is the *input*, not a claimed specialization theorem here.
A graph pin is an ordinary finite value, not the totalized value at a pole.
-/

namespace Erdos104.FinitePins

open scoped Polynomial

noncomputable section

variable {F : Type*} [Field F]

local notation "Xr" => RatFunc.X
local notation "Cr" => RatFunc.C
local notation "Xp" => Polynomial.X
local notation "Cp" => Polynomial.C

abbrev poly (p : F[X]) : RatFunc F := algebraMap F[X] (RatFunc F) p

def GraphPin (f : RatFunc F) (a b : F) : Prop :=
  f.denom.eval a ≠ 0 ∧ b = RatFunc.eval (RingHom.id F) a f

def disc (f : RatFunc F) (a b : F) : RatFunc F :=
  let D := (Xr - Cr a) * (f - Cr b)
  D * (D - 4)

variable (K : Type*) [Field K] [Algebra (RatFunc F) K]

def ExceptionalParity (S : Finset F) : Prop :=
  ∀ (c : F) (p q : F[X]), p.eval c ≠ 0 → q.eval c ≠ 0 →
    IsSquare (algebraMap (RatFunc F) K ((Xr - Cr c) * poly p / poly q)) → c ∈ S

def squarePins (f : RatFunc F) : Set (F × F) :=
  {v | GraphPin f v.1 v.2 ∧ IsSquare (algebraMap (RatFunc F) K (disc f v.1 v.2))}

variable {K}

theorem GraphPin.cross {f : RatFunc F} {a b : F} (h : GraphPin f a b)
    {p q : F[X]} (hq : q ≠ 0) (hf : f = poly p / poly q) :
    b * q.eval a = p.eval a := by
  have hb : b * f.denom.eval a = f.num.eval a := by
    apply (eq_div_iff h.1).mp
    simpa [RatFunc.eval] using h.2
  have hx := congrArg (Polynomial.eval a) ((RatFunc.num_mul_eq_mul_denom_iff hq).2 hf)
  simp only [Polynomial.eval_mul] at hx
  apply mul_right_cancel₀ h.1
  linear_combination q.eval a * hb + hx

private theorem X_sub_C_ne (Z : F) : (Xr - Cr Z : RatFunc F) ≠ 0 := by
  simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero Z)

theorem degree_one_forms (f : RatFunc F) (hn : f.num.natDegree ≤ 1)
    (hd : f.denom.natDegree ≤ 1) (hnc : ∀ d : F, f ≠ Cr d) :
    (∃ k d : F, k ≠ 0 ∧ f = Cr k * Xr + Cr d) ∨
    (∃ Z W R : F, R ≠ 0 ∧ f = Cr W + Cr R / (Xr - Cr Z)) := by
  obtain ⟨m, n, hnum⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hn
  by_cases h₀ : f.denom.natDegree = 0
  · have hden := f.monic_denom.natDegree_eq_zero.mp h₀
    have hf : f = Cr m * Xr + Cr n := by
      calc
        f = poly f.num / poly f.denom := f.num_div_denom.symm
        _ = _ := by simp [poly, hnum, hden]
    exact Or.inl ⟨m, n, fun hm => hnc n (by simpa [hm] using hf), hf⟩
  · let Z := -f.denom.coeff 0
    let R := n + m * Z
    have hden : f.denom = Xp - Cp Z := by
      simpa [Z] using f.monic_denom.eq_X_add_C (by omega)
    have hf : f = Cr m + Cr R / (Xr - Cr Z) := by
      calc
        f = poly f.num / poly f.denom := f.num_div_denom.symm
        _ = (Cr m * Xr + Cr n) / (Xr - Cr Z) := by simp [poly, hnum, hden]
        _ = _ := by
          simp only [R, map_add, map_mul]
          field_simp [X_sub_C_ne Z]
          ring
    exact Or.inr ⟨Z, m, R, fun hR => hnc m (by simpa [hR] using hf), hf⟩

theorem GraphPin.line {f : RatFunc F} {a b k d : F} (h : GraphPin f a b)
    (hf : f = Cr k * Xr + Cr d) : b = k * a + d := by
  have hx := h.cross (p := Cp k * Xp + Cp d) (q := 1) one_ne_zero (by simpa [poly] using hf)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, mul_one] at hx
  exact hx

theorem GraphPin.reciprocal {f : RatFunc F} {a b Z W R : F} (h : GraphPin f a b)
    (hf : f = Cr W + Cr R / (Xr - Cr Z)) : (a - Z) * (b - W) = R := by
  have hq := h.cross (p := Cp W * (Xp - Cp Z) + Cp R) (q := Xp - Cp Z)
    (Polynomial.X_sub_C_ne_zero Z) (by
      simp only [poly, map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [hf, eq_div_iff (X_sub_C_ne Z)]
      field_simp [X_sub_C_ne Z])
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_add] at hq
  linear_combination hq

section Shifts
variable [CharZero F] [IsAlgClosed F]

theorem exists_line_shift {k : F} (hk : k ≠ 0) : ∃ s : F, s ≠ 0 ∧ k * s ^ 2 = 4 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (4 / k) (by decide : 0 < 2)
  have he : k * s ^ 2 = 4 := by rw [hs]; field_simp
  exact ⟨s, fun e => by subst s; norm_num at he, he⟩

theorem exists_reciprocal_shifts {R : F} (hR : R ≠ 0) (hR1 : R ≠ 1) :
    ∃ s t : F, s * t = 1 ∧ R * (s + t) = 2 * R - 4 ∧ s ≠ 1 ∧ s ≠ t := by
  let B := 4 / R - 2
  let p : F[X] := Cp 1 * Xp ^ 2 + Cp B * Xp + Cp 1
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p (by
    rw [show p.degree = 2 from Polynomial.degree_quadratic (one_ne_zero : (1 : F) ≠ 0)]
    decide)
  have hroot : s ^ 2 + B * s + 1 = 0 := by simpa [p, Polynomial.IsRoot] using hs
  let t := -B - s
  have hst : s * t = 1 := by dsimp [t]; linear_combination -hroot
  have hsum : R * (s + t) = 2 * R - 4 := by dsimp [t, B]; field_simp; ring
  have h1 : s ≠ 1 := by
    intro e
    have et : t = 1 := by simpa [e] using hst
    rw [e, et] at hsum
    have : (4 : F) = 0 := by linear_combination hsum
    norm_num at this
  refine ⟨s, t, hst, hsum, h1, ?_⟩
  intro e
  rw [← e] at hst hsum
  have hp : (s - 1) * (s + 1) = 0 := by linear_combination hst
  have hm : s = -1 := by linear_combination (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h1)
  rw [hm] at hsum
  apply hR1
  linear_combination -hsum / 4

end Shifts

theorem line_shift_mem [CharZero F] {S : Finset F} (parity : ExceptionalParity K S)
    {f : RatFunc F} {a b k d s : F} (hf : f = Cr k * Xr + Cr d)
    (hk : k ≠ 0) (hs : s ≠ 0) (hks : k * s ^ 2 = 4)
    (hp : (a, b) ∈ squarePins K f) : a + s ∈ S := by
  obtain ⟨hpin, hsq⟩ := hp
  have hb : b = k * a + d := hpin.line hf
  let P : F[X] := Cp (k ^ 2) * (Xp - Cp a) ^ 2 * (Xp - Cp (a - s))
  have h2s : a + s - (a - s) = 2 * s := by ring
  have hP : P.eval (a + s) ≠ 0 := by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, add_sub_cancel_left, h2s]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ hs))
      (mul_ne_zero (by norm_num) hs)
  have hks' : Cr k * Cr s ^ 2 = (4 : RatFunc F) := by
    simpa only [map_mul, map_pow, map_ofNat] using congrArg (Cr : F →+* RatFunc F) hks
  have he : disc f a b = (Xr - Cr (a + s)) * poly P / poly (1 : F[X]) := by
    simp only [disc, hf, hb, P, poly, map_one, div_one, map_mul, map_pow, map_add,
      map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [← hks']
    ring
  rw [he] at hsq
  exact parity _ P 1 hP (by simp) hsq

private theorem reciprocal_delta {L : Type*} [Field L] (x u R s t : L)
    (hx : x ≠ 0) (hu : u ≠ 0) (hst : s * t = 1) (hsum : R * (s + t) = 2 * R - 4) :
    let D := (x - u) * (R / x - R / u)
    D * (D - 4) = (x - s * u) * (R ^ 2 * (x - u) ^ 2 * (x - t * u)) / (x * u) ^ 2 := by
  have hquad : R * (x - u) ^ 2 + 4 * x * u = R * (x - s * u) * (x - t * u) := by
    linear_combination x * u * hsum - R * u ^ 2 * hst
  dsimp only
  calc
    _ = (R * (x - u) ^ 2 * (R * (x - u) ^ 2 + 4 * x * u)) / (x * u) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [hquad]; ring

theorem reciprocal_shift_mem {S : Finset F} (parity : ExceptionalParity K S)
    {f : RatFunc F} {a b Z W R s t : F} (hf : f = Cr W + Cr R / (Xr - Cr Z))
    (hR : R ≠ 0) (hprod : s * t = 1) (hsum : R * (s + t) = 2 * R - 4)
    (hs1 : s ≠ 1) (hst : s ≠ t) (hp : (a, b) ∈ squarePins K f) :
    Z + s * (a - Z) ∈ S := by
  obtain ⟨hpin, hsq⟩ := hp
  let u := a - Z
  have hpin' : u * (b - W) = R := hpin.reciprocal hf
  have hu : u ≠ 0 := fun e => hR (by simpa [e] using hpin'.symm)
  have hs : s ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hb : b = W + R / u := by
    have hv : b - W = R / u := (eq_div_iff hu).2 (by rwa [mul_comm])
    linear_combination hv
  let T : F[X] := Xp - Cp Z
  let P : F[X] := Cp (R ^ 2) * (T - Cp u) ^ 2 * (T - Cp (t * u))
  let Q : F[X] := (T * Cp u) ^ 2
  have hsu : s * u - u ≠ 0 := by rw [← sub_one_mul]; exact mul_ne_zero (sub_ne_zero.mpr hs1) hu
  have htu : s * u - t * u ≠ 0 := by rw [← sub_mul]; exact mul_ne_zero (sub_ne_zero.mpr hst) hu
  have hP : P.eval (Z + s * u) ≠ 0 := by
    simp only [P, T, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, add_sub_cancel_left]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hR) (pow_ne_zero _ hsu)) htu
  have hQ : Q.eval (Z + s * u) ≠ 0 := by
    simp only [Q, T, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, add_sub_cancel_left]
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero hs hu) hu)
  let x : RatFunc F := Xr - Cr Z
  have hxa : Xr - Cr a = x - Cr u := by simp only [x, u, map_sub]; ring
  have hxc : Xr - Cr (Z + s * u) = x - Cr s * Cr u := by simp only [x, map_add, map_mul]; ring
  have hD : (Xr - Cr a) * (f - Cr b) = (x - Cr u) * (Cr R / x - Cr R / Cr u) := by
    rw [hxa, hf, hb]
    simp only [x, map_add, map_div₀]
    ring
  have hprod' : Cr s * Cr t = (1 : RatFunc F) := by
    simpa only [map_mul, map_one] using congrArg (Cr : F →+* RatFunc F) hprod
  have hsum' : Cr R * (Cr s + Cr t) = (2 : RatFunc F) * Cr R - 4 := by
    simpa only [map_mul, map_add, map_sub, map_ofNat] using congrArg (Cr : F →+* RatFunc F) hsum
  have hu' : (Cr u : RatFunc F) ≠ 0 := (map_ne_zero Cr).2 hu
  have he : disc f a b = (Xr - Cr (Z + s * u)) * poly P / poly Q := by
    dsimp only [disc]
    rw [hD, hxc, reciprocal_delta x (Cr u) (Cr R) (Cr s) (Cr t) (X_sub_C_ne Z) hu' hprod' hsum']
    simp only [x, P, Q, T, poly, map_pow, map_sub, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [he] at hsq
  exact parity _ P Q hP hQ hsq

def UnitForm (f : RatFunc F) : Prop := ∃ Z W : F, f = Cr W + 1 / (Xr - Cr Z)

theorem map_disc (K : Type*) [Field K] [Algebra (RatFunc F) K] (f : RatFunc F) (a b : F) :
    algebraMap (RatFunc F) K (disc f a b) =
      let ι := algebraMap (RatFunc F) K
      let D := (ι Xr - ι (Cr a)) * (ι f - ι (Cr b))
      D * (D - 4) := by simp only [disc, map_mul, map_sub, map_ofNat]

structure UnitCertificate (K : Type*) [Field K] [Algebra (RatFunc F) K]
    (f : RatFunc F) (Z W : F) : Prop where
  form : f = Cr W + 1 / (Xr - Cr Z)
  row : let ι := algebraMap (RatFunc F) K
        (ι Xr - ι (Cr Z)) * (ι f - ι (Cr W)) = 1
  pins : ∀ a b : F, GraphPin f a b → (a - Z) * (b - W) = 1

theorem UnitForm.certificate (K : Type*) [Field K] [Algebra (RatFunc F) K]
    {f : RatFunc F} (h : UnitForm f) : ∃ Z W, UnitCertificate K f Z W := by
  obtain ⟨Z, W, hf⟩ := h
  have he : (Xr - Cr Z) * (f - Cr W) = 1 := by
    rw [hf, add_sub_cancel_left]
    field_simp [X_sub_C_ne Z]
  refine ⟨Z, W, hf, ?_, fun _ _ hp => hp.reciprocal (R := 1) (by simpa using hf)⟩
  simpa only [map_mul, map_sub, map_one] using congrArg (algebraMap (RatFunc F) K) he

variable [CharZero F] [IsAlgClosed F]

theorem unit_or_injection {S : Finset F} (parity : ExceptionalParity K S)
    (f : RatFunc F) (hn : f.num.natDegree ≤ 1) (hd : f.denom.natDegree ≤ 1)
    (hnc : ∀ d : F, f ≠ Cr d) :
    UnitForm f ∨ ∃ φ : F → F, Function.Injective φ ∧
      ∀ v ∈ squarePins K f, φ v.1 ∈ S := by
  rcases degree_one_forms f hn hd hnc with ⟨k, d, hk, hf⟩ | ⟨Z, W, R, hR, hf⟩
  · obtain ⟨s, hs, he⟩ := exists_line_shift hk
    exact Or.inr ⟨fun a => a + s, add_left_injective s, fun v hv =>
      line_shift_mem parity hf hk hs he hv⟩
  · by_cases hR1 : R = 1
    · exact Or.inl ⟨Z, W, by simpa [hR1] using hf⟩
    obtain ⟨s, t, hp, hsum, hs1, hst⟩ := exists_reciprocal_shifts hR hR1
    refine Or.inr ⟨fun a => Z + s * (a - Z), ?_, fun v hv =>
      reciprocal_shift_mem parity hf hR hp hsum hs1 hst hv⟩
    intro x y hxy
    exact sub_left_inj.mp (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hp) (add_left_cancel hxy))

theorem unit_or_bound {S : Finset F} (parity : ExceptionalParity K S)
    (f : RatFunc F) (hn : f.num.natDegree ≤ 1) (hd : f.denom.natDegree ≤ 1)
    (hnc : ∀ d : F, f ≠ Cr d) :
    UnitForm f ∨ ((squarePins K f).Finite ∧ (squarePins K f).ncard ≤ S.card) := by
  rcases unit_or_injection parity f hn hd hnc with h | ⟨φ, hφ, hmap⟩
  · exact Or.inl h
  let ψ (v : F × F) := φ v.1
  have hm : Set.MapsTo ψ (squarePins K f) (S : Set F) := hmap
  have hi : Set.InjOn ψ (squarePins K f) := by
    intro v hv w hw e
    have e₁ : v.1 = w.1 := hφ e
    exact Prod.ext e₁ (hv.1.2.trans (e₁ ▸ hw.1.2.symm))
  refine Or.inr ⟨Set.Finite.of_injOn hm hi S.finite_toSet, ?_⟩
  simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard_of_injOn ψ hm hi S.finite_toSet

theorem terminal_of_infinite {S : Finset F} (parity : ExceptionalParity K S)
    (f : RatFunc F) (hn : f.num.natDegree ≤ 1) (hd : f.denom.natDegree ≤ 1)
    (hnc : ∀ d : F, f ≠ Cr d) (hinf : (squarePins K f).Infinite) :
    ∃ Z W, UnitCertificate K f Z W :=
  ((unit_or_bound parity f hn hd hnc).resolve_right (fun h => hinf h.1)).certificate K

end
end Erdos104.FinitePins
