import Submission.QuadraticCertificates

/-!
# The full arithmetic model for rational-distance planar configurations

Necessity starts with arbitrary real planar points.  Rationality is assumed
only for their distances.  Three noncollinear anchors determine a translated
rotation in which all horizontal coordinates are rational and all vertical
coordinates are rational multiples of one nonzero real number.  Its square
is the common positive rational characteristic; squarefreeness is not needed.

The determinant converses below and explicit polynomial transformation laws
allow the geometric general-position conditions to be recovered as the exact
rational tests of `QuadraticCertificate`.

This is an equivalence of existence predicates, not a proof of existence for
arbitrary cardinalities.
-/

namespace Erdos213Certificates

open EuclideanGeometry

/-- In the real plane, vanishing of the triangle determinant implies
collinearity, including degenerate triples. -/
theorem collinear_of_tripleDet_eq_zero {ι : Type*} (p : ι → Plane) (i j k : ι)
    (h : tripleDet (fun a => p a 0) (fun a => p a 1) i j k = 0) :
    Collinear ℝ {p i, p j, p k} := by
  by_cases hx : p j 0 - p i 0 = 0
  · by_cases hy : p j 1 - p i 1 = 0
    · have heq : p j = p i := by
        ext a
        fin_cases a <;> dsimp <;> linarith
      simpa [heq] using collinear_pair ℝ (p i) (p k)
    · apply (collinear_iff_of_mem (show p i ∈ ({p i, p j, p k} : Set Plane)
        by simp)).mpr
      refine ⟨p j - p i, ?_⟩
      intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact ⟨0, by simp⟩
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact ⟨1, by simp⟩
      have hq' : q = p k := Set.mem_singleton_iff.mp hq
      subst q
      refine ⟨(p k 1 - p i 1) / (p j 1 - p i 1), ?_⟩
      ext a
      fin_cases a
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        change p k 0 = (p k 1 - p i 1) / (p j 1 - p i 1) * (p j 0 - p i 0) + p i 0
        dsimp [tripleDet] at h
        have hk : p k 0 - p i 0 = 0 := by
          apply (mul_eq_zero.mp (show (p j 1 - p i 1) * (p k 0 - p i 0) = 0
            by rw [hx] at h; linarith)).resolve_left hy
        rw [hx, mul_zero, zero_add]
        linarith
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        change p k 1 = (p k 1 - p i 1) / (p j 1 - p i 1) * (p j 1 - p i 1) + p i 1
        rw [div_mul_cancel₀ _ hy]
        ring
  · apply (collinear_iff_of_mem (show p i ∈ ({p i, p j, p k} : Set Plane)
      by simp)).mpr
    refine ⟨p j - p i, ?_⟩
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨0, by simp⟩
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨1, by simp⟩
    have hq' : q = p k := Set.mem_singleton_iff.mp hq
    subst q
    refine ⟨(p k 0 - p i 0) / (p j 0 - p i 0), ?_⟩
    ext a
    fin_cases a
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      change p k 0 = (p k 0 - p i 0) / (p j 0 - p i 0) * (p j 0 - p i 0) + p i 0
      rw [div_mul_cancel₀ _ hx]
      ring
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      change p k 1 = (p k 0 - p i 0) / (p j 0 - p i 0) * (p j 1 - p i 1) + p i 1
      dsimp [tripleDet] at h
      field_simp [hx]
      nlinarith only [h]

/-- Exact characterization of collinearity by the triangle polynomial. -/
theorem collinear_iff_tripleDet_eq_zero {ι : Type*} (p : ι → Plane) (i j k : ι) :
    Collinear ℝ {p i, p j, p k} ↔
      tripleDet (fun a => p a 0) (fun a => p a 1) i j k = 0 :=
  ⟨tripleDet_eq_zero_of_collinear p i j k, collinear_of_tripleDet_eq_zero p i j k⟩

/-- Solving two independent linear equations also solves a third precisely
when the corresponding three-by-three determinant vanishes. -/
private theorem circle_linear_system (x₁ y₁ q₁ x₂ y₂ q₂ x₃ y₃ q₃ : ℝ)
    (ht : x₁ * y₂ - y₁ * x₂ ≠ 0)
    (hz : x₁ * (y₂ * q₃ - q₂ * y₃) - y₁ * (x₂ * q₃ - q₂ * x₃) +
      q₁ * (x₂ * y₃ - y₂ * x₃) = 0) :
    let cx := (q₁ * y₂ - q₂ * y₁) / (2 * (x₁ * y₂ - y₁ * x₂))
    let cy := (x₁ * q₂ - x₂ * q₁) / (2 * (x₁ * y₂ - y₁ * x₂))
    q₁ = 2 * cx * x₁ + 2 * cy * y₁ ∧
    q₂ = 2 * cx * x₂ + 2 * cy * y₂ ∧
    q₃ = 2 * cx * x₃ + 2 * cy * y₃ := by
  have ht' : y₂ * x₁ - y₁ * x₂ ≠ 0 := by simpa only [mul_comm x₁ y₂] using ht
  dsimp
  constructor
  · field_simp [ht, ht']
    ring
  constructor
  · field_simp [ht, ht']
    ring
  · field_simp [ht, ht']
    nlinarith only [hz]

/-- A vanishing circle polynomial is sufficient for cosphericity when the
first three points are noncollinear.  The center is obtained by solving an
explicit nonsingular two-by-two linear system. -/
theorem cospherical_of_circleDet_eq_zero {ι : Type*} (p : ι → Plane) (i j k l : ι)
    (ht : tripleDet (fun a => p a 0) (fun a => p a 1) i j k ≠ 0)
    (hz : circleDet (fun a => p a 0) (fun a => p a 1) i j k l = 0) :
    Cospherical {p i, p j, p k, p l} := by
  let q := fun a => p a 0 ^ 2 + p a 1 ^ 2
  let t := tripleDet (fun a => p a 0) (fun a => p a 1) i j k
  let cx := ((q j - q i) * (p k 1 - p i 1) - (q k - q i) * (p j 1 - p i 1)) /
    (2 * t)
  let cy := ((p j 0 - p i 0) * (q k - q i) - (p k 0 - p i 0) * (q j - q i)) /
    (2 * t)
  let o : Plane := WithLp.toLp 2 ![cx, cy]
  have hs := circle_linear_system
    (p j 0 - p i 0) (p j 1 - p i 1) (q j - q i)
    (p k 0 - p i 0) (p k 1 - p i 1) (q k - q i)
    (p l 0 - p i 0) (p l 1 - p i 1) (q l - q i) ht hz
  change q j - q i = 2 * cx * (p j 0 - p i 0) + 2 * cy * (p j 1 - p i 1) ∧
    q k - q i = 2 * cx * (p k 0 - p i 0) + 2 * cy * (p k 1 - p i 1) ∧
    q l - q i = 2 * cx * (p l 0 - p i 0) + 2 * cy * (p l 1 - p i 1) at hs
  have hd (a : ι)
      (ha : q a - q i = 2 * cx * (p a 0 - p i 0) + 2 * cy * (p a 1 - p i 1)) :
      dist (p a) o = dist (p i) o := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_coordinates, dist_sq_coordinates]
    change (p a 0 - cx) ^ 2 + (p a 1 - cy) ^ 2 =
      (p i 0 - cx) ^ 2 + (p i 1 - cy) ^ 2
    dsimp [q] at ha
    nlinarith only [ha]
  refine ⟨o, dist (p i) o, ?_⟩
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · rfl
  · exact hd j hs.1
  · exact hd k hs.2.1
  · exact hd l hs.2.2

/-- Exact circle test in the noncollinear case. -/
theorem cospherical_iff_circleDet_eq_zero {ι : Type*} (p : ι → Plane) (i j k l : ι)
    (ht : tripleDet (fun a => p a 0) (fun a => p a 1) i j k ≠ 0) :
    Cospherical {p i, p j, p k, p l} ↔
      circleDet (fun a => p a 0) (fun a => p a 1) i j k l = 0 :=
  ⟨circleDet_eq_zero_of_cospherical p i j k l,
    cospherical_of_circleDet_eq_zero p i j k l ht⟩

/-- Translation leaves the triangle polynomial unchanged. -/
theorem tripleDet_translate {ι R : Type*} [CommRing R] (x y : ι → R) (a b : R)
    (i j k : ι) :
    tripleDet (fun s => x s - a) (fun s => y s - b) i j k = tripleDet x y i j k := by
  dsimp [tripleDet]
  ring

/-- Translation leaves the circle polynomial unchanged. -/
theorem circleDet_translate {ι R : Type*} [CommRing R] (x y : ι → R) (a b : R)
    (i j k l : ι) :
    circleDet (fun s => x s - a) (fun s => y s - b) i j k l =
      circleDet x y i j k l := by
  dsimp [circleDet]
  ring

/-- Polynomial transformation law for an oriented similarity. -/
theorem tripleDet_rotate {ι R : Type*} [CommRing R] (x y : ι → R) (u v : R)
    (i j k : ι) :
    tripleDet (fun s => u * x s + v * y s) (fun s => -v * x s + u * y s) i j k =
      (u ^ 2 + v ^ 2) * tripleDet x y i j k := by
  dsimp [tripleDet]
  ring

/-- The circle polynomial has degree four under an oriented similarity. -/
theorem circleDet_rotate {ι R : Type*} [CommRing R] (x y : ι → R) (u v : R)
    (i j k l : ι) :
    circleDet (fun s => u * x s + v * y s) (fun s => -v * x s + u * y s) i j k l =
      (u ^ 2 + v ^ 2) ^ 2 * circleDet x y i j k l := by
  dsimp [circleDet]
  ring

/-- Reconstruct a common quadratic coordinate model from an arbitrary real
point family with rational distances and three noncollinear anchors.  The
factor `h` records the orientation and satisfies `h² = D`.  Both determinant
identities hold for every ordered tuple, not only distinct indices. -/
theorem exists_quadratic_normal_form {ι : Type*} (p : ι → Plane) (a b c : ι)
    (hab : p a ≠ p b)
    (habc : tripleDet (fun i => p i 0) (fun i => p i 1) a b c ≠ 0)
    (d : ι → ι → ℚ) (hd : ∀ i j, dist (p i) (p j) = (d i j : ℝ)) :
    ∃ (D : ℚ) (x y : ι → ℚ) (h : ℝ),
      0 < D ∧ h ≠ 0 ∧ h ^ 2 = (D : ℝ) ∧
      (∀ i j, d i j ^ 2 = (x i - x j) ^ 2 + D * (y i - y j) ^ 2) ∧
      (∀ i j k, tripleDet (fun s => p s 0) (fun s => p s 1) i j k =
        h * (tripleDet x y i j k : ℚ)) ∧
      (∀ i j k l, circleDet (fun s => p s 0) (fun s => p s 1) i j k l =
        h * (weightedCircleDet D x y i j k l : ℚ)) := by
  let L : ℚ := d a b
  have hLpos : 0 < (L : ℝ) := by
    change 0 < (d a b : ℝ)
    rw [← hd]
    exact dist_pos.mpr hab
  have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
  have hLsq : (p b 0 - p a 0) ^ 2 + (p b 1 - p a 1) ^ 2 = (L : ℝ) ^ 2 := by
    rw [← dist_sq_coordinates, dist_comm, hd]
  let u : ℝ := (p b 0 - p a 0) / (L : ℝ)
  let v : ℝ := (p b 1 - p a 1) / (L : ℝ)
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]
    rw [div_pow, div_pow, ← add_div, hLsq, div_self (pow_ne_zero _ hL0)]
  let X := fun i => u * (p i 0 - p a 0) + v * (p i 1 - p a 1)
  let Y := fun i => -v * (p i 0 - p a 0) + u * (p i 1 - p a 1)
  have hXa : X a = 0 := by simp [X]
  have hYa : Y a = 0 := by simp [Y]
  have hXb : X b = (L : ℝ) := by
    dsimp [X, u, v]
    field_simp [hL0]
    nlinarith only [hLsq]
  have hYb : Y b = 0 := by dsimp [Y, u, v]; ring
  have htr (i j k : ι) : tripleDet X Y i j k =
      tripleDet (fun s => p s 0) (fun s => p s 1) i j k := by
    dsimp [X, Y]
    rw [tripleDet_rotate, huv, one_mul, tripleDet_translate]
  have hcir (i j k l : ι) : circleDet X Y i j k l =
      circleDet (fun s => p s 0) (fun s => p s 1) i j k l := by
    dsimp [X, Y]
    rw [circleDet_rotate, huv, one_pow, one_mul, circleDet_translate]
  have hsq (i j : ι) : (X i - X j) ^ 2 + (Y i - Y j) ^ 2 = (d i j : ℝ) ^ 2 := by
    calc
      _ = (u ^ 2 + v ^ 2) * ((p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2) := by
        dsimp [X, Y]
        ring
      _ = _ := by rw [huv, one_mul, ← dist_sq_coordinates, hd]
  let x : ι → ℚ := fun i => (d i a ^ 2 + L ^ 2 - d i b ^ 2) / (2 * L)
  have hx (i : ι) : (x i : ℝ) = X i := by
    dsimp [x]
    push_cast
    apply (div_eq_iff (mul_ne_zero two_ne_zero hL0)).mpr
    have h₁ := hsq i a
    have h₂ := hsq i b
    rw [hXa, hYa, sub_zero, sub_zero] at h₁
    rw [hXb, hYb, sub_zero] at h₂
    nlinarith only [h₁, h₂]
  have hYc : Y c ≠ 0 := by
    intro hc
    apply habc
    rw [← htr a b c]
    dsimp [tripleDet]
    rw [hYa, hYb, hc]
    ring
  let D : ℚ := d c a ^ 2 - x c ^ 2
  have hD : (D : ℝ) = Y c ^ 2 := by
    dsimp [D]
    push_cast
    rw [hx]
    have hc := hsq c a
    rw [hXa, hYa, sub_zero, sub_zero] at hc
    nlinarith only [hc]
  have hDposR : 0 < (D : ℝ) := by rw [hD]; exact sq_pos_of_ne_zero hYc
  have hDpos : 0 < D := by exact_mod_cast hDposR
  let y : ι → ℚ := fun i =>
    (d i a ^ 2 + d c a ^ 2 - d i c ^ 2 - 2 * x i * x c) / (2 * D)
  have hy (i : ι) : Y i = Y c * (y i : ℝ) := by
    have hn : (d i a : ℝ) ^ 2 + (d c a : ℝ) ^ 2 - (d i c : ℝ) ^ 2 -
        2 * (x i : ℝ) * (x c : ℝ) = 2 * Y i * Y c := by
      rw [hx, hx]
      have h₁ := hsq i a
      have h₂ := hsq c a
      have h₃ := hsq i c
      rw [hXa, hYa, sub_zero, sub_zero] at h₁ h₂
      nlinarith only [h₁, h₂, h₃]
    dsimp [y]
    push_cast
    rw [hn, hD]
    field_simp [hYc]
  have hxfun : X = fun i => (x i : ℝ) := funext fun i => (hx i).symm
  have hyfun : Y = fun i => Y c * (y i : ℝ) := funext hy
  refine ⟨D, x, y, Y c, hDpos, hYc, hD.symm, ?_, ?_, ?_⟩
  · intro i j
    have hs := hsq i j
    rw [← hx i, ← hx j, hy i, hy j, ← mul_sub, mul_pow, ← hD] at hs
    exact_mod_cast hs.symm
  · intro i j k
    calc
      _ = tripleDet X Y i j k := (htr i j k).symm
      _ = tripleDet (fun s => (x s : ℝ)) (fun s => Y c * (y s : ℝ)) i j k :=
        congrArg₂ (fun f g => tripleDet f g i j k) hxfun hyfun
      _ = _ := by rw [tripleDet_mul_y, tripleDet_ratCast]
  · intro i j k l
    calc
      _ = circleDet X Y i j k l := (hcir i j k l).symm
      _ = circleDet (fun s => (x s : ℝ)) (fun s => Y c * (y s : ℝ)) i j k l :=
        congrArg₂ (fun f g => circleDet f g i j k l) hxfun hyfun
      _ = _ := by rw [circleDet_mul_y, ← hD, weightedCircleDet_ratCast]

/-- Necessity for an enumerated real point family.  Only the distances are
assumed rational.  Three points suffice to choose the noncollinear frame. -/
theorem quadraticCertificate_of_rational_points {n : ℕ} (hn : 3 ≤ n)
    (p : Fin n → Plane) (hp : Function.Injective p)
    (htri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ {p i, p j, p k})
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ Cospherical {p i, p j, p k, p l})
    (hdist : ∀ i j, dist (p i) (p j) ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    Nonempty (QuadraticCertificate n) := by
  classical
  choose d hd using hdist
  have hd' (i j : Fin n) : dist (p i) (p j) = (d i j : ℝ) := (hd i j).symm
  have ht (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      tripleDet (fun s => p s 0) (fun s => p s 1) i j k ≠ 0 := by
    intro hz
    exact htri i j k hij hjk hik (collinear_of_tripleDet_eq_zero p i j k hz)
  have hc (i j k l : Fin n)
      (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      circleDet (fun s => p s 0) (fun s => p s 1) i j k l ≠ 0 := by
    intro hz
    exact hcircle i j k l hij hik hil hjk hjl hkl
      (cospherical_of_circleDet_eq_zero p i j k l (ht i j k hij hjk hik) hz)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hbc : b ≠ c := by simp [b, c]
  have hac : a ≠ c := by simp [a, c]
  obtain ⟨D, x, y, h, hDpos, _, _, hsq, htr, hcir⟩ :=
    exists_quadratic_normal_form p a b c (fun heq => hab (hp heq))
      (ht a b c hab hbc hac) d hd'
  refine ⟨{
    D := D
    D_pos := hDpos
    x := x
    y := y
    d := d
    coordinates_injective := ?_
    triple_nonzero := ?_
    circle_nonzero := ?_
    distance_nonneg := ?_
    distance_sq := hsq
  }⟩
  · intro i j heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    have hs := hsq i j
    change x i = x j at hx
    change y i = y j at hy
    rw [hx, hy] at hs
    have hz : d i j = 0 := by nlinarith only [hs]
    apply hp
    apply dist_eq_zero.mp
    rw [hd', hz, Rat.cast_zero]
  · intro i j k hij hjk hik hz
    apply ht i j k hij hjk hik
    rw [htr, hz, Rat.cast_zero, mul_zero]
  · intro i j k l hij hik hil hjk hjl hkl hz
    apply hc i j k l hij hik hil hjk hjl hkl
    rw [hcir, hz, Rat.cast_zero, mul_zero]
  · intro i j
    have hnonneg : 0 ≤ (d i j : ℝ) := by rw [← hd']; exact dist_nonneg
    exact_mod_cast hnonneg

/-- Every rational-distance configuration with at least three points admits
all the finite rational tests of a quadratic certificate.  Its original real
coordinates need not be rational, or even algebraic. -/
theorem RationalConfiguration.quadraticCertificate {n : ℕ}
    (h : RationalConfiguration n) (hn : 3 ≤ n) :
    Nonempty (QuadraticCertificate n) := by
  classical
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := h
  let : Fintype S := hfin.fintype
  have hcard' : Fintype.card S = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq hcard').symm
  let p : Fin n → Plane := fun i => (e i : Plane)
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  refine quadraticCertificate_of_rational_points hn p hp ?_ ?_ ?_
  · intro i j k hij hjk hik
    exact htri (e i).property (e j).property (e k).property
      (fun h => hij (hp h)) (fun h => hjk (hp h)) (fun h => hik (hp h))
  · intro i j k l hij hik hil hjk hjl hkl
    have hT : ({p i, p j, p k, p l} : Set Plane) ⊆ S := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (e i).property
      · exact (e j).property
      · exact (e k).property
      · exact (e l).property
    have hTcard : ({p i, p j, p k, p l} : Set Plane).ncard = 4 := by
      exact Set.ncard_eq_four.mpr ⟨p i, p j, p k, p l,
        (fun h => hij (hp h)), (fun h => hik (hp h)), (fun h => hil (hp h)),
        (fun h => hjk (hp h)), (fun h => hjl (hp h)), (fun h => hkl (hp h)), rfl⟩
    exact hcircle _ hT hTcard
  · intro i j
    by_cases hij : p i = p j
    · exact ⟨0, by simp [hij]⟩
    · exact hdist (e i).property (e j).property hij

/-- The full arithmetic-model equivalence, with exactly the geometric
hypotheses of `RationalConfiguration`.  In particular, no rationality of
Cartesian coordinates is assumed in the forward implication. -/
theorem rationalConfiguration_iff_quadraticCertificate {n : ℕ} (hn : 4 ≤ n) :
    RationalConfiguration n ↔ Nonempty (QuadraticCertificate n) := by
  constructor
  · intro h
    exact h.quadraticCertificate (by omega)
  · rintro ⟨C⟩
    exact C.rationalConfiguration

/-- The same complete arithmetic model for integral-distance existence,
using the already proved denominator-clearing reduction.  This equivalence
does not prove that configurations exist for all cardinalities. -/
theorem configuration_iff_quadraticCertificate {n : ℕ} (hn : 4 ≤ n) :
    Configuration n ↔ Nonempty (QuadraticCertificate n) :=
  (configuration_iff_rationalConfiguration n).trans
    (rationalConfiguration_iff_quadraticCertificate hn)

end Erdos213Certificates

-- Trust audit: only propext, Classical.choice, and Quot.sound are allowed.
#print axioms Erdos213Certificates.collinear_of_tripleDet_eq_zero
#print axioms Erdos213Certificates.collinear_iff_tripleDet_eq_zero
#print axioms Erdos213Certificates.cospherical_of_circleDet_eq_zero
#print axioms Erdos213Certificates.cospherical_iff_circleDet_eq_zero
#print axioms Erdos213Certificates.tripleDet_translate
#print axioms Erdos213Certificates.circleDet_translate
#print axioms Erdos213Certificates.tripleDet_rotate
#print axioms Erdos213Certificates.circleDet_rotate
#print axioms Erdos213Certificates.exists_quadratic_normal_form
#print axioms Erdos213Certificates.quadraticCertificate_of_rational_points
#print axioms Erdos213Certificates.RationalConfiguration.quadraticCertificate
#print axioms Erdos213Certificates.rationalConfiguration_iff_quadraticCertificate
#print axioms Erdos213Certificates.configuration_iff_quadraticCertificate
