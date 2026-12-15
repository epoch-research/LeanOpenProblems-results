import Mathlib

/-!
# Local-incidence moments for bad-cycle counting

For a family of objects `P`, suppose each object is incident to at most
`q` elements of `X`.  Then the sum of squared incidence degrees on `X` is
at most `q * |P|^2`.  Combining this with Cauchy--Schwarz gives a weighted
three-index estimate, useful for counting bad homomorphic cycles.  These
lemmas control incidences in individual neighborhoods only; there is no
assumption that a conflict class is globally bounded.
-/

open Finset
open scoped BigOperators Classical

namespace E571ConflictIncidence

variable {X W : Type*} [Fintype X] [DecidableEq W]

/-- Number of objects in `P` incident to a prescribed element of `X`. -/
noncomputable def incidenceCount (P : Finset W) (R : X → W → Prop) (x : X) : ℕ :=
  (P.filter (R x)).card

/-- Double counting incidences gives the first-moment bound. -/
theorem sum_incidence_le (P : Finset W) (R : X → W → Prop) (q : ℕ)
    (hlocal : ∀ w ∈ P, ((univ : Finset X).filter fun x => R x w).card ≤ q) :
    (∑ x : X, incidenceCount P R x) ≤ q * P.card := by
  classical
  calc
    (∑ x : X, incidenceCount P R x) =
        ∑ x : X, ∑ w ∈ P, if R x w then 1 else 0 := by
      simp only [incidenceCount, Finset.card_filter]
    _ = ∑ w ∈ P, ∑ x : X, if R x w then 1 else 0 := by rw [Finset.sum_comm]
    _ = ∑ w ∈ P, ((univ : Finset X).filter fun x => R x w).card := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.card_filter]
    _ ≤ ∑ _w ∈ P, q := Finset.sum_le_sum (fun w hw => hlocal w hw)
    _ = q * P.card := by simp [Nat.mul_comm]

/-- The second moment of the incidence degrees is controlled by the local
column bound.  A single element of `X` may be incident to all of `P`; no
maximum row degree is required. -/
theorem sum_incidence_sq_le (P : Finset W) (R : X → W → Prop) (q : ℕ)
    (hlocal : ∀ w ∈ P, ((univ : Finset X).filter fun x => R x w).card ≤ q) :
    (∑ x : X, (incidenceCount P R x)^2) ≤ q * P.card^2 := by
  classical
  have hpoint (x : X) : incidenceCount P R x ≤ P.card := Finset.card_filter_le _ _
  have hfirst := sum_incidence_le P R q hlocal
  calc
    (∑ x : X, (incidenceCount P R x)^2) ≤
        ∑ x : X, P.card * incidenceCount P R x := by
      apply Finset.sum_le_sum
      intro x hx
      have h := Nat.mul_le_mul_right (incidenceCount P R x) (hpoint x)
      simpa [pow_two, Nat.mul_comm] using h
    _ = P.card * (∑ x : X, incidenceCount P R x) := by rw [Finset.mul_sum]
    _ ≤ P.card * (q * P.card) := Nat.mul_le_mul_left _ hfirst
    _ = q * P.card^2 := by ring

section Weighted

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- The first weight is present only on eligible `(x,y)` pairs. -/
noncomputable def eligibleWeight (A : X → Z → ℕ) (E : X → Y → Prop)
    (xyz : X × Y × Z) : ℕ :=
  if E xyz.1 xyz.2.1 then A xyz.1 xyz.2.2 else 0

/-- Number of objects in the `(y,z)` family that are eligible and conflict
with the first coordinate. -/
noncomputable def eligibleIncidence (P : Y → Z → Finset W)
    (E : X → Y → Prop) (C : X → Y → W → Prop) (xyz : X × Y × Z) : ℕ :=
  incidenceCount (P xyz.2.1 xyz.2.2) (fun x w => E x xyz.2.1 ∧ C x xyz.2.1 w) xyz.1

/-- The weighted count of all eligible incidences. -/
noncomputable def weightedIncidence (A : X → Z → ℕ) (P : Y → Z → Finset W)
    (E : X → Y → Prop) (C : X → Y → W → Prop) : ℕ :=
  ∑ xyz : X × Y × Z, eligibleWeight A E xyz * eligibleIncidence P E C xyz

/-- The eligible weights have second moment at most the local `Y`-degree
times the second moment of `A`. -/
theorem eligibleWeight_sq_le (A : X → Z → ℕ) (E : X → Y → Prop) (D : ℕ)
    (hdegree : ∀ x, ((univ : Finset Y).filter (E x)).card ≤ D) :
    (∑ xyz : X × Y × Z, (eligibleWeight A E xyz)^2) ≤
      D * ∑ x : X, ∑ z : Z, (A x z)^2 := by
  classical
  have hpoint (x : X) (z : Z) :
      (∑ y : Y, (if E x y then A x z else 0)^2) ≤ D * (A x z)^2 := by
    calc
      (∑ y : Y, (if E x y then A x z else 0)^2) =
          ((univ : Finset Y).filter (E x)).card * (A x z)^2 := by
        simp [Finset.sum_ite]
      _ ≤ D * (A x z)^2 := Nat.mul_le_mul_right _ (hdegree x)
  have hsum : (∑ x : X, ∑ y : Y, ∑ z : Z, (if E x y then A x z else 0)^2) ≤
      D * ∑ x : X, ∑ z : Z, (A x z)^2 := by
    calc
      (∑ x : X, ∑ y : Y, ∑ z : Z, (if E x y then A x z else 0)^2) =
          ∑ x : X, ∑ z : Z, ∑ y : Y, (if E x y then A x z else 0)^2 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact Finset.sum_comm
      _ ≤ ∑ x : X, ∑ z : Z, D * (A x z)^2 := by
        apply Finset.sum_le_sum
        intro x hx
        exact Finset.sum_le_sum (fun z hz => hpoint x z)
      _ = D * ∑ x : X, ∑ z : Z, (A x z)^2 := by simp only [Finset.mul_sum]
  simpa only [eligibleWeight, Fintype.sum_prod_type] using hsum

/-- The eligible incidence degrees have second moment at most the local
conflict bound times the squared sizes of the object families. -/
theorem eligibleIncidence_sq_le (P : Y → Z → Finset W)
    (E : X → Y → Prop) (C : X → Y → W → Prop) (q : ℕ)
    (hlocal : ∀ y z w, w ∈ P y z →
      ((univ : Finset X).filter fun x => E x y ∧ C x y w).card ≤ q) :
    (∑ xyz : X × Y × Z, (eligibleIncidence P E C xyz)^2) ≤
      q * ∑ y : Y, ∑ z : Z, (P y z).card^2 := by
  classical
  have hpoint (y : Y) (z : Z) :
      (∑ x : X, (incidenceCount (P y z) (fun x w => E x y ∧ C x y w) x)^2) ≤
        q * (P y z).card^2 := by
    apply sum_incidence_sq_le (P y z) (fun x w => E x y ∧ C x y w) q
    intro w hw
    convert! hlocal y z w hw
  have hsum :
      (∑ x : X, ∑ y : Y, ∑ z : Z,
        (incidenceCount (P y z) (fun x w => E x y ∧ C x y w) x)^2) ≤
      q * ∑ y : Y, ∑ z : Z, (P y z).card^2 := by
    calc
      (∑ x : X, ∑ y : Y, ∑ z : Z,
          (incidenceCount (P y z) (fun x w => E x y ∧ C x y w) x)^2) =
          ∑ y : Y, ∑ z : Z, ∑ x : X,
            (incidenceCount (P y z) (fun x w => E x y ∧ C x y w) x)^2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y hy
        exact Finset.sum_comm
      _ ≤ ∑ y : Y, ∑ z : Z, q * (P y z).card^2 := by
        apply Finset.sum_le_sum
        intro y hy
        exact Finset.sum_le_sum (fun z hz => hpoint y z)
      _ = q * ∑ y : Y, ∑ z : Z, (P y z).card^2 := by simp only [Finset.mul_sum]
  simpa only [eligibleIncidence, Fintype.sum_prod_type] using hsum

/-- Weighted local-incidence Cauchy--Schwarz estimate.  Each `x` has at
most `D` eligible `y`, and each object in a fixed `(y,z)` family conflicts
with at most `q` eligible `x`.  There is no global conflict bound. -/
theorem weightedIncidence_sq_le (A : X → Z → ℕ) (P : Y → Z → Finset W)
    (E : X → Y → Prop) (C : X → Y → W → Prop) (D q : ℕ)
    (hdegree : ∀ x, ((univ : Finset Y).filter (E x)).card ≤ D)
    (hlocal : ∀ y z w, w ∈ P y z →
      ((univ : Finset X).filter fun x => E x y ∧ C x y w).card ≤ q) :
    (weightedIncidence A P E C)^2 ≤
      D*q * (∑ x : X, ∑ z : Z, (A x z)^2) *
        (∑ y : Y, ∑ z : Z, (P y z).card^2) := by
  classical
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (X × Y × Z))
    (eligibleWeight A E) (eligibleIncidence P E C)
  have hu := eligibleWeight_sq_le A E D hdegree
  have hv := eligibleIncidence_sq_le P E C q hlocal
  calc
    (weightedIncidence A P E C)^2 ≤
        (∑ xyz : X × Y × Z, (eligibleWeight A E xyz)^2) *
          (∑ xyz : X × Y × Z, (eligibleIncidence P E C xyz)^2) := hc
    _ ≤ (D * ∑ x : X, ∑ z : Z, (A x z)^2) *
        (q * ∑ y : Y, ∑ z : Z, (P y z).card^2) := Nat.mul_le_mul hu hv
    _ = _ := by ring

end Weighted

end E571ConflictIncidence
