import Submission.Erdos30SidonFiber
import Submission.Erdos30RingLineAlgebra
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Square-zero cyclic-image obstructions across arbitrary wraps

The finite theorems in this file are independent of any asserted Erdős 30
estimate.  They permit an arbitrary commutative ring and arbitrary chosen
units, as long as equal-color unit differences are square-zero and annihilated
by the indicated torsion parameter.  The scalar-line theorems also permit
repeated parameter witnesses and cyclic residues, and a global cyclic offset.
-/

namespace Erdos30RingLineBound

/-- The `n`-torsion of a cyclic group of order `v` has exactly `gcd(v,n)` elements. -/
lemma zmod_torsion_card (v : ℕ) [NeZero v] (n : ℕ) :
    (Finset.univ.filter (fun z : ZMod v => n • z = 0)).card = Nat.gcd v n := by
  classical
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod v) n
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card,
    AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] using h

/-- One-period Sidon rulers whose equal-color differences lie in the cyclic
    `n`-torsion satisfy the exact gcd-strengthened fiber bound. -/
theorem torsion_fiber_bound {κ : Type*} [DecidableEq κ] {v n : ℕ}
    (hv : 0 < v) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (hbound : ∀ x ∈ A, x < v) (color : ℕ → κ) (C : Finset κ)
    (hcolor : ∀ x ∈ A, color x ∈ C)
    (htor : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      n • ((x : ZMod v) - (y : ZMod v)) = 0) :
    A.card ^ 2 ≤ C.card * (A.card + 2 * (Nat.gcd v n - 1)) := by
  classical
  let : NeZero v := ⟨hv.ne'⟩
  let T : Finset (ZMod v) := Finset.univ.filter (fun z => n • z = 0)
  let H : Finset (ZMod v) := T.erase 0
  let D : Finset ℕ := H.image ZMod.val
  have hz : (0 : ZMod v) ∈ T := by simp [T]
  have hT : T.card = Nat.gcd v n := zmod_torsion_card v n
  have hH : H.card + 1 = T.card := Finset.card_erase_add_one hz
  have hD : D.card ≤ Nat.gcd v n - 1 := by
    have h := Finset.card_image_le (s := H) (f := ZMod.val)
    dsimp only [D]
    omega
  have hallowed : ∀ x ∈ A, ∀ y ∈ A, y < x → color x = color y → x - y ∈ D := by
    intro x hx y hy hyx hxy
    have hlt : x - y < v := by have hh := hbound x hx; omega
    have hcast : ((x - y : ℕ) : ZMod v) ≠ 0 := by
      intro h
      have hh := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt] at hh
      simp only [ZMod.val_zero] at hh
      omega
    have hmult : n • (((x - y : ℕ) : ZMod v)) = 0 := by
      rw [Nat.cast_sub (by omega : y ≤ x)]
      exact htor x hx y hy hxy
    apply Finset.mem_image.mpr
    refine ⟨((x - y : ℕ) : ZMod v), ?_, ZMod.val_natCast_of_lt hlt⟩
    apply Finset.mem_erase.mpr
    refine ⟨hcast, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmult⟩
  have h := Erdos30SidonFiber.sidon_color_difference_bound A hs color C hcolor D hallowed
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hD) _))

/-- The exact signed-difference count for an arbitrary number of periods.
    Equal-color signed differences must lie in `n`-torsion; every residue has
    at most `1 + floor(2L/v)` representatives in `[-L,L]`. -/
theorem torsion_fiber_multiperiod_bound {κ : Type*} [DecidableEq κ] {v n L : ℕ}
    (hv : 0 < v) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (hbound : ∀ x ∈ A, x ≤ L) (color : ℕ → κ) (C : Finset κ)
    (hcolor : ∀ x ∈ A, color x ∈ C)
    (htor : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      n • ((x : ZMod v) - (y : ZMod v)) = 0) :
    A.card ^ 2 ≤ C.card * (A.card + (2 * L / v + 1) * Nat.gcd v n) := by
  classical
  let : NeZero v := ⟨hv.ne'⟩
  let P := Erdos30SidonFiber.sameColorPairs A color
  let T : Finset (ZMod v) := Finset.univ.filter (fun z => n • z = 0)
  let Q := Finset.range (2 * L / v + 1)
  let shiftDiff : ℕ × ℕ → ℕ := fun z => z.1 + L - z.2
  let code : ℕ × ℕ → ZMod v × ℕ :=
    fun z => (((shiftDiff z : ℕ) : ZMod v) - (L : ZMod v), shiftDiff z / v)
  have hp : P.card ≤ (T ×ˢ Q).card := by
    apply Finset.card_le_card_of_injOn code
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_coe, P, Erdos30SidonFiber.sameColorPairs,
        Finset.mem_filter, Finset.mem_offDiag] at hxy
      have hx := hbound x hxy.1.1
      have hy := hbound y hxy.1.2.1
      have hmod : ((x + L - y : ℕ) : ZMod v) - (L : ZMod v) =
          (x : ZMod v) - (y : ZMod v) := by
        rw [Nat.cast_sub (by omega : y ≤ x + L), Nat.cast_add]
        abel
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [code, shiftDiff]
        rw [hmod]
        exact htor x hxy.1.1 y hxy.1.2.1 hxy.2
      · apply Finset.mem_range.mpr
        dsimp only [code, shiftDiff]
        have hh := Nat.div_le_div_right (c := v) (show x + L - y ≤ 2 * L by omega)
        omega
    · rintro ⟨x, y⟩ hxy ⟨z, w⟩ hzw heq
      simp only [Finset.mem_coe, P, Erdos30SidonFiber.sameColorPairs,
        Finset.mem_filter, Finset.mem_offDiag] at hxy hzw
      have hx := hbound x hxy.1.1
      have hy := hbound y hxy.1.2.1
      have hz := hbound z hzw.1.1
      have hw := hbound w hzw.1.2.1
      have hm := congrArg Prod.fst heq
      dsimp only [code, shiftDiff] at hm
      have hcast : ((x + L - y : ℕ) : ZMod v) = ((z + L - w : ℕ) : ZMod v) := by
        have hh := congrArg (fun t : ZMod v => t + (L : ZMod v)) hm
        simpa only [sub_add_cancel] using hh
      have hmod := congrArg ZMod.val hcast
      simp only [ZMod.val_natCast] at hmod
      have hdiv := congrArg Prod.snd heq
      dsimp only [code, shiftDiff] at hdiv
      have hdiff : x + L - y = z + L - w := by
        have h1 := Nat.mod_add_div (x + L - y) v
        have h2 := Nat.mod_add_div (z + L - w) v
        rw [hmod, hdiv] at h1
        omega
      have hadd : x + w = z + y := by omega
      have he := Erdos30Upper.sidon_difference_unique hs hxy.1.1 hxy.1.2.1
        hzw.1.1 hzw.1.2.1 hxy.1.2.2 hadd
      exact Prod.ext he.1 he.2
  have htc : T.card = Nat.gcd v n := zmod_torsion_card v n
  have hqc : Q.card = 2 * L / v + 1 := by simp [Q]
  rw [Finset.card_product, htc, hqc, mul_comm] at hp
  have hcs := Erdos30SidonFiber.color_pair_square_bound A color C hcolor
  exact hcs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _))

/-- Square-zero equal-color differences of units force the image differences
    into cyclic `n`-torsion.  This is an arbitrary-ring, arbitrary-homomorphism
    theorem, not a Sidon construction. -/
theorem square_zero_ring_image_bound {R κ : Type*} [CommRing R] [DecidableEq κ]
    {v n : ℕ} (hv : 0 < v) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (hbound : ∀ x ∈ A, x < v) (color : ℕ → κ) (C : Finset κ)
    (hcolor : ∀ x ∈ A, color x ∈ C) (u : ℕ → Rˣ)
    (φ : Rˣ →* Multiplicative (ZMod v)) (shift : ZMod v)
    (himage : ∀ x ∈ A, Multiplicative.toAdd (φ (u x)) = (x : ZMod v) + shift)
    (hsquare : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      ((u x : R) - (u y : R)) * ((u x : R) - (u y : R)) = 0)
    (hann : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      (n : R) * ((u x : R) - (u y : R)) = 0) :
    A.card ^ 2 ≤ C.card * (A.card + 2 * (Nat.gcd v n - 1)) := by
  apply torsion_fiber_bound hv A hs hbound color C hcolor
  intro x hx y hy hxy
  let d : R := (u x : R) - (u y : R)
  have heq : (u x : R) = (u y : R) + d := by dsimp [d]; ring
  have h := Erdos30RingLine.square_zero_quotient_torsion (u x) (u y) d n heq
    (hsquare x hx y hy hxy) (hann x hx y hy hxy)
  have hh := congrArg (fun w : Rˣ => Multiplicative.toAdd (φ w)) h
  simp only [map_pow, map_mul, map_inv, map_one, toAdd_pow, toAdd_mul, toAdd_inv,
    toAdd_one, himage x hx, himage y hy, ← sub_eq_add_neg] at hh
  have hcancel : ((x : ZMod v) + shift) - ((y : ZMod v) + shift) =
      (x : ZMod v) - (y : ZMod v) := by abel
  rw [hcancel] at hh
  exact hh
/-- Multi-period version of the arbitrary-ring square-zero image bound. -/
theorem square_zero_ring_image_multiperiod_bound
    {R κ : Type*} [CommRing R] [DecidableEq κ]
    {v n L : ℕ} (hv : 0 < v) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (hbound : ∀ x ∈ A, x ≤ L) (color : ℕ → κ) (C : Finset κ)
    (hcolor : ∀ x ∈ A, color x ∈ C) (u : ℕ → Rˣ)
    (φ : Rˣ →* Multiplicative (ZMod v)) (shift : ZMod v)
    (himage : ∀ x ∈ A, Multiplicative.toAdd (φ (u x)) = (x : ZMod v) + shift)
    (hsquare : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      ((u x : R) - (u y : R)) * ((u x : R) - (u y : R)) = 0)
    (hann : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      (n : R) * ((u x : R) - (u y : R)) = 0) :
    A.card ^ 2 ≤ C.card * (A.card + (2 * L / v + 1) * Nat.gcd v n) := by
  apply torsion_fiber_multiperiod_bound hv A hs hbound color C hcolor
  intro x hx y hy hxy
  let d : R := (u x : R) - (u y : R)
  have heq : (u x : R) = (u y : R) + d := by dsimp [d]; ring
  have h := Erdos30RingLine.square_zero_quotient_torsion (u x) (u y) d n heq
    (hsquare x hx y hy hxy) (hann x hx y hy hxy)
  have hh := congrArg (fun w : Rˣ => Multiplicative.toAdd (φ w)) h
  simp only [map_pow, map_mul, map_inv, map_one, toAdd_pow, toAdd_mul, toAdd_inv,
    toAdd_one, himage x hx, himage y hy, ← sub_eq_add_neg] at hh
  have hcancel : ((x : ZMod v) + shift) - ((y : ZMod v) + shift) =
      (x : ZMod v) - (y : ZMod v) := by abel
  rw [hcancel] at hh
  exact hh

/-- The exact multi-period bound for a scalar line in any commutative ring
    annihilated by `a*b`, where `b` divides `a`.  Marks may reuse parameter
    witnesses and residues, and no injectivity of the cyclic image is assumed. -/
theorem scalar_line_multiperiod_bound {R : Type*} [CommRing R] {v a b L : ℕ}
    (hv : 0 < v) (ha : 0 < a) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (hbound : ∀ x ∈ A, x ≤ L) (u : ℕ → Rˣ)
    (φ : Rˣ →* Multiplicative (ZMod v)) (shift : ZMod v)
    (himage : ∀ x ∈ A, Multiplicative.toAdd (φ (u x)) = (x : ZMod v) + shift)
    (hzero : ((a * b : ℕ) : R) = 0) (hdiv : b ∣ a)
    (θ : R) (par : ℕ → ℤ)
    (hline : ∀ x ∈ A, (u x : R) = θ + (par x : R)) :
    A.card ^ 2 ≤ a * (A.card + (2 * L / v + 1) * Nat.gcd v b) := by
  classical
  let : NeZero a := ⟨ha.ne'⟩
  let color : ℕ → ZMod a := fun x => (par x : ZMod a)
  have hmul : (a : R) * (b : R) = 0 := by simpa only [Nat.cast_mul] using hzero
  obtain ⟨t, ht⟩ := hdiv
  have heq : (a : R) = (b : R) * (t : R) := by
    simpa only [Nat.cast_mul] using congrArg (fun x : ℕ => (x : R)) ht
  have hnil : (a : R) * (a : R) = 0 := by
    calc
      (a : R) * (a : R) = (a : R) * ((b : R) * (t : R)) := congrArg ((a : R) * ·) heq
      _ = ((a : R) * (b : R)) * (t : R) := by ring
      _ = 0 := by rw [hmul, zero_mul]
  have hann : (b : R) * (a : R) = 0 := by rw [mul_comm, hmul]
  have hfiber : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      ∃ w : R, (u x : R) - (u y : R) = (a : R) * w := by
    intro x hx y hy hxy
    obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (par y) (par x) a).mp hxy.symm
    refine ⟨(w : R), ?_⟩
    have hw' := congrArg (fun z : ℤ => (z : R)) hw
    push_cast at hw'
    rw [hline x hx, hline y hy]
    linear_combination hw'
  have hsq : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      ((u x : R) - (u y : R)) * ((u x : R) - (u y : R)) = 0 := by
    intro x hx y hy hxy
    obtain ⟨w, hw⟩ := hfiber x hx y hy hxy
    rw [hw]
    linear_combination (w ^ 2) * hnil
  have hba : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      (b : R) * ((u x : R) - (u y : R)) = 0 := by
    intro x hx y hy hxy
    obtain ⟨w, hw⟩ := hfiber x hx y hy hxy
    rw [hw]
    linear_combination w * hann
  have h := square_zero_ring_image_multiperiod_bound hv A hs hbound color Finset.univ
    (by simp) u φ shift himage hsq hba
  simpa only [Finset.card_univ, ZMod.card] using h


/-- In a single period, the zero residue cannot occur as a nonzero
    integer difference.  This sharpens the scalar-line bound by removing it. -/
theorem scalar_line_one_period_gcd_bound {R : Type*} [CommRing R] {v a b : ℕ}
    (hv : 0 < v) (ha : 0 < a) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (hbound : ∀ x ∈ A, x < v) (u : ℕ → Rˣ)
    (φ : Rˣ →* Multiplicative (ZMod v)) (shift : ZMod v)
    (himage : ∀ x ∈ A, Multiplicative.toAdd (φ (u x)) = (x : ZMod v) + shift)
    (hzero : ((a * b : ℕ) : R) = 0) (hdiv : b ∣ a)
    (θ : R) (par : ℕ → ℤ)
    (hline : ∀ x ∈ A, (u x : R) = θ + (par x : R)) :
    A.card ^ 2 ≤ a * (A.card + 2 * (Nat.gcd v b - 1)) := by
  classical
  let : NeZero a := ⟨ha.ne'⟩
  let color : ℕ → ZMod a := fun x => (par x : ZMod a)
  have hmul : (a : R) * (b : R) = 0 := by simpa only [Nat.cast_mul] using hzero
  obtain ⟨t, ht⟩ := hdiv
  have heq : (a : R) = (b : R) * (t : R) := by
    simpa only [Nat.cast_mul] using congrArg (fun x : ℕ => (x : R)) ht
  have hnil : (a : R) * (a : R) = 0 := by
    calc
      (a : R) * (a : R) = (a : R) * ((b : R) * (t : R)) := congrArg ((a : R) * ·) heq
      _ = ((a : R) * (b : R)) * (t : R) := by ring
      _ = 0 := by rw [hmul, zero_mul]
  have hann : (b : R) * (a : R) = 0 := by rw [mul_comm, hmul]
  have hfiber : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      ∃ w : R, (u x : R) - (u y : R) = (a : R) * w := by
    intro x hx y hy hxy
    obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (par y) (par x) a).mp hxy.symm
    refine ⟨(w : R), ?_⟩
    have hw' := congrArg (fun z : ℤ => (z : R)) hw
    push_cast at hw'
    rw [hline x hx, hline y hy]
    linear_combination hw'
  have hsq : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      ((u x : R) - (u y : R)) * ((u x : R) - (u y : R)) = 0 := by
    intro x hx y hy hxy
    obtain ⟨w, hw⟩ := hfiber x hx y hy hxy
    rw [hw]
    linear_combination (w ^ 2) * hnil
  have hba : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      (b : R) * ((u x : R) - (u y : R)) = 0 := by
    intro x hx y hy hxy
    obtain ⟨w, hw⟩ := hfiber x hx y hy hxy
    rw [hw]
    linear_combination w * hann
  have h := square_zero_ring_image_bound hv A hs hbound color Finset.univ
    (by simp) u φ shift himage hsq hba
  simpa only [Finset.card_univ, ZMod.card] using h


/-- A square-zero scalar yields at most `2n-1` ordinary Sidon marks in one
    cyclic period, whenever the chosen units fall in `n` scalar-congruence
    fibers.  No primality assumption is needed. -/
theorem square_zero_scalar_bound {R : Type*} [CommRing R] {v n : ℕ}
    (hv : 0 < v) (hn : 0 < n) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (hbound : ∀ x ∈ A, x < v) (color : ℕ → ZMod n) (u : ℕ → Rˣ)
    (φ : Rˣ →* Multiplicative (ZMod v)) (shift : ZMod v)
    (himage : ∀ x ∈ A, Multiplicative.toAdd (φ (u x)) = (x : ZMod v) + shift)
    (hnil : (n : R) * (n : R) = 0)
    (hfiber : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      ∃ w : R, (u x : R) - (u y : R) = (n : R) * w) :
    A.card ≤ 2 * n - 1 := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  have hsq : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      ((u x : R) - (u y : R)) * ((u x : R) - (u y : R)) = 0 := by
    intro x hx y hy hxy
    obtain ⟨w, hw⟩ := hfiber x hx y hy hxy
    rw [hw]
    linear_combination (w ^ 2) * hnil
  have hann : ∀ x ∈ A, ∀ y ∈ A, color x = color y →
      (n : R) * ((u x : R) - (u y : R)) = 0 := by
    intro x hx y hy hxy
    obtain ⟨w, hw⟩ := hfiber x hx y hy hxy
    rw [hw]
    linear_combination w * hnil
  have h := square_zero_ring_image_bound hv A hs hbound color Finset.univ
    (by simp) u φ shift himage hsq hann
  rw [Finset.card_univ, ZMod.card] at h
  have hg : Nat.gcd v n - 1 ≤ n - 1 := Nat.sub_le_sub_right (Nat.gcd_le_right v hn) 1
  have h' : A.card ^ 2 ≤ n * (A.card + 2 * (n - 1)) :=
    h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hg) _))
  have hlt : A.card < 2 * n := by
    by_contra hnot
    have hnle : 2 * n ≤ A.card := by omega
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    nlinarith
  omega

/-- The previous theorem for a literal scalar line `θ + x` in any
    commutative ring of characteristic dividing `n²`. -/
theorem scalar_line_square_bound {R : Type*} [CommRing R] {v n : ℕ}
    (hv : 0 < v) (hn : 0 < n) (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (hbound : ∀ x ∈ A, x < v) (u : ℕ → Rˣ)
    (φ : Rˣ →* Multiplicative (ZMod v)) (shift : ZMod v)
    (himage : ∀ x ∈ A, Multiplicative.toAdd (φ (u x)) = (x : ZMod v) + shift)
    (hnil : (n : R) * (n : R) = 0) (θ : R) (par : ℕ → ℤ)
    (hline : ∀ x ∈ A, (u x : R) = θ + (par x : R)) :
    A.card ≤ 2 * n - 1 := by
  apply square_zero_scalar_bound hv hn A hs hbound (fun x => (par x : ZMod n))
    u φ shift himage hnil
  intro x hx y hy hxy
  obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (par y) (par x) n).mp hxy.symm
  refine ⟨(w : R), ?_⟩
  have hw' := congrArg (fun z : ℤ => (z : R)) hw
  push_cast at hw'
  rw [hline x hx, hline y hy]
  linear_combination hw'

#print axioms zmod_torsion_card
#print axioms torsion_fiber_bound
#print axioms torsion_fiber_multiperiod_bound
#print axioms square_zero_ring_image_bound
#print axioms square_zero_ring_image_multiperiod_bound
#print axioms scalar_line_multiperiod_bound
#print axioms scalar_line_one_period_gcd_bound
#print axioms square_zero_scalar_bound
#print axioms scalar_line_square_bound

end Erdos30RingLineBound
