import FormalConjecturesUtil

/-! # Short coherent representatives for residue maps of orders

A nonzero kernel element of height `u` in an order of rank `E` yields a full-rank
matrix in the kernel with entries of size at most `C*u`. Rounding modulo the columns
gives the covering bound `E*C*u`. Conversely this same covering bound, by counting,
excludes short nonzero kernel elements. The bounds use only integral inequalities.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.HashLattice

open Finset Matrix Module

abbrev Vec (ι : Type*) := ι → ℤ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Bounded (u : ℕ) (x : Vec ι) : Prop := ∀ i, |x i| ≤ (u : ℤ)

noncomputable def box (u : ℕ) : Finset (Vec ι) :=
  Fintype.piFinset fun _ : ι ↦ Icc (-(u : ℤ)) u

@[simp] theorem mem_box {u : ℕ} {x : Vec ι} : x ∈ box (ι := ι) u ↔ Bounded u x := by
  simp [box, Bounded, abs_le]

@[simp] theorem card_box (u : ℕ) : (box (ι := ι) u).card = (2 * u + 1) ^ Fintype.card ι := by
  simp [box, Int.card_Icc]
  congr 1
  omega

/-- A nonsingular integer matrix with small entries admits a small integral
remainder for each integer vector, using componentwise floor over `ℚ`. -/
theorem exists_small_remainder {H : ℕ} (M : Matrix ι ι ℤ)
    (hM : M.det ≠ 0) (hbound : ∀ i j, |M i j| ≤ (H : ℤ)) (x : Vec ι) :
    ∃ w : Vec ι, Bounded (Fintype.card ι * H) (x - M *ᵥ w) := by
  let f := Int.castRingHom ℚ
  let A := f.mapMatrix M
  have hA : IsUnit A.det := by
    apply isUnit_iff_ne_zero.2
    rw [← RingHom.map_det]
    change (M.det : ℚ) ≠ 0
    exact_mod_cast hM
  let y := A⁻¹ *ᵥ (f ∘ x)
  have hy : A *ᵥ y = f ∘ x := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  let w : Vec ι := fun j ↦ ⌊y j⌋
  refine ⟨w, fun i ↦ ?_⟩
  have he : f ((x - M *ᵥ w) i) = (A *ᵥ (y - f ∘ w)) i := by
    rw [Matrix.mulVec_sub]
    simp only [Pi.sub_apply, map_sub, hy, Function.comp_apply]
    congr 1
    exact f.map_mulVec M w i
  apply (Int.cast_le (R := ℚ)).mp
  rw [Int.cast_abs]
  change |f ((x - M *ᵥ w) i)| ≤ _
  rw [he]
  calc
    _ ≤ ∑ j, |A i j * (y - f ∘ w) j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, (H : ℚ) := by
      gcongr with j
      rw [abs_mul]
      have hh : |A i j| ≤ (H : ℚ) := by
        change |((M i j : ℤ) : ℚ)| ≤ _
        exact_mod_cast hbound i j
      have hf : |(y - f ∘ w) j| ≤ 1 := by
        change |y j - ↑⌊y j⌋| ≤ 1
        rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith only [Int.lt_floor_add_one (y j)]
      simpa using mul_le_mul hh hf (abs_nonneg _) (by positivity)
    _ = _ := by simp

/-- Multiplication in a domain order gives this condition: each nonzero kernel
element of height `u` supplies sufficiently many kernel directions. -/
structure HasFrames {G : Type*} [AddCommGroup G]
    (ρ : Vec ι →+ G) (C : ℕ) : Prop where
  frame : ∀ {u : ℕ} (a : Vec ι), a ≠ 0 → ρ a = 0 → Bounded u a →
    ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
      (∀ w : Vec ι, ρ (M *ᵥ w) = 0) ∧ ∀ i j, |M i j| ≤ (C * u : ℕ)

theorem small_fiber_of_kernel {C u : ℕ} {G : Type*} [AddCommGroup G]
    {ρ : Vec ι →+ G} (hf : HasFrames ρ C) (hs : Function.Surjective ρ)
    {a : Vec ι} (ha : a ≠ 0) (h0 : ρ a = 0) (hab : Bounded u a) (t : G) :
    ∃ x : Vec ι, ρ x = t ∧ Bounded (Fintype.card ι * C * u) x := by
  obtain ⟨M, hM, hMu, hMb⟩ := hf.frame a ha h0 hab
  obtain ⟨x, rfl⟩ := hs t
  obtain ⟨w, hw⟩ := exists_small_remainder M hM hMb x
  refine ⟨x - M *ᵥ w, by simp [hMu], ?_⟩
  simpa [Nat.mul_assoc] using hw

/-- A short kernel element exists as soon as the positive box has too many points. -/
theorem exists_kernel_of_card_lt {u : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (ρ : Vec ι →+ G) (hp : Fintype.card G < (u+1)^ Fintype.card ι) :
    ∃ a : Vec ι, a ≠ 0 ∧ ρ a = 0 ∧ Bounded u a := by
  let v (x : ι → Fin (u+1)) : Vec ι := fun i ↦ (x i).val
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun z ↦ ρ (v z)) (by simpa using hp)
  refine ⟨v x - v y, ?_, by simpa using sub_eq_zero.mpr he, fun i ↦ ?_⟩
  · intro h; apply hne; ext i
    have hi := congr_fun (sub_eq_zero.mp h) i
    simpa [v] using hi
  · have hx := (x i).isLt
    have hy := (y i).isLt
    simp only [v, Pi.sub_apply, abs_le]
    omega

theorem small_fiber {C u : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    {ρ : Vec ι →+ G} (hf : HasFrames ρ C) (hs : Function.Surjective ρ)
    (hp : Fintype.card G < (u+1)^ Fintype.card ι) (t : G) :
    ∃ x : Vec ι, ρ x = t ∧ Bounded (Fintype.card ι * C * u) x := by
  obtain ⟨a, ha, h0, hab⟩ := exists_kernel_of_card_lt ρ hp
  exact small_fiber_of_kernel hf hs ha h0 hab t

theorem eq_zero_of_short_kernel {C u : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    {ρ : Vec ι →+ G} (hf : HasFrames ρ C) (hs : Function.Surjective ρ)
    (hp : (2 * (Fintype.card ι * C * u) + 1)^ Fintype.card ι < Fintype.card G)
    {a : Vec ι} (hab : Bounded u a) (h0 : ρ a = 0) : a = 0 := by
  by_contra ha
  have hsur : Function.Surjective (fun x : ↥(box (ι := ι) (Fintype.card ι*C*u)) ↦ ρ x.val) := by
    intro t
    obtain ⟨x,hx,hb⟩ := small_fiber_of_kernel hf hs ha h0 hab t
    exact ⟨⟨x, mem_box.mpr hb⟩, hx⟩
  have h := Fintype.card_le_of_surjective _ hsur
  rw [Fintype.card_coe, card_box] at h
  omega

/-- The squared Euclidean length in integer coordinates. -/
def energy (x : Vec ι) : ℤ := ∑ i, x i^2

omit [DecidableEq ι] in
theorem sq_le_energy (x : Vec ι) (i : ι) : x i ^ 2 ≤ energy x :=
  Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ _)

omit [DecidableEq ι] in
theorem bounded_of_energy_le {x : Vec ι} {a : ℤ} (h : energy x ≤ a) : Bounded a.toNat x := by
  intro i
  have h1 : |x i| ≤ (x i)^2 := by simpa using Int.natAbs_le_self_sq (x i)
  exact h1.trans ((sq_le_energy x i).trans (h.trans (by omega)))

/-- Integer vector with the lexicographic order in an arbitrary fixed coordinate enumeration. -/
noncomputable def lexCoord (x : Vec ι) : Lex (Fin (Fintype.card ι) → ℤ) :=
  toLex (x ∘ (Fintype.equivFin ι).symm)

omit [DecidableEq ι] in
theorem lexCoord_injective : Function.Injective (lexCoord (ι := ι)) := by
  intro a b h
  ext i
  have he := congr_fun (congr_arg ofLex h) ((Fintype.equivFin ι) i)
  simpa [lexCoord] using he

omit [DecidableEq ι] in
@[simp] theorem lexCoord_add (x y : Vec ι) : lexCoord (x + y) = lexCoord x + lexCoord y := rfl

/-- The shortest lift in a fiber; ties are broken by `lexCoord`. -/
def Canonical {G : Type*} [AddCommGroup G] (ρ : Vec ι →+ G) (x : Vec ι) : Prop :=
  ∀ z, ρ z = ρ x → energy x ≤ energy z ∧ (energy x = energy z → lexCoord x ≤ lexCoord z)

theorem exists_canonical {G : Type*} [AddCommGroup G] {ρ : Vec ι →+ G}
    (x : Vec ι) : ∃ y, ρ y = ρ x ∧ Canonical ρ y := by
  classical
  let S := (box (ι := ι) (energy x).toNat).filter fun y ↦ ρ y = ρ x
  have hm {y : Vec ι} (hy : ρ y = ρ x) (he : energy y ≤ energy x) : y ∈ S :=
    Finset.mem_filter.mpr ⟨mem_box.mpr (bounded_of_energy_le he), hy⟩
  have hx : x ∈ S := hm rfl le_rfl
  let obj (y : Vec ι) : ℤ ×ₗ Lex (Fin (Fintype.card ι) → ℤ) := toLex (energy y, lexCoord y)
  obtain ⟨y,hy,hymin⟩ := S.exists_min_image obj ⟨x,hx⟩
  have hρy := (Finset.mem_filter.mp hy).2
  have hey : energy y ≤ energy x := (Prod.Lex.toLex_le_toLex'.mp (hymin x hx)).1
  refine ⟨y, hρy, fun z hz ↦ ?_⟩
  by_cases he : energy z ≤ energy x
  · exact Prod.Lex.toLex_le_toLex'.mp (hymin z (hm (hz.trans hρy) he))
  · constructor <;> omega

omit [DecidableEq ι] in
/-- Canonical lifts in the same fiber are literally equal in integer coordinates. -/
theorem eq_of_canonical {G : Type*} [AddCommGroup G] {ρ : Vec ι →+ G}
    {x y : Vec ι} (hx : Canonical ρ x) (hy : Canonical ρ y) (he : ρ x = ρ y) : x = y := by
  obtain ⟨h1,h2⟩ := hx y he.symm
  obtain ⟨h3,h4⟩ := hy x he
  have eqe := le_antisymm h1 h3
  exact lexCoord_injective (le_antisymm (h2 eqe) (h4 eqe.symm))

/-- A canonical representative in every fiber of a surjective reduction. -/
noncomputable def lift {G : Type*} [AddCommGroup G] {ρ : Vec ι →+ G}
    (hs : Function.Surjective ρ) (t : G) : Vec ι :=
  (exists_canonical (ρ := ρ) (hs t).choose).choose

@[simp] theorem map_lift {G : Type*} [AddCommGroup G] {ρ : Vec ι →+ G}
    (hs : Function.Surjective ρ) (t : G) : ρ (lift hs t) = t :=
  (exists_canonical (ρ := ρ) (hs t).choose).choose_spec.1.trans (hs t).choose_spec

theorem canonical_lift {G : Type*} [AddCommGroup G] {ρ : Vec ι →+ G}
    (hs : Function.Surjective ρ) (t : G) : Canonical ρ (lift hs t) :=
  (exists_canonical (ρ := ρ) (hs t).choose).choose_spec.2

omit [DecidableEq ι] in
theorem energy_shift_mid {x y z : Vec ι} (hm : x + y = z + z) (d : Vec ι) :
    2 * (energy (z+d) - energy z) =
    (energy (x+d) - energy x) + (energy (y+d) - energy y) := by
  simp only [energy, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : x i + y i = z i + z i := congr_fun hm i
  simp only [Pi.add_apply]
  linear_combination -(2 * d i) * hi

omit [DecidableEq ι] in
/-- If two canonical lifts have integral midpoint `z`, then `z` is canonical
as well. This includes the possible tie case on Voronoi boundaries. -/
theorem canonical_of_midpoint {G : Type*} [AddCommGroup G] {ρ : Vec ι →+ G}
    {x y z : Vec ι} (hx : Canonical ρ x) (hy : Canonical ρ y)
    (hm : x+y = z+z) : Canonical ρ z := by
  intro w hw
  let d := w-z
  have hzd : z + d = w := by dsimp [d]; abel
  have h0 : ρ d = 0 := by simp [d,hw]
  obtain ⟨hx1,hx2⟩ := hx (x+d) (by simp [h0])
  obtain ⟨hy1,_⟩ := hy (y+d) (by simp [h0])
  have hi := energy_shift_mid hm d
  rw [hzd] at hi
  refine ⟨by linarith, fun he ↦ ?_⟩
  have he' : energy x = energy (x+d) := by linarith
  have hn := hx2 he'
  rw [lexCoord_add] at hn
  rw [← hzd, lexCoord_add]
  simpa using (show 0 ≤ lexCoord d by simpa using hn)

/-- A midpoint equation for the chosen representative, not just its image. -/
theorem lift_of_midpoint {G : Type*} [AddCommGroup G] {ρ : Vec ι →+ G}
    (hs : Function.Surjective ρ) {s t : G} {z : Vec ι}
    (hm : lift hs s + lift hs t = z+z) : lift hs (ρ z) = z :=
  eq_of_canonical (canonical_lift _ _) (canonical_of_midpoint (canonical_lift _ _) (canonical_lift _ _) hm)
    (map_lift ..)

/-- Height bound for shortest lifts, with no square root needed in the statement. -/
theorem bounded_lift {C u : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    {ρ : Vec ι →+ G} (hf : HasFrames ρ C) (hs : Function.Surjective ρ)
    (hp : Fintype.card G < (u+1)^Fintype.card ι) (t : G) :
    Bounded (Fintype.card ι * (Fintype.card ι*C*u)) (lift hs t) := by
  obtain ⟨y, hy, hb⟩ := small_fiber hf hs hp t
  let E := Fintype.card ι
  let B := E * C * u
  have he : energy y ≤ (E : ℤ) * (B : ℤ)^2 := by
    calc energy y ≤ ∑ _i : ι, (B : ℤ)^2 := sum_le_sum fun i _ ↦ sq_le_sq.2 <| (hb i).trans (le_abs_self _)
         _ = _ := by simp [E]
  have hel := ((canonical_lift hs t) y (hy.trans (map_lift _ _).symm)).1
  intro i
  have hE : 1 ≤ E := Fintype.card_pos_iff.mpr ⟨i⟩
  have hE' : (1 : ℤ) ≤ E := by exact_mod_cast hE
  have hsq := (sq_le_energy (lift hs t) i).trans (hel.trans he)
  change |lift hs t i| ≤ ((E*B:ℕ) : ℤ)
  apply abs_le_of_sq_le_sq _ (by positivity)
  push_cast
  calc
    (lift hs t i)^2 ≤ (E:ℤ) * (B:ℤ)^2 := hsq
    _ ≤ ((E:ℤ) * B)^2 := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ hE' (by decide)

end Erdos66.HashLattice
