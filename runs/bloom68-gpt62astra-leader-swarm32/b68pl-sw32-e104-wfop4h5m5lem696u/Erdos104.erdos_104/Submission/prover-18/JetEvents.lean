import Submission.JetSmallBudget

/-! # Genuine valuation-order inputs for low and high jet contacts

All depths in `Events.level` are stored as `h-1`, so that the integer tests in
the finite slot counts are strict upper bounds starting at zero. `ram v` records
ramification *excess*, so the local differentiation loss is `ram v+1`.
-/

open Finset Polynomial
open scoped WithZero Polynomial.Bivariate

namespace Erdos104.JetInterpolation

noncomputable section
variable {F k V I J : Type*} [Field F] [Field k] [Algebra k F]
variable {S : PoleResidues k F V}

/-- Identifying the chosen local integral rings and residue kernels with the
valuation inequalities, as required for the unramified low-depth test. -/
structure Compatible (A : PlaceSystem S) (O : ResidueRings S) where
  integral : ∀ v z, z ∈ O.ring v ↔ A.val v z ≤ 1
  zero : ∀ v (z : O.ring v), O.reduce v z = 0 ↔ A.val v (z:F) < 1

open scoped Classical in
structure Events (A : PlaceSystem S) (x y : I → F) (K P : ℕ) where
  marks : Finset J
  l : J → I
  r : J → I
  place : J → V
  level : J → ℕ
  multiplicity : J → ℕ
  ram : V →₀ ℕ
  lam : V → F
  depth : ∀ j ∈ marks, 2*(level j + 1) ≤ multiplicity j
  reg_x : ∀ j ∈ marks, ∀ i ∈ ({l j,r j} : Finset I), A.val (place j) (x i) ≤ 1
  reg_y : ∀ j ∈ marks, ∀ i ∈ ({l j,r j} : Finset I), A.val (place j) (y i) ≤ WithZero.exp (ram (place j) : ℤ)
  diff_x : ∀ j ∈ marks, A.val (place j) (x (r j)-x (l j)) = WithZero.exp (-(multiplicity j : ℤ))
  diff_y : ∀ j ∈ marks, A.val (place j) (y (r j)-y (l j)) = WithZero.exp ((ram (place j):ℤ)+1-multiplicity j)
  lam_val : ∀ j ∈ marks, A.val (place j) (lam (place j)) = WithZero.exp (-((ram (place j):ℤ)+1))
  cap : ∀ i v h, (marks.filter fun j => (l j=i ∨ r j=i) ∧ (place j,level j)=(v,h)).card ≤ K
  pair : ∀ i t, (marks.filter fun j => l j=i ∧ r j=t).card ≤ P

namespace Events
variable {A : PlaceSystem S} {x y : I → F} {K P : ℕ} (C : Events (J := J) A x y K P)

private theorem zne {v : Valuation F ℤᵐ⁰} {x : F} {m : ℤ} (h : v x = WithZero.exp m) : x ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact WithZero.exp_ne_zero h.symm

private theorem raw_eq (j) (hj:j∈C.marks) : A.val (C.place j) (rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) = WithZero.exp ((C.ram (C.place j):ℤ)+1) := by
  rw [rawSec,map_div₀,C.diff_y j hj,C.diff_x j hj,← WithZero.exp_sub]; congr 1; ring

/-- Low records at an unramified test produce actual contact elements in the
chosen integral ring, with zero residues (not merely a valuation inequality). -/
theorem unramified {O : ResidueRings S} (Oa : Compatible A O) (j) (hj : j ∈ C.marks) (h0 : C.ram (C.place j)=0) :
    Contact O (C.place j) (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j)) := by
  classical
  let v := C.place j
  let d := y (C.r j)-y (C.l j)
  let w := (x (C.r j)-x (C.l j))/d
  have hn := C.depth j hj
  have hdx : d ≠ 0 := zne (C.diff_y _ hj)
  have hw : A.val v w < 1 := by
    dsimp [w,v,d]; rw [map_div₀,C.diff_x _ hj,C.diff_y _ hj, h0,← WithZero.exp_sub,← WithZero.exp_zero,WithZero.exp_lt_exp]; omega
  have hd : A.val v d < 1 := by dsimp [v,d]; rw [C.diff_y _ hj,h0,← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  let x₀ : O.ring v := ⟨x (C.l j),(Oa.integral ..).2 (C.reg_x _ hj _ (mem_insert_self ..))⟩
  let y₀ : O.ring v := ⟨y (C.l j),(Oa.integral ..).2 (by simpa only [v,h0,Nat.cast_zero,WithZero.exp_zero] using C.reg_y _ hj _ (mem_insert_self ..))⟩
  let w₀ : O.ring v := ⟨w,(Oa.integral ..).2 hw.le⟩
  let d₀ : O.ring v := ⟨d,(Oa.integral ..).2 hd.le⟩
  refine ⟨x₀,y₀,w₀,d₀,rfl,rfl,?_,by dsimp [y₀,d₀,d]; ring,(Oa.zero ..).2 hw,(Oa.zero ..).2 hd,fun h => hdx <| congrArg Subtype.val h⟩
  change x (C.r j)=x (C.l j)+d*((x (C.r j)-x (C.l j))/d); field_simp; ring

/-- Individual depths available after paying the pole cost at this place. -/
def isHigh (b : ℕ) (j : J) : Prop := b*(C.ram (C.place j)+1) ≤ C.level j+1

open scoped Classical in
def high (b : ℕ) : HighContacts (J := J) A x y b K P where
  marks := C.marks.filter (C.isHigh b)
  l := C.l
  r := C.r
  place := C.place
  level := C.level
  ramp := fun j => C.ram (C.place j)+1
  nearx := by
    intro j hj; obtain ⟨hj,h⟩ := mem_filter.mp hj
    have hh := C.depth j hj
    refine ⟨by simpa using C.reg_x _ hj _ (mem_insert_self ..),by simpa using C.reg_x _ hj _ (mem_insert_of_mem (mem_singleton_self _)),?_⟩
    rw [← neg_sub (x (C.r j)) (x (C.l j)),(A.val _).map_neg,C.diff_x _ hj,WithZero.exp_le_exp]
    have he : (C.level j+1:ℤ)+b*(C.ram (C.place j)+1) ≤ C.multiplicity j := by
      exact_mod_cast (show C.level j+1 + b*(C.ram (C.place j)+1) ≤ C.multiplicity j by dsimp [isHigh] at h; omega)
    push_cast; omega
  neary := by
    intro j hj; obtain ⟨hj,h⟩ := mem_filter.mp hj
    have hr (i) (hi : i∈({C.l j,C.r j}:Finset I)) : A.val (C.place j) (y i) ≤ WithZero.exp ((C.ram (C.place j)+1:ℕ):ℤ) := (C.reg_y j hj i hi).trans (WithZero.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ _))
    refine ⟨hr _ (mem_insert_self ..),hr _ (mem_insert_of_mem (mem_singleton_self _)),?_⟩
    rw [← neg_sub (y (C.r j)) (y (C.l j)),(A.val _).map_neg,C.diff_y _ hj,WithZero.exp_le_exp]
    have hh := C.depth j hj
    have he : (C.level j+1:ℤ)+b*(C.ram (C.place j)+1) ≤ C.multiplicity j := by
      exact_mod_cast (show C.level j+1 + b*(C.ram (C.place j)+1) ≤ C.multiplicity j by dsimp [isHigh] at h; omega)
    push_cast; omega
  cap := by
    intro i v h; refine (card_le_card ?_).trans (C.cap i v h); intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩
  pair := by
    intro i t; refine (card_le_card ?_).trans (C.pair i t); intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩

open scoped Classical in
/-- The genuine secant and local Euler gauge satisfy the nonvanishing and
valuation hypotheses needed by the global high-order extraction. -/
def euler (b : ℕ) : (C.high b).EulerData where
  lam := C.lam
  regular := by intro j hj; change A.val (C.place j) (C.lam (C.place j)) ≤ _; rw [C.lam_val j (mem_filter.mp hj).1, ← WithZero.exp_zero,WithZero.exp_le_exp]; omega
  distinct := fun j hj => zne (C.diff_x j (mem_filter.mp hj).1)
  raw_bound := by intro j hj; exact le_of_eq <| (C.raw_eq j (mem_filter.mp hj).1).trans (by simp [high])
  unit_sec := by intro j hj; change A.val (C.place j) (C.lam (C.place j)*rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) = 1; rw [map_mul,C.raw_eq j (mem_filter.mp hj).1,C.lam_val j (mem_filter.mp hj).1,← WithZero.exp_add,neg_add_cancel,WithZero.exp_zero]

open scoped Classical in
/-- Low-order records at a ramified place have only `2*b*(e−1)` possible levels.
Thus ramification costs a global sum, not one per tested place. -/
theorem ramified_low [Fintype I] (b : ℕ) :
    (C.marks.filter fun j => ¬ C.isHigh b j ∧ C.ram (C.place j) ≠ 0).card ≤ K*((2*b)*mass V C.ram)*Fintype.card I := by
  classical
  let T := C.marks.filter fun j => ¬ C.isHigh b j ∧ C.ram (C.place j) ≠ 0
  refine card_le_mul_card_image_of_maps_to (s := T) (t := univ) (f := C.l) (fun _ _ => mem_univ _) _ ?_
  intro i _
  have hcard : (T.filter fun j => C.l j=i).card ≤ K*mass V ((2*b)•C.ram) := by
    apply slot_card C.place C.level (K := K)
    · intro j hj
      obtain ⟨_,hs,hn⟩ := mem_filter.mp (mem_filter.mp hj).1
      have hh := Nat.mul_le_mul_left b (show C.ram (C.place j)+1 ≤ 2*C.ram (C.place j) by omega)
      change ¬ b*(C.ram (C.place j)+1) ≤ C.level j+1 at hs
      rw [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,show 2*b*C.ram (C.place j) = b*(2*C.ram (C.place j)) by ring]; omega
    · intro v l; refine (card_le_card ?_).trans (C.cap i v l)
      intro j hj; obtain ⟨hj,hl⟩ := mem_filter.mp hj; obtain ⟨hj,hi⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1,Or.inl hi,hl⟩
  simpa only [map_nsmul,nsmul_eq_mul,Nat.cast_id] using hcard

open scoped Classical in
/-- Each endpoint and unramified place have at most `b*K` low records. -/
theorem low_cap (b : ℕ) (i : I) (v : V) :
    ((C.marks.filter fun j => ¬ C.isHigh b j ∧ C.ram (C.place j)=0).filter
      fun j => (C.l j=i ∨ C.r j=i) ∧ C.place j=v).card ≤ K*b := by
  classical
  let Z := ((C.marks.filter fun j => ¬ C.isHigh b j ∧ C.ram (C.place j)=0).filter fun j => (C.l j=i ∨ C.r j=i) ∧ C.place j=v)
  change Z.card ≤ K*b
  conv_rhs => rw [← card_range b]
  refine card_le_mul_card_image_of_maps_to (s := Z) (f := C.level) ?_ _ ?_
  · intro j hj; obtain ⟨_,hh,h₀⟩ := mem_filter.mp (mem_filter.mp hj).1
    apply mem_range.mpr; change ¬b*(C.ram (C.place j)+1) ≤ C.level j+1 at hh; simp only [h₀,zero_add,mul_one] at hh; omega
  · intro h _; refine (card_le_card ?_).trans (C.cap i v h)
    intro j hj; obtain ⟨hj,hh⟩ := mem_filter.mp hj; obtain ⟨hj,hi,hv⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,hi,Prod.ext hv hh⟩

end Events
end
end Erdos104.JetInterpolation
