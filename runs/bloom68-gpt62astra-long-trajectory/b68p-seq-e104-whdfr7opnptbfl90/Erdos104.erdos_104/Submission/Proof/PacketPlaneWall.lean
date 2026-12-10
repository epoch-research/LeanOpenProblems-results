import Submission.Proof.PacketPlaneSheets

/-! # Isotropic collision on all independent pairs of sheets
On each product of conditional fibers, distance four cannot persist if
both points vary. This statement concerns the two isotropic *pairs*; one
coordinate of a plane point is allowed to be constant on the fiber. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField ChordDivisor Set Polynomial
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {P Q : IntermediateField k Ω}

/-- Relative nonconstancy above the distinguished scalar. -/
abbrev Varies {F : Type*} [Field F] [Algebra k F] (s z : F) := z ∉ curveField k s

private theorem trans_of_varies {F : Type*} [Field F] [Algebra k F] {s z : F} (h : Varies (k := k) s z) :
    Transcendental (curveField k s) z := (show Transcendental k⟮s⟯ z from fun e ↦ h (mem_algebraicClosure_iff.mpr e)).algebraicClosure

variable {s : P} {t : Q} (j : curveField k t →ₐ[k] curveField k s)
local notation "S₀" => curveField k s
local notation "T₀" => curveField k t


theorem Fiber.fixed_of_eq (S : Fiber t ((curveField k s).val.comp j)) {x : P} {y : Q} (e : (x:Ω)=S.b y) :
    x ∈ S₀ ∧ ∃ hy : y ∈ T₀, (j ⟨y,hy⟩ : P) = x := by
  by_cases hy : y ∈ T₀
  · have h : x = j ⟨y,hy⟩ := P.val.injective (e.trans (S.prescribed ⟨y,hy⟩))
    exact ⟨h ▸ (j ⟨y,hy⟩).2,hy,h.symm⟩
  · exact (S.apart y (trans_of_varies hy) (e ▸ isAlgebraic_algebraMap x)).elim

private theorem kill_four [CharZero k] (S : Fiber t ((curveField k s).val.comp j)) {x X : P} {y Y : Q}
    (hy : Varies (k := k) t y) (h : ((x:Ω)-S.b y)*((X:Ω)-S.b Y)=4)
    (d : Derivation k P P) (hd : ∀ u, d (((curveField k s).val.comp j) u)=0) : d x = 0 ∧ d X = 0 := by
  have := Algebra.charZero_of_charZero k P
  obtain ⟨D,Dp,Dq⟩ := S.horizontal d hd
  have e := congrArg D h
  simp only [Derivation.leibniz,map_sub,Dp,Dq,sub_zero,smul_eq_mul,show D 4=0 from D.map_natCast 4] at e
  let f : P[X] := C (d X) * (C x - Polynomial.X)^2 + C (4*d x)
  have zf := transcendental_iff.mp (S.apart y (trans_of_varies hy)) f (by
    simp only [f,map_add,map_mul,map_pow,map_sub,aeval_C,aeval_X,map_ofNat,IntermediateField.algebraMap_apply]
    linear_combination ((x:Ω)-S.b y)*e - (d x:Ω)*h)
  have dx := congrArg (eval x) zf
  have dx' : d x = 0 := by simpa [f] using dx
  have dX := congrArg (eval (x+1)) zf
  exact ⟨dx',by simpa [f,dx',sub_add_cancel_left] using dX⟩

theorem Fiber.not_four [CharZero k] (S : Fiber t ((curveField k s).val.comp j)) {x X : P} {y Y : Q}
    (hx : Varies (k := k) s x ∨ Varies (k := k) s X) (hy : Varies (k := k) t y ∨ Varies (k := k) t Y) :
    ((x:Ω)-S.b y)*((X:Ω)-S.b Y)≠4 := by
  have := Algebra.charZero_of_charZero k P
  intro h
  have kill (d : Derivation S₀ P P) : d x=0 ∧ d X=0 := by
    let d' := d.restrictScalars k
    have hd (u) : d' (((curveField k s).val.comp j) u) = 0 := d.map_algebraMap (r := j u)
    rcases hy with h'|h'
    · exact kill_four j S h' h d' hd
    · exact (kill_four j S h' ((mul_comm ..).trans h) d' hd).symm
  rcases hx with hx|hx
  · obtain ⟨d,hd⟩ := Nonstationary.exists_derivation_one (trans_of_varies hx)
    exact one_ne_zero (hd.symm.trans (kill d).1)
  · obtain ⟨d,hd⟩ := Nonstationary.exists_derivation_one (trans_of_varies hx)
    exact one_ne_zero (hd.symm.trans (kill d).2)

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed Q] [IsAlgClosed P]

omit [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed Q] in
theorem exists_match (hs : Transcendental k s) (ht : Transcendental k t) :
    ∃ j : T₀ →ₐ[k] S₀, j (clock k t) = clock k s := by
  have := curveField_closed (k := k) s
  exact exists_sheet (clock_parameter ht) (clock_parameter hs).trans

omit [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed Q] [IsAlgClosed P] in
theorem Fiber.match_eq (S : Fiber t ((curveField k s).val.comp j)) (hm : j (clock k t) = clock k s) : P.val s = S.b t := by
  have h := S.prescribed (clock k t)
  rw [AlgHom.comp_apply,hm] at h; exact h.symm

omit [IsAlgClosed k] [IsAlgClosed Ω] [IsAlgClosed Q] [IsAlgClosed P] in
/-- On *each* sheet at a plane end the pole is odd in the full compositum. -/
theorem pole_on_sheet (S : Fiber t ((curveField k s).val.comp j)) (hm : j (clock k t) = clock k s) {r : P} {w : Q}
    (plane : Varies (k := k) s r ∨ Varies (k := k) t w) :
    (S.chart.place (S.match_eq j hm)).ord (chord s r t w) = -1 := by
  have := Algebra.charZero_of_charZero k Ω
  apply S.chart.ord_mismatch; intro e
  obtain ⟨l,rr,_⟩ := S.fixed_of_eq j e
  exact plane.elim (· l) (· rr)

theorem plane_nonsquare (ind : PairFree P Q) (hs : Transcendental k s) (ht : Transcendental k t)
    {r : P} {w : Q} (plane : Varies (k := k) s r ∨ Varies (k := k) t w) : ¬ IsSquare (chord s r t w) := by
  obtain ⟨j,hm⟩ := exists_match hs ht
  obtain ⟨S⟩ := fiber ht ind ((curveField k s).val.comp j)
  exact MixedOdd.not_square ⟨_,S.chart.ord_left (S.match_eq j hm),S.chart.ord_right (S.match_eq j hm),
    Or.inl (pole_on_sheet j S hm plane)⟩

omit [IsAlgClosed k] [IsAlgClosed Ω] [IsAlgClosed Q] [IsAlgClosed P] in
/-- Equality of two nonzero classes and positive-dimensional conditional
images force a matching output scalar on EVERY prescribed unary sheet. -/
theorem wall_match (S : Fiber t ((curveField k s).val.comp j)) (hm : j (clock k t) = clock k s) {r x X : P} {w y Y : Q}
    (plane : Varies (k := k) s r ∨ Varies (k := k) t w)
    (hx : Varies (k := k) s x ∨ Varies (k := k) s X) (hy : Varies (k := k) t y ∨ Varies (k := k) t Y)
    (sq : IsSquare (chord s r t w / chord x X y Y)) : (x:Ω)=S.b y ∨ (X:Ω)=S.b Y := by
  by_contra! no
  obtain ⟨nz,u⟩ := S.chart.other_unit (S.match_eq j hm) x X y Y
    (mul_ne_zero (sub_ne_zero.mpr no.1) (sub_ne_zero.mpr no.2)) (S.not_four j hx hy)
  exact class_obstruction _ (Or.inl (pole_on_sheet j S hm plane)) nz u sq

end
end Audit104.PacketPlane
