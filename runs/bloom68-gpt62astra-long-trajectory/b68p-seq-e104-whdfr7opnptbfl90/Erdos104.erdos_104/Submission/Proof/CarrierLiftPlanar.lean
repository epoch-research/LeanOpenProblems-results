import Submission.Proof.CarrierLiftAxes

/-! # Re-reading the original clocks in the plane chart -/
namespace Audit104.CarrierLift
noncomputable section
open Matrix IntermediateField RectangleIncidence Polynomial
universe ul
variable {k : Type*} {L : Type ul} [Field k] [Field L] [Algebra k L]

private theorem incl_pair {x y : Fin 3 → L} (h : ∀ i, x i ∈ Pure k (y i)) (i j : Fin 3) :
    acl k {x i,x j} ≤ acl k {y i,y j} := by
  have a : Pure k (y i) ≤ acl k {y i,y j} := acl_le (Set.singleton_subset_iff.mpr (subset_acl _ (by simp)))
  have b : Pure k (y j) ≤ acl k {y i,y j} := acl_le (Set.singleton_subset_iff.mpr (subset_acl _ (by simp)))
  exact acl_le (Set.insert_subset (a (h i)) (Set.singleton_subset_iff.mpr (b (h j))))

/-- The field hypotheses do not change when one replaces each unary clock by
another generator up to relative algebraic closure. -/
theorem Trio.change {x y : Fin 3 → L} (T : Trio k x) (eq : ∀ i, Pure k (x i) = Pure k (y i)) : Trio k y where
  independent i j ne := by
    intro h; apply T.independent i j ne; apply mem_acl.mp
    change x j ∈ Pure k (x i); rw [eq i]; exact (acl_le (s := {y j}) (Set.singleton_subset_iff.mpr (mem_acl.mpr h)))
      (show x j ∈ Pure k (y j) from eq j ▸ (pureClock k (x j)).2)
  pair i j ne := ⟨fun a ↦ mem_acl.mp ((incl_pair (fun i ↦ eq i ▸ (pureClock k (x i)).2) i j)
    (mem_acl.mpr ((T.pair i j ne).isAlgebraic a)))⟩

theorem AllStable.change {x y : Fin 3 → L} (h : AllStable k x) (eq : ∀ i, Pure k (x i) = Pure k (y i)) : AllStable k y := by
  let pred (A B C : IntermediateField k L) := ∀ e : L ≃ₐ[↥(A ⊔ B)] L, C.map (e.restrictScalars k).toAlgHom = C
  intro i j t d; change pred (Pure k (y i)) (Pure k (y j)) (Pure k (y t))
  rw [← eq i,← eq j,← eq t]; exact h i j t d

/-- Any vertical fiber of the chart is finite. Thus the chosen abscissa,
not just the pair of chart coordinates, recovers the original unary field. -/
theorem Axes.read {n : P3 k} {t : k} (A : Axes.{_,ul} n t) (p : P3 L) (plane : p ⬝ᵥ (algebraMap k L ∘ n) = algebraMap k L t)
    (surf : surface (p 0) (p 1) (p 2) = 0) : val₂ A.poly (p A.i) (p A.j) = 0 ∧ ∀ q, p q ∈ Pure k (p A.i) := by
  have form := A.coord p plane
  have co (q) : val₂ (CarrierLift.coord A.o A.u A.v q) (p A.i) (p A.j) = p q := by
    simpa only [CarrierLift.coord,val₂,map_add,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,cons_val_zero,
      cons_val_one,cons_val_fin_one,mul_comm (algebraMap k L _) _] using (form q).symm
  have vp : val₂ A.poly (p A.i) (p A.j) = 0 := by
    change val₂ (surface _ _ _) _ _ = 0
    simpa only [surface,val₂,map_sub,map_pow,map_add,map_mul,map_ofNat,show ∀ q, MvPolynomial.aeval ![p A.i,p A.j] (CarrierLift.coord A.o A.u A.v q) = p q from co] using surf
  refine ⟨vp,?_⟩
  let x := p A.i; let H := k⟮x⟯; let X₀ := AdjoinSimple.gen k x
  have y : p A.j ∈ Pure k x := mem_acl.mpr ⟨vertical A.poly X₀,A.vertical_nonzero X₀,by
    rw [← eval_map_algebraMap]; change ((vertical A.poly X₀).map H.val.toRingHom).eval _ = _
    rw [vertical_map,vertical_eval]; exact vp⟩
  let Z := Pure k x
  intro q; rw [form q]; exact Z.add_mem (Z.add_mem (Z.algebraMap_mem _) (Z.mul_mem (pureClock k x).2 (Z.algebraMap_mem _))) (Z.mul_mem y (Z.algebraMap_mem _))

/-- End of the field argument for the three actual space points. There is no
component choice, affine-axis genericity, secant rank, or nonsquare premise. -/
theorem planar_unstable [IsAlgClosed k] [CharZero k] [IsAlgClosed L] {u : Fin 3 → L} (T : Trio k u)
    {P : Fin 3 → P3 L} (pure : ∀ i j, P i j ∈ Pure k (u i)) (recover : ∀ i, u i ∈ acl k (Set.range (P i)))
    {n : P3 k} {t : k} (nz : n ≠ 0) (guard : PlaneGuard n t)
    (plane : ∀ i, P i ⬝ᵥ (algebraMap k L ∘ n) = algebraMap k L t) (surf : ∀ i, surface (P i 0) (P i 1) (P i 2) = 0)
    {l : L} (line : P 2 = P 0 + l • (P 1-P 0)) : ¬ AllStable k u := by
  obtain ⟨A⟩ := exists_axes.{_,ul} n t nz guard
  let x i := P i A.i; let y i := P i A.j
  have rd (i) := A.read (P i) (plane i) (surf i)
  have eq (i) : Pure k (u i) = Pure k (x i) := le_antisymm
    (acl_le (Set.singleton_subset_iff.mpr ((acl_le (s := Set.range (P i)) (fun _ ⟨q,e⟩ ↦ e ▸ (rd i).2 q)) (recover i))))
    (acl_le (Set.singleton_subset_iff.mpr (pure i _)))
  have T' := T.change eq
  let m := (y 1-y 0)/(x 1-x 0); let b := y 0-m*x 0
  have dif : m*(x 1-x 0) = y 1-y 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr (T'.injective.ne (by decide : (1:Fin 3) ≠ 0)))
  have onL (i : Fin 3) : y i = m*x i+b := by
    fin_cases i
    · change y 0 = m*x 0+(y 0-m*x 0); ring
    · change y 1 = m*x 1+(y 0-m*x 0); linear_combination -dif
    · have e (q) : P 2 q = P 0 q + l*(P 1 q-P 0 q) := congrFun line q
      change P 2 A.j = m * P 2 A.i + b
      rw [e A.j,e A.i]; dsimp only [b,x,y] at *; linear_combination -l*dif
  intro h; exact section_unstable A.full.1 A.full.2 (A.no_line guard) T'
    (fun i ↦ by rw [← onL i]; exact (rd i).1) (h.change eq)
end
end Audit104.CarrierLift
