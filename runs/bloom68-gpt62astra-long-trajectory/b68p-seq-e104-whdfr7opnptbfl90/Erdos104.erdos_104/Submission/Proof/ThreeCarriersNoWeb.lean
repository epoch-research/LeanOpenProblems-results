import Submission.Proof.ThreeCarriersReal

/-! # The signed obstruction on the actual real corner
The real ordered pair field and the pair closure of the complexified clocks
are linked by their numerical inclusions. Translation by the real constant
midpoint preserves unary algebraicity **in both directions**. -/
namespace Audit104.ThreeCarriers
noncomputable section
open IntermediateField RectangleIncidence CarrierLift MesoPack Set
variable {k : Type} [Field k] [Algebra k ℝ] [Algebra k ℂ] [IsScalarTower k ℝ ℂ]

section Algebra
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem const_acl {s : Set E} {v : E} (h : IsAlgebraic F v) : v ∈ acl F s := mem_acl.mpr (h.tower_top _)

theorem translate_clock {x : E} {p : P2 E} (H : ClockPin F x p) (o : P2 E) (ho : ∀ q, IsAlgebraic F (o q)) :
    ClockPin F x (p-o) where
  unary q := (acl F {x}).sub_mem (H.unary q) (const_acl (ho q))
  recover := by
    apply acl_le (s := range p) _ H.recover; rintro _ ⟨q,rfl⟩
    have hm := (acl F (range (p-o))).add_mem (subset_acl _ (mem_range_self q)) (const_acl (ho q))
    change (p q-o q)+o q ∈ _ at hm; rwa [sub_add_cancel] at hm
end Algebra

private theorem signed_excludes {u : Fin 3 → ℝ} {p : Fin 3 → P2 ℝ} {h : P2 ℝ} (hi : AlgebraicIndependent k ![u 0,u 1])
    (c : Corner k (u 0) (u 1) (u 2)) (hp : ∀ i, ClockPin k (u i) (p i)) (hh : ∀ q, h q ∈ RealPair k u)
    (un : ∀ i, Q (p i-h)=1) (last : Q (p 0+p 1+p 2-h)=1) : ¬ LocalSeparated (Const k) (u 0:ℂ) (u 1:ℂ) (u 2:ℂ) := by
  rintro ⟨_,sep⟩
  let R := RealPair k u; let K := Const k; let Ω := PairC k u
  let U (i) : R := ⟨u i,clock_mem c i⟩
  let H (q) : R := ⟨h q,hh q⟩
  let P (i q) : R := ⟨p i q,(acl_le (singleton_subset_iff.mpr (U i).2)) ((hp i).unary q)⟩
  let j := pairIncl (k := k) u
  have : IsAlgClosed K := (algebraicClosure.isAlgClosure k ℂ).isAlgClosed
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure (adjoin K {(u 0:ℂ),(u 1:ℂ)}) ℂ).isAlgClosed
  have : Algebra.IsAlgebraic (adjoin k {U 0,U 1}) R := pair_span (U 0) (U 1) rfl rfl
  have hiR : AlgebraicIndependent k ![U 0,U 1] := down_independent R hi
  have cR : Corner k (U 0) (U 1) (U 2) := down_corner R c (fun _ ↦ rfl)
  have T : Trio K (j ∘ U) := pair_trio hi c (fun _ ↦ rfl)
  have pins (i) : ClockPin k (U i) (P i) := by
    refine ⟨fun q ↦ reflect_one R (v := P i q) (a := U i) ((hp i).unary q),?_⟩
    apply (map_mem_acl_iff R.val (range (P i)) (U i)).mp; rw [← range_comp]; exact (hp i).recover
  exact signed_no_web (k := K) j U P H hiR cR T pins (fun i ↦ Subtype.ext (un i)) (Subtype.ext last) sep

theorem coord_add (a b : ℂ) : MesoPack.coord (a+b)=MesoPack.coord a+MesoPack.coord b := by funext q; fin_cases q <;> rfl
theorem coord_sub (a b : ℂ) : MesoPack.coord (a-b)=MesoPack.coord a-MesoPack.coord b := by funext q; fin_cases q <;> rfl

theorem Q_unit {a b : ℂ} (h : dist a b=1) : Q (MesoPack.coord a-MesoPack.coord b)=1 := by
  change (a.re-b.re)*(a.re-b.re)+(a.im-b.im)*(a.im-b.im)=1
  simpa only [sq] using (dist_one_iff ..).mp h

/-- No separated local differential at any independent, genuine success. -/
theorem Readings.no_form {u : Fin 3 → ℝ} {p : Fin 3 → ℂ} {h : ℂ} (R : Readings k u p h)
    (hi : AlgebraicIndependent k ![u 0,u 1]) (inj : Function.Injective p) (un : ∀ i, dist (p i) h=1) :
    ¬ LocalSeparated (Const k) (u 0:ℂ) (u 1:ℂ) (u 2:ℂ) := by
  intro sep
  obtain ⟨M,hm,last⟩ := R.fourth_real hi inj un sep
  let O := M/2
  have om : O ∈ Const k := (Const k).div_mem hm ((Const k).natCast_mem 2)
  have ca (q : Fin 2) : IsAlgebraic k (MesoPack.coord O q) := by
    fin_cases q; exact (const_cart om).1; exact (const_cart om).2
  let P i := MesoPack.coord (p i)-MesoPack.coord O; let H := MesoPack.coord h-MesoPack.coord O
  apply signed_excludes (p := P) (h := H) hi R.corner (fun i ↦ translate_clock (R.pins i) _ ca)
    (fun q ↦ (RealPair k u).sub_mem (R.center q) (const_acl (ca q))) _ _ sep
  · intro i; change Q (_-MesoPack.coord O-(_-MesoPack.coord O))=1
    rw [sub_sub_sub_cancel_right]; exact Q_unit (un i)
  · have em : M=O+O := by dsimp [O]; ring
    have eq : P 0+P 1+P 2-H = MesoPack.coord (p 0+p 1+p 2-h)-MesoPack.coord M := by
      rw [em,coord_sub,coord_add,coord_add,coord_add]; dsimp only [P,H]; abel
    rw [eq]; exact Q_unit last

theorem physical_rank (W : Walls) (m : Fin 3 → ℝ) (hm : ∀ i, (CarrierLift.directionPoly (W i) (W i).totalDegree).eval (m i) ≠ 0)
    (P : Presentation k Slot (Success W m)) (lift_eq : P.Lift=Physical W m) : RankFour k (Success W m) := by
  apply P.rank_of_no_form (finitePairs W m hm) (Const k)
  rintro x y z hi ⟨p,h,g,sc⟩
  let u := ![x,y,z]; have R : Readings k u p h := readings W m hm P lift_eq g sc
  exact R.no_form hi g.distinct g.unit

end
end Audit104.ThreeCarriers
