import Submission.NativePlane13
import Submission.SieveRole28


namespace Erdos101.LiftData12.Stages
open FourLift CurveChange13 Filter Finset SieveRole28 Matrix
open scoped Classical
universe u v
variable {E L:Type*} [Field E] [CharZero E] {p:L→Fin 3→E} {κ:ℕ→Type u} {ρ:ℕ→Type v}
  [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)] [∀n,DecidableEq (κ n)] [∀n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {e:E→+*ℝ} {T:Test e} (R:Stages D T)

noncomputable abbrev coord (j:ℕ) (i:Fin 3) (x:(R.core j).V) : T.F := T.φ (p (D.name (R.t j) x) i)

theorem physical_counts (j:ℕ) : let C:=R.core j
    (∀ a,Function.Injective (C.point a)) ∧
    (∀ i b:Fin 4,i≠b→Function.Injective (fun a:C.E=>(C.point a i,C.point a b))) ∧
    ∀ x:C.V, Fintype.card C.V ≤ max 1 D.M * ∑ i,(hits C.point i x).card := by
  let n:=R.t j
  let W:=D.testedWeb T n
  let C:=R.core j
  exact core_counts C.V C.E (D.level n) (max 1 D.M) ((D.order n).trans <| Nat.mul_le_mul_right _ (le_max_right ..))
    W.x C.point (fun _ _=>rfl) W.distinct W.linear C.degree


theorem curve_test (s t N j:ℕ) (hU:Uniform.{u,v} s (max 1 D.M) t N) (hn:N≤(R.core j).V.card) :
    ∀ f:MvPolynomial (Fin 2) T.F, f≠0 → f.totalDegree≤t →
      s*(univ.filter (fun i=>MvPolynomial.eval ![R.coord j 0 i,R.coord j 1 i] f=0)).card < Fintype.card (R.core j).V := by
  let n:=R.t j
  let C:=R.core j
  let P:=D.testedRays T n
  let q:=fun x:C.V=> P x
  have geom := D.tested_actual T n
  obtain ⟨distinct,unique,hdeg⟩ := R.physical_counts j
  have law := hU (A:=C.V) (W:=C.E) C.point (by simpa only [Fintype.card_coe] using hn) distinct unique hdeg
  have pair (a b:κ n) (ne:a≠b) : LinearIndependent T.F ![P a,P b] :=
    (LinearIndependent.pair_iff' (geom.nonzero a)).mpr fun c he=>geom.apart b a ne.symm c he.symm
  have cap := SieveRole28.cap_lift C.V P q (LinearMap.id) (fun _=>rfl) pair (D.tested_cap T n)
  obtain ⟨π,hπ⟩ := C.admits_projection P geom.models
  have line := notLI_of_onrows (F:=T.F) q C.point (by
    intro a i i' ne b
    obtain ⟨g,h,hh⟩ := Submodule.mem_span_pair.mp (C.on_secant a b i i' ne)
    exact Submodule.mem_span_pair.mpr ⟨g,h,by simpa only [map_add,map_smul,hπ] using congrArg π hh⟩)
  have eq (x:C.V) : SieveRole28.hom (R.coord j 0 x) (R.coord j 1 x) = q x := by
    ext i
    fin_cases i <;> simp [SieveRole28.hom,q,P,LiftData12.testedRays,CurveChange13.push,coord,D.affine,n]
  have inj : Function.Injective (fun x:C.V=>(R.coord j 0 x,R.coord j 1 x)) := by
    intro x y hh
    by_contra hn
    apply geom.apart x.val y.val (fun he=>hn (Subtype.ext he)) 1
    rw [one_smul]
    change q x=q y
    rw [←eq x,←eq y,show R.coord j 0 x=R.coord j 0 y from congrArg Prod.fst hh,
      show R.coord j 1 x=R.coord j 1 y from congrArg Prod.snd hh]
  intro f hf hd
  have H := rank_test T.F.val.toRingHom s t C.point q law line cap _ _ inj (fun v=>by simp only [eq,Function.comp_def]) f hf hd
  let Pr : C.V→Prop := fun i=> MvPolynomial.eval ![R.coord j 0 i,R.coord j 1 i] f=0
  let d₁ : DecidablePred Pr := fun a=>Classical.propDecidable _
  change s*(@filter C.V Pr d₁ univ).card < _ at H
  have allFilter (d₂ : DecidablePred Pr) : s*(@filter C.V Pr d₂ univ).card < Fintype.card C.V := by
    rw [Subsingleton.elim d₂ d₁]; exact H
  exact allFilter _

theorem curve_eventually [Nonempty L] (s t:ℕ) (supply : ∃ N,Uniform.{u,v} s (max 1 D.M) t N) :
    ∀ᶠ j in atTop, ∀ f:MvPolynomial (Fin 2) T.F, f≠0 → f.totalDegree≤t →
      s*(univ.filter (fun i=>MvPolynomial.eval ![R.coord j 0 i,R.coord j 1 i] f=0)).card ≤ Fintype.card (R.core j).V := by
  obtain ⟨N,hN⟩ := supply
  filter_upwards [R.size_tends.eventually_ge_atTop N] with j hj f hf hd using (R.curve_test s t N j hN hj f hf hd).le


theorem physical_projection {J:Type*} [Fintype J] [DecidableEq J] (j:ℕ)
    (A:(R.core j).H.Space ≃ₗ[T.F] (J→T.F)) (σ:(R.core j).V→T.Fˣ) :
    ∃ M:Matrix (Fin 3) J T.F,∀ x:(R.core j).V,∀ i,
      (M *ᵥ ((σ x:T.F) • A ((R.core j).H.site x))) i=(σ x:T.F)*(![R.coord j 0 x,R.coord j 1 x,1]:Fin 3→T.F) i := by
  obtain ⟨M,h⟩ := R.chart_matrix j A σ
  exact ⟨M,fun x i=>congrFun (h x) i⟩

end Erdos101.LiftData12.Stages



