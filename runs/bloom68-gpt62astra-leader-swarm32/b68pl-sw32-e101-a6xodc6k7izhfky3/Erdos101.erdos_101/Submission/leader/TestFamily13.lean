import Submission.GaugeField13
import Submission.TrueFourLift12
import Submission.GlueLift12


set_option linter.unusedSectionVars false
namespace Erdos101.LiftData12
open FourLift CurveChange13 Filter Finset
open scoped Classical
variable {E L:Type*} [Field E] [CharZero E] {ι:E→+*ℝ} {p:L→Fin 3→E}
  {κ ρ:ℕ→Type*} [∀ n,Fintype (κ n)] [∀ n,Fintype (ρ n)] [∀ n,DecidableEq (κ n)] [∀ n,DecidableEq (ρ n)]
  (D:LiftData12 p κ ρ) (T:Test ι)

noncomputable abbrev testedWeb (n:ℕ) := mapWeb T.φ (D.original n)
noncomputable abbrev testedRays (n:ℕ) (x:κ n) := push T.φ (p (D.name n x))

theorem tested_actual (n:ℕ) : Web.Actual (W:=D.testedWeb T n) (D.testedRays T n) :=
  map_actual T.φ (D.actual n)

theorem tested_cap (n:ℕ) (x y:κ n) (hne:x≠y) : (univ.filter (fun z => D.testedRays T n z ∈
    Submodule.span T.F {D.testedRays T n x,D.testedRays T n y})).card ≤ 4 :=
  (map_cap T.φ (fun a=>p (D.name n a)) x y).le.trans (D.cap n x y hne)

structure Stages where
  d : ℕ
  t : ℕ→ℕ
  core : ∀ j,(D.testedWeb T (t j)).Core (D.level (t j))
  δ : ℝ
  grows : StrictMono t
  positive : 0<δ
  loss : ∀ j,(core j).loss ≤ RobustCatalog.tol j
  dim : ∀ j,(core j).dim=d
  stable : ∀ j (P:Finset (ρ (t j))), RobustCatalog.tol j ≤ δ → (P.card:ℝ)≤ δ*(D.level (t j):ℝ)^2 →
    ∃ B:(core j).Cut D.M P, B.Rigid

theorem stages : Nonempty (Stages D T) := by
  have hk (n:ℕ) : 0<D.level n := lt_of_lt_of_le (by omega : 0<n+2) (D.growth n)
  obtain ⟨d,t,C,δ,ht,hδ,h,hst⟩ := FourLift.stable_lifts (D.testedWeb T) D.level D.M hk D.order D.degree_all
  exact ⟨⟨d,t,C,δ,ht,hδ,fun j=>(h j).1,fun j=>(h j).2,hst⟩⟩

theorem models_exist [Algebra.EssFiniteType ℚ E] (e:E→+*ℝ) : ∃ T:Test e, Nonempty (Stages D T) := by
  obtain ⟨T⟩ := test_exists e
  exact ⟨T,D.stages T⟩

namespace Stages
variable {D T} (R:Stages D T)


theorem card_lower (j:ℕ) [Nonempty (κ (R.t j))] : D.level (R.t j)≤(R.core j).V.card := by
  let n := R.t j
  let k := D.level n
  let W := D.testedWeb T n
  let C := R.core j
  have hk:0<k := lt_of_lt_of_le (by omega : 0<n+2) (D.growth n)
  let V := univ\C.V
  let P := univ\C.E
  have rich (x:κ n) : 3*k≤(W.star univ x).card := D.degree_all n x
  have miss (x:κ n) (hx:x∈V) : (W.star univ x) ⊆ (W.star P x) := by
    intro e he
    obtain ⟨_,hi⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hh=>(mem_sdiff.mp hx).2 (C.endpoints _ hh hi)⟩,hi⟩
  have bound : V.card*(3*k) ≤ P.card*4 := by
    apply card_mul_le_card_mul (r:=fun x e=>x∈W.ends e)
    · exact fun x hx=>(rich x).trans (card_le_card (miss x hx))
    · intro e _
      apply le_trans _ (W.width e)
      exact card_le_card (fun _ hx=>(mem_filter.mp hx).2)
  have hp : (P.card:ℝ) ≤ (k:ℝ)^2 := by
    have hh := R.loss j
    have h1 : RobustCatalog.tol j≤1 := by
      simpa [RobustCatalog.tol] using RobustCatalog.tol_antitone (Nat.zero_le j)
    have hs : (P.card:ℝ)/(k:ℝ)^2≤1 := hh.trans h1
    simpa using (div_le_iff₀ (show (0:ℝ)<(k:ℝ)^2 by positivity)).mp hs
  have small:P.card≤k^2 := by exact_mod_cast hp
  have h : V.card ≤ 2*k := by
    apply Nat.le_of_mul_le_mul_right (c:=3*k) _ (by omega)
    calc V.card*(3*k) ≤ P.card*4 := bound
      _ ≤ k^2*4 := Nat.mul_le_mul_right _ small
      _ ≤ (2*k)*(3*k) := by nlinarith
  have big := (rich (Classical.arbitrary (κ n))).trans (W.maxdegree univ _)
  have hs := card_sdiff_add_card_eq_card (subset_univ C.V)
  rw [card_univ] at hs
  change 3*k≤Fintype.card (κ (R.t j)) at big
  change k≤C.V.card
  change (univ\C.V).card≤2*k at h
  omega

theorem size_tends [Nonempty L] : Tendsto (fun j=>(R.core j).V.card) atTop atTop := by
  have h := R.grows.tendsto_atTop.eventually (D.occurs (Classical.arbitrary L))
  apply tendsto_atTop_mono' _ (f₁:=id) ?_ tendsto_id
  filter_upwards [h] with j hj
  obtain ⟨z,_⟩ := hj
  let : Nonempty (κ (R.t j)) := ⟨z⟩
  exact (R.grows.id_le j).trans <| (Nat.le_add_right ..).trans <| (D.growth _).trans (R.card_lower j)

theorem rank_pos [Nonempty L] : 0<R.d := by
  obtain ⟨j,hj⟩ := (R.size_tends.eventually_ge_atTop 1).exists
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hj
  let a:(R.core j).V := ⟨x,hx⟩
  obtain ⟨A,hA⟩ := (R.core j).admits_projection (D.testedRays T _) (D.tested_actual T _).models
  rw [←R.dim j]
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨(R.core j).H.site a, fun h=>(D.tested_actual T _).nonzero _ ((hA a).symm.trans (by rw [h,map_zero]))⟩

end Stages
end Erdos101.LiftData12

namespace Erdos101.LiftData12
open FourLift CurveChange13 Filter Finset
open scoped Classical
variable {E L:Type*} [Field E] [CharZero E] {ι:E→+*ℝ} {p:L→Fin 3→E}
  {κ ρ:ℕ→Type*} [∀ n,Fintype (κ n)] [∀ n,Fintype (ρ n)] [∀ n,DecidableEq (κ n)] [∀ n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {T:Test ι}

namespace Stages
variable (R:Stages D T)


def rate : ℕ := 32*(max 1 D.M)^2

def Sparse (j:ℕ) : Prop :=
  ∃ (s:(R.core j).V→T.Fˣ) (P:Finset (ρ (R.t j))), rate (D:=D)*P.card≤(R.core j).V.card^2 ∧
  ∀ i:(R.core j).Rows, (i.1:ρ (R.t j))∉P → ∃ a b:T.k, algebraMap T.k T.F a=((R.core j).H.twist s).a i ∧
    algebraMap T.k T.F b=((R.core j).H.twist s).b i


theorem ratio_sparse (j:ℕ) (hlate:32≤j) (good:R.Sparse j) :
    ∃ U:Submodule (algebraicClosure ℚ E) E, ∃ _:FiniteDimensional (algebraicClosure ℚ E) U,
      Module.finrank (algebraicClosure ℚ E) U ≤ (3*(4*Fintype.card Perm*D.M)^2+1)^32 ∧
      ∀ x:κ (R.t j), ∀ i b:Fin 3,p (D.name _ x) b≠0 → ∃t∈U,t≠0 ∧ (p (D.name _ x) i/p (D.name _ x) b)*t∈U := by
  let n := R.t j
  let k := D.level n
  let C := R.core j
  let q := max 1 D.M
  have hk : 2≤k := (by omega : 2≤n+2).trans (D.growth _)
  obtain ⟨s,P,hP,hgood⟩ := good
  have old : 32*(univ\C.E).card≤k*k := by
    have hs : (((univ\C.E).card:ℝ)/(k:ℝ)^2)≤1/32 :=
      (R.loss j).trans ((RobustCatalog.tol_antitone hlate).trans (by norm_num [RobustCatalog.tol]))
    have hk' : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
    have hs' := (div_le_iff₀ (show 0<(k:ℝ)^2 by positivity)).mp hs
    have hs'' : (32:ℝ)*((univ\C.E).card:ℝ) ≤ (k:ℝ)*k := by nlinarith
    exact_mod_cast hs''
  have size : C.V.card≤q*k := (Finset.card_le_univ _).trans ((D.order _).trans (Nat.mul_le_mul_right _ (le_max_right ..)))
  have add : 32*P.card≤k*k := by
    apply Nat.le_of_mul_le_mul_right (c:=q^2) _ (by positivity [show 0<q from (by omega : 0<(1:ℕ)).trans_le (le_max_left ..)])
    calc
      _ = rate (D:=D)*P.card := by dsimp [rate,q]; ring
      _ ≤ C.V.card^2 := hP
      _ ≤ (q*k)^2 := Nat.pow_le_pow_left size _
      _ = _ := by ring
  have fin : C.damage P ≤ (univ\C.E).card+P.card := by
    apply (Finset.card_le_card (t:=(univ\C.E)∪P) ?_).trans (Finset.card_union_le ..)
    intro e he
    change e∈univ\(C.E\P) at he
    by_cases hp:e∈P
    · exact mem_union_right _ hp
    · exact mem_union_left _ <| mem_sdiff.mpr ⟨mem_univ _,fun hc=>(mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨hc,hp⟩)⟩
  have budget :16*C.damage P ≤ k*k := by omega
  obtain ⟨B⟩ := C.exists_cut D.M (by change 0<k; omega) (D.order _) (D.degree_all _) P budget
  let r (x:B.G.V) := s ⟨x.val,B.subV x.property⟩
  have const (i:B.G.Rows) : ∃ a b:T.k, algebraMap T.k T.F a=(B.G.H.twist r).a i ∧
    algebraMap T.k T.F b=(B.G.H.twist r).b i := by
    have hi := mem_sdiff.mp (B.subE i.1.property)
    exact hgood (⟨⟨i.1,hi.1⟩,i.2⟩) hi.2
  obtain ⟨U,hU,hd,h⟩ := T.original_window B (D.initial n) hk (by change k≤3*k; omega) (D.order _) budget
    (fun x=>p (D.name _ x)) (D.actual _) r const
  exact ⟨U,hU,hd,fun x=>h x (mem_univ x)⟩


theorem frequent_ratio (often:∃ᶠ j in atTop,R.Sparse j) : ∃ᶠ n in atTop,
    ∃ U:Submodule (algebraicClosure ℚ E) E, ∃ _:FiniteDimensional (algebraicClosure ℚ E) U,
      Module.finrank (algebraicClosure ℚ E) U ≤ (3*(4*Fintype.card Perm*D.M)^2+1)^32 ∧
      ∀ x:κ n, ∀ i b:Fin 3,p (D.name n x) b≠0 → ∃t∈U,t≠0 ∧ (p (D.name n x) i/p (D.name n x) b)*t∈U := by
  rw [frequently_atTop] at *
  intro n
  obtain ⟨j,hj,h⟩ := often (max 32 n)
  exact ⟨R.t j,((le_max_right _ _).trans hj).trans (R.grows.id_le j),R.ratio_sparse j ((le_max_left ..).trans hj) h⟩

end Stages
end Erdos101.LiftData12

namespace Erdos101.LiftData12.Stages
open FourLift CurveChange13 Filter Matrix
variable {E L:Type*} [Field E] [CharZero E] {ι:E→+*ℝ} {p:L→Fin 3→E}
  {κ ρ:ℕ→Type*} [∀ n,Fintype (κ n)] [∀ n,Fintype (ρ n)] [∀ n,DecidableEq (κ n)] [∀ n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {T:Test ι} (R:Stages D T)


theorem chart_matrix {J:Type*} [Fintype J] [DecidableEq J] (j:ℕ)
    (A:(R.core j).H.Space ≃ₗ[T.F] (J→T.F)) (s:(R.core j).V→T.Fˣ) :
    ∃ M:Matrix (Fin 3) J T.F, ∀ i:(R.core j).V,
      M *ᵥ ((s i:T.F) • A ((R.core j).H.site i)) =
      (s i:T.F) • ![T.φ (p (D.name (R.t j) i) 0),T.φ (p (D.name (R.t j) i) 1),1] := by
  obtain ⟨π,h⟩ := (R.core j).admits_projection (D.testedRays T _) (D.tested_actual T _).models
  let P := π.comp A.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' P,?_⟩
  intro i
  simp only [LinearMap.toMatrix'_mulVec,map_smul,P,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,h]
  congr 1
  ext k
  fin_cases k <;> simp [testedRays,push,D.affine]


theorem global_window (often:∃ᶠ j in atTop,R.Sparse j) :
    ∃ U:Submodule (algebraicClosure ℚ E) E, ∃ _:FiniteDimensional (algebraicClosure ℚ E) U,
      ∀ l (i:Fin 2), ∃a b:U, (b:E)≠0 ∧ p l i.castSucc=(a:E)/b := by
  obtain ⟨u,hu,hh⟩ := extraction_of_frequently_atTop (R.frequent_ratio often)
  exact D.glue u hu.tendsto_atTop (Eventually.of_forall hh)

end Erdos101.LiftData12.Stages







