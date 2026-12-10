import Submission.CurveChange13
import Submission.Windows13


namespace Erdos101.CurveChange13
open FourLift


private theorem transversal {A B:Type*} [CommGroup A] [CommGroup B] (f:A→*B) :
    ∃ t:B→A, ∀ x y:B, ∀ a:A, x*f a=y → f (t x)*f a=f (t y) := by
  let q := QuotientGroup.mk' f.range
  obtain ⟨s,hs⟩ := (QuotientGroup.mk'_surjective f.range).hasRightInverse
  have diff (b:B) : b / s (q b) ∈ f.range :=
    (QuotientGroup.eq_iff_div_mem).mp (hs (q b)).symm
  choose t ht using diff
  refine ⟨t,?_⟩
  rintro x _ a rfl
  have h1 : q (f a)=1 := (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
  rw [ht,ht,map_mul,h1,mul_one]
  simp [div_eq_mul_inv,mul_right_comm]


theorem descend {A B V:Type*} [CommGroup A] [CommGroup B] (f:A→*B) (K:Subgroup B) (s:V→B) :
    ∃ r:V→A, ∀ u v:V, ∀ a:A, s u*f a/s v∈K → f (r u*a/r v)∈K := by
  let π := QuotientGroup.mk' K
  let ψ := π.comp f
  obtain ⟨t,ht⟩ := transversal ψ
  refine ⟨fun v=>t (π (s v)),?_⟩
  intro u v a h
  have hx : π (s u) * ψ a = π (s v) := by
    have h1 : π (s u*f a/s v)=1 := (QuotientGroup.eq_one_iff _).mpr h
    exact div_eq_one.mp (by simpa only [map_div,map_mul,ψ,MonoidHom.comp_apply] using h1)
  apply (QuotientGroup.eq_one_iff _).mp
  change ψ (t (π (s u))*a / t (π (s v))) = 1
  rw [map_div,map_mul,ht _ _ _ hx, div_self']

variable {E:Type*} [Field E] [CharZero E] {ι:E→+*ℝ} (T:Test ι)


theorem Test.restore_switch {V:Type*} (s:V→T.Fˣ) :
    ∃ r:V→Eˣ, ∀ u v:V, ∀ a:E,
      (∃ c:T.k, algebraMap T.k T.F c=(s u:T.F)*T.φ a*↑(s v)⁻¹) →
      ∃ c:algebraicClosure ℚ E, (c:E)=(r u:E)*a*↑(r v)⁻¹ := by
  let f := Units.map T.φ.toMonoidHom
  let j := Units.map (algebraMap T.k T.F).toMonoidHom
  obtain ⟨r,hr⟩ := descend f j.range s
  refine ⟨r,?_⟩
  rintro u v a ⟨c,hc⟩
  by_cases h0 : a=0
  · exact ⟨0,by simp [h0]⟩
  let a' := Units.mk0 a h0
  have c0 : c≠0 := by
    intro h
    exact (mul_ne_zero (mul_ne_zero (s u).ne_zero ((map_ne_zero T.φ).mpr h0)) ((s v)⁻¹).ne_zero)
      (hc.symm.trans (by simp [h]))
  have mem : s u*f a'/s v ∈ j.range := by
    refine ⟨Units.mk0 c c0, Units.ext ?_⟩
    simpa only [f,j,a',Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Units.val_mk0,div_eq_mul_inv,Units.val_mul] using hc
  obtain ⟨b,hb⟩ := hr u v a' mem
  let x := (r u:E)*a*↑(r v)⁻¹
  have maps : algebraMap T.k T.F (b:T.k) = T.φ x := by
    simpa only [f,j,x,a',Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Units.val_mk0,div_eq_mul_inv,Units.val_mul] using congrArg Units.val hb
  have h_alg : IsAlgebraic ℚ x := by
    by_contra hx
    exact T.nonconstant _ hx (maps ▸ isAlgebraic_algebraMap (A:=T.F) (b:T.k))
  exact ⟨⟨x,mem_algebraicClosure_iff.mpr h_alg⟩,rfl⟩

end Erdos101.CurveChange13

namespace Erdos101.CurveChange13
open FourLift
variable {E F κ ρ:Type*} [Field E] [Field F] [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
  {n n₀ M:ℕ} {P:Finset ρ} {W:Web E κ ρ}


def underlyingCore (φ:E→+*F) (C:(mapWeb φ W).Core n) : W.Core n :=
  ⟨C.V,C.E,C.endpoints,C.degree⟩

def underlyingCut (φ:E→+*F) {C:(mapWeb φ W).Core n} (B:C.Cut M P) : (underlyingCore φ C).Cut M P :=
  ⟨underlyingCore φ B.G,B.subV,B.subE,B.small,B.lost,B.cost⟩

variable [CharZero E] {ι:E→+*ℝ} (T:Test ι)


theorem Test.original_gains (G:(mapWeb T.φ W).Core n) (s:G.V→T.Fˣ)
    (constant:∀ i:G.Rows, ∃ a b:T.k, algebraMap T.k T.F a=(G.H.twist s).a i ∧
        algebraMap T.k T.F b=(G.H.twist s).b i) :
    ∃ r:G.V→Eˣ, ∀ j:(underlyingCore T.φ G).Rows, ∃ a b:algebraicClosure ℚ E,
      (a:E)=((underlyingCore T.φ G).H.twist r).a j ∧ (b:E)=((underlyingCore T.φ G).H.twist r).b j := by
  obtain ⟨r,hr⟩ := T.restore_switch s
  refine ⟨r,?_⟩
  intro j
  obtain ⟨a,b,ha,hb⟩ := constant j
  obtain ⟨z,hz⟩ := hr (G.H.u j) (G.H.v j) (W.a j.1 j.2) ⟨a,ha⟩
  obtain ⟨w,hw⟩ := hr (G.H.u j) (G.H.w j) (W.b j.1 j.2) ⟨b,hb⟩
  exact ⟨z,w,hz,hw⟩


theorem Test.original_window {C:(mapWeb T.φ W).Core n} (B:C.Cut M P) (C₀:W.Core n₀)
    (hn:2≤n) (hle:n≤n₀) (hsize:Fintype.card κ≤M*n) (loss:16*C.damage P≤n*n)
    (p:κ→Fin 3→E) (geom:Web.Actual (W:=W) p) (s:B.G.V→T.Fˣ)
    (constant:∀ i:B.G.Rows, ∃ a b:T.k, algebraMap T.k T.F a=(B.G.H.twist s).a i ∧
        algebraMap T.k T.F b=(B.G.H.twist s).b i) :
    ∃ U:Submodule (algebraicClosure ℚ E) E, ∃ _ : FiniteDimensional (algebraicClosure ℚ E) U,
      Module.finrank (algebraicClosure ℚ E) U ≤ (3*(4*Fintype.card Perm*M)^2+1)^32 ∧
      ∀ x∈C₀.V, ∀ i b:Fin 3, p x b ≠ 0 → ∃ t∈U,t≠0 ∧ (p x i/p x b)*t∈U := by
  obtain ⟨r,h⟩ := T.original_gains B.G s constant
  exact (underlyingCut T.φ B).ratio_original C₀ hn hle hsize loss p geom r h

end Erdos101.CurveChange13





