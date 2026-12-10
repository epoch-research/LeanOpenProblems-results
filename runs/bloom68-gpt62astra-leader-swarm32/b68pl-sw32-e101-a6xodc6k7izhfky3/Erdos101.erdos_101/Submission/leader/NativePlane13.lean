import FormalConjecturesUtil
import Submission.TestFamily13


set_option linter.unusedSectionVars false
namespace Erdos101.NativePlane13
open FourLift CurveChange13 Finset Set EuclideanGeometry
open scoped EuclideanGeometry Classical

noncomputable def hom (z:ℝ²) : Fin 3 → ℝ := ![z 0,z 1,1]

theorem join_iff (a b c:ℝ²) : c ∈ affineSpan ℝ {a,b} ↔ hom c ∈ Submodule.span ℝ {hom a,hom b} := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, Submodule.mem_span_pair]
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨1-s,s,?_⟩
    ext i
    fin_cases i <;> simp [hom,AffineMap.lineMap_apply_module]
  · rintro ⟨r,s,hs⟩
    have rs : r+s=1 := by simpa [hom] using congrFun hs 2
    refine ⟨s,?_⟩
    rw [AffineMap.lineMap_apply_module,show (1:ℝ)-s=r by linarith]
    apply PiLp.ext
    intro i
    fin_cases i
    · exact congrFun hs 0
    · exact congrFun hs 1


theorem no_five {I:Type*} [Fintype I] (z:I→ℝ²) (inj:Function.Injective z)
    (cap:∀i j:I,i≠j→(univ.filter fun x=> hom (z x) ∈ Submodule.span ℝ {hom (z i),hom (z j)}).card≤4) :
    NonCollinearFor 5 (Set.range z) := by
  classical
  intro S hsub hfin hcard hline
  obtain ⟨u,hu,v,hv,huv⟩ := (Set.one_lt_ncard hfin).mp (show 1<S.ncard by omega)
  obtain ⟨i,rfl⟩ := hsub hu
  obtain ⟨j,rfl⟩ := hsub hv
  let S' := univ.filter fun t:I=>z t∈S
  have dim : S'.card=5 := by
    have he : (↑S':Set I)=z ⁻¹' S := by ext; simp [S']
    rw [← Set.ncard_coe_finset,he,Set.ncard_preimage_of_injective_subset_range inj hsub,hcard]
  have hh : S' ⊆ univ.filter fun x=>hom (z x) ∈ Submodule.span ℝ {hom (z i),hom (z j)} := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(join_iff ..).mp <| hline.mem_affineSpan_of_mem_of_ne hu hv (mem_filter.mp hx).2 huv⟩
  have h := (Finset.card_le_card hh).trans (cap i j (fun he=>huv (congrArg z he)))
  omega

end Erdos101.NativePlane13

namespace Erdos101.LiftData12
open FourLift CurveChange13 Finset Set EuclideanGeometry NativePlane13
open scoped EuclideanGeometry Classical
variable {E L:Type*} [Field E] [CharZero E] {p:L→Fin 3→E} {κ ρ:ℕ→Type*}
  [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)] [∀n,DecidableEq (κ n)] [∀n,DecidableEq (ρ n)]
  (D:LiftData12 p κ ρ) (e:E→+*ℝ)

noncomputable def realPoint (n:ℕ) (i:κ n) : ℝ² := WithLp.toLp 2 (fun t:Fin 2=>e (p (D.name n i) t.castSucc))

theorem realPoint_hom (n:ℕ) (i:κ n) : hom (D.realPoint e n i) = push e (p (D.name n i)) := by
  ext t
  fin_cases t <;> simp [hom,realPoint,push,D.affine]

theorem realPoint_injective (n:ℕ) : Function.Injective (D.realPoint e n) := by
  intro i j hh
  by_contra ne
  apply D.apart n i j ne 1
  rw [one_smul]
  have h := congrArg hom hh
  simp only [realPoint_hom] at h
  exact funext (fun t=>e.injective (congrFun h t))

theorem realPoint_join (n:ℕ) (i j v:κ n) : D.realPoint e n v∈affineSpan ℝ {D.realPoint e n i,D.realPoint e n j} ↔
    p (D.name n v) ∈ Submodule.span E {p (D.name n i),p (D.name n j)} := by
  rw [join_iff,realPoint_hom,realPoint_hom,realPoint_hom,scalar_secant]

theorem realPoint_cap (n:ℕ) : NonCollinearFor 5 (Set.range (D.realPoint e n)) := by
  apply no_five _ (D.realPoint_injective e n)
  intro i j ne
  simp only [D.realPoint_hom,scalar_secant]
  exact D.cap n i j ne

set_option maxHeartbeats 1000000 in
private theorem roles : ∀ (a b c:Fin 4), a≠b → a≠c → b≠c → ∃ σ:Perm, σ 0=a ∧ σ 1=b ∧ σ 2=c := by decide

theorem realPoint_incidence (n:ℕ) (a:ρ n) (i j:Fin 4) (ne:i≠j) (v:κ n) :
    D.realPoint e n v ∈ affineSpan ℝ {D.realPoint e n (D.slot n a i),D.realPoint e n (D.slot n a j)} ↔ v∈Set.range (D.slot n a) := by
  rw [D.realPoint_join e]
  constructor
  · intro h
    obtain ⟨r,s,hh⟩ := Submodule.mem_span_pair.mp h
    exact D.secant n a i j ne v r s hh.symm
  · rintro ⟨b,rfl⟩
    by_cases h:b=i
    · subst b; exact Submodule.subset_span (by simp)
    by_cases h':b=j
    · subst b; exact Submodule.subset_span (by simp)
    obtain ⟨σ,h0,h1,h2⟩ := roles b i j h h' ne
    obtain ⟨c,d,hh⟩ := D.models n a σ
    exact Submodule.mem_span_pair.mpr ⟨c,d,by simpa [h0,h1,h2] using hh.symm⟩

theorem realPoint_collinear (n:ℕ) (a:ρ n) : Collinear ℝ (Set.range (D.realPoint e n ∘ D.slot n a)) := by
  let z := D.realPoint e n ∘ D.slot n a
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨z 0,z 1-z 0,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ((D.realPoint_incidence e n a 0 1 (by decide) _).mpr (Set.mem_range_self t))
  exact ⟨r,hr.symm⟩

namespace Stages
variable {D e} {T:Test e} (R:Stages D T)


theorem primary (j:ℕ) : ∃ z:(R.core j).V→ℝ², Function.Injective z ∧ NonCollinearFor 5 (Set.range z) ∧
    (∀ a:(R.core j).E, Collinear ℝ (Set.range (z ∘ (R.core j).point a))) ∧
    (∀ a:(R.core j).E,∀ i b:Fin 4,i≠b→∀ x:(R.core j).V,
      z x ∈ affineSpan ℝ {z ((R.core j).point a i),z ((R.core j).point a b)} ↔ x∈Set.range ((R.core j).point a)) ∧
    ∀ (x:(R.core j).V) i, z x i=e (p (D.name (R.t j) x) i.castSucc) := by
  let n := R.t j
  let C := R.core j
  let z := D.realPoint e n ∘ ((↑):C.V→κ n)
  refine ⟨z,(D.realPoint_injective e n).comp Subtype.val_injective,
    (D.realPoint_cap e n).subset ?_,fun a=>D.realPoint_collinear e n a,?_,fun _ _=>rfl⟩
  · rintro _ ⟨x,rfl⟩; exact Set.mem_range_self _
  · intro a i b ne x
    rw [show z x∈affineSpan ℝ {z (C.point a i),z (C.point a b)} ↔ (x:κ n)∈Set.range (D.slot n a.val) from
      D.realPoint_incidence e n _ _ _ ne _]
    exact ⟨fun ⟨u,hu⟩=>⟨u,Subtype.ext hu⟩,fun ⟨u,hu⟩=>⟨u,congrArg Subtype.val hu⟩⟩

end Stages
end Erdos101.LiftData12




