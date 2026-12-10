import Submission.NativeCurve13
import Submission.Mixed29.Rank


set_option linter.unusedSectionVars false
namespace Erdos101.NativeTrace13
open Finset Submodule
open scoped Classical
private theorem pair_comp {V U:Type*} (f:V→U) (x y:V) : f ∘ ![x,y]=![f x,f y] := by
  funext i; fin_cases i <;> rfl

private theorem mapped_span {K V U:Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (A:V≃ₗ[K]U) (x y z:V) (r s t:Kˣ) :
    (r:K)•A x ∈ span K {(s:K)•A y,(t:K)•A z} ↔ x∈span K {y,z} := by
  rw [smul_mem_iff _ r.ne_zero]
  have h:span K {(s:K)•A y,(t:K)•A z}=span K {A y,A z} := by
    rw [span_insert,span_singleton_smul_eq s.isUnit,span_singleton_smul_eq t.isUnit,←span_insert]
  rw [h,mem_span_pair,mem_span_pair]
  constructor <;> rintro ⟨a,b,he⟩
  · exact ⟨a,b,A.injective (by simpa only [map_add,map_smul] using he)⟩
  · exact ⟨a,b,by simpa only [map_add,map_smul] using congrArg A he⟩

end Erdos101.NativeTrace13

namespace Erdos101.LiftData12.Stages
open NativeTrace13 FourLift CurveChange13 Finset
open scoped Classical
universe u v
variable {E L J:Type*} [Field E] [CharZero E] {p:L→Fin 3→E} {κ:ℕ→Type u} {ρ:ℕ→Type v}
  [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)] [∀n,DecidableEq (κ n)] [∀n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {e:E→+*ℝ} {T:Test e} (R:Stages D T)

noncomputable abbrev raw (j:ℕ) (A:(R.core j).H.Space≃ₗ[T.F](J→T.F)) (σ:(R.core j).V→T.Fˣ) (x:(R.core j).V) :=
  (σ x:T.F) • A ((R.core j).H.site x)

theorem raw_nonzero (j:ℕ) (A:(R.core j).H.Space≃ₗ[T.F](J→T.F)) (σ:(R.core j).V→T.Fˣ) (x:(R.core j).V) : R.raw j A σ x≠0 := by
  obtain ⟨π,hπ⟩ := (R.core j).admits_projection (D.testedRays T _) (D.tested_actual T _).models
  intro he
  have hh := A.injective <| ((smul_eq_zero.mp he).resolve_left (σ x).ne_zero).trans A.map_zero.symm
  exact (D.tested_actual T (R.t j)).nonzero x.val <| (hπ x).symm.trans (by rw [hh,map_zero])


theorem chart_trace (j:ℕ) (A:(R.core j).H.Space≃ₗ[T.F](J→T.F)) (σ:(R.core j).V→T.Fˣ) :
    Mixed29.Trace univ (fun i a=>(R.core j).point a i) (R.raw j A σ) := by
  let n:=R.t j
  let C:=R.core j
  let W:=D.testedWeb T n
  have geom:=D.tested_actual T n
  obtain ⟨π,hπ⟩ := C.admits_projection (D.testedRays T n) geom.models
  constructor
  · intro a _; exact (R.physical_counts j).1 a
  · intro x y hxy
    rw [raw,raw,LinearIndependent.pair_smul_smul_iff (σ x).isUnit (σ y).isUnit]
    have hc (i b:C.V) (ne:i≠b) : LinearIndependent T.F ![C.H.site i,C.H.site b] := by
      apply LinearIndependent.of_comp π
      rw [pair_comp,hπ,hπ]
      exact (LinearIndependent.pair_iff' (geom.nonzero i)).mpr <| fun c h=>geom.apart b i (fun he=>ne (Subtype.ext he.symm)) c h.symm
    have hh := (hc _ _ hxy).map' A.toLinearMap (LinearMap.ker_eq_bot.mpr A.injective)
    rw [pair_comp] at hh; exact hh
  · intro a _ x
    apply (mapped_span A (C.H.site x) (C.H.site (C.point a 0)) (C.H.site (C.point a 1)) (σ x) (σ _) (σ _)).trans
    rw [←C.exact_secant geom a 0 1 (by decide) x,W.mem_ends]
    exact ⟨fun ⟨i,h⟩=>⟨i,Subtype.ext h⟩,fun ⟨i,h⟩=>⟨i,congrArg Subtype.val h⟩⟩
  · rintro a _ b _ i t hn ⟨i',hi⟩ ⟨t',ht⟩
    apply Subtype.ext
    exact W.linear ((W.distinct a).ne hn) (Set.mem_range_self i) (Set.mem_range_self t)
      ⟨i',congrArg Subtype.val hi.symm⟩ ⟨t',congrArg Subtype.val ht.symm⟩

end Erdos101.LiftData12.Stages

namespace Erdos101.NativeTrace13
open EuclideanGeometry Finset
open scoped Classical EuclideanGeometry
variable {K J V W V' W':Type*} [Field K] [Fintype V] [Fintype W] [Fintype V'] [Fintype W']


theorem reindex_trace (I:V'≃V) (E:W'≃W) (row:Fin 4→W→V) (q:V→J→K) (h:Mixed29.Trace univ row q) :
    Mixed29.Trace univ (fun i a=>I.symm (row i (E a))) (q ∘ I) := by
  constructor
  · intro a _; exact I.symm.injective.comp (h.distinct (E a) (mem_univ _))
  · intro x y hn; exact h.rays _ _ (I.injective.ne hn)
  · intro a _ x
    simp only [Function.comp_apply,Equiv.apply_symm_apply,Equiv.symm_apply_eq]
    exact h.trace (E a) (mem_univ _) (I x)
  · rintro a _ b _ i l ne ⟨c,hc⟩ ⟨d,hd⟩
    exact E.injective <| h.unique _ (mem_univ _) _ (mem_univ _) i l ne ⟨c,I.symm.injective hc⟩ ⟨d,I.symm.injective hd⟩


def FinTest (mask:(J→K)→Bool) (N H:ℕ) : Prop :=
  ∀ (n m:ℕ) (p:Fin 4→Fin m→Fin n) (q:Fin n→J→K), Mixed29.Trace univ p q →
    ∀ z:Fin n→ℝ², N≤n → Function.Injective z → NonCollinearFor 5 (Set.range z) →
      (∀a:Fin m,Collinear ℝ (Set.range (fun i=>z (p i a)))) → (∀i,q i≠0) →
      H*(univ.filter fun a=>∃i j:Fin 4,mask (q (p i a))≠mask (q (p j a))).card ≤ n^2


theorem FinTest.apply {N H:ℕ} {mask:(J→K)→Bool} (h:FinTest mask N H)
    (p:Fin 4→W→V) (q:V→J→K) (tr:Mixed29.Trace univ p q) (z:V→ℝ²) (hN:N≤Fintype.card V)
    (hi:Function.Injective z) (hc:NonCollinearFor 5 (Set.range z))
    (hl:∀a:W,Collinear ℝ (Set.range (fun i=>z (p i a)))) (nz:∀i,q i≠0) :
    H*(univ.filter fun a=>∃i j:Fin 4,mask (q (p i a))≠mask (q (p j a))).card ≤(Fintype.card V)^2 := by
  classical
  let I:Fin (Fintype.card V)≃V:=(Fintype.equivFin V).symm
  let E:Fin (Fintype.card W)≃W:=(Fintype.equivFin W).symm
  let r := fun i a=>I.symm (p i (E a))
  let q' := q ∘ I
  have c0 : EuclideanGeometry.NonCollinearFor 5 (Set.range (z ∘ I)) := by
    apply hc.subset
    rintro _ ⟨a,rfl⟩; exact Set.mem_range_self (I a)
  have small := h _ _ r q' (reindex_trace I E p q tr) (z ∘ I) hN (hi.comp I.injective)
    c0 (fun a=>by simpa [r] using hl (E a)) (fun x=>nz (I x))
  apply le_trans _ small
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn E.symm _ E.symm.injective.injOn
  intro a ha
  obtain ⟨i,j,hm⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,i,j,by simpa [r,q'] using hm⟩

end Erdos101.NativeTrace13

namespace Erdos101.LiftData12.Stages
open NativeTrace13 FourLift CurveChange13 Finset
open scoped Classical
variable {E L J:Type*} [Field E] [CharZero E] {p:L→Fin 3→E} {κ ρ:ℕ→Type*}
  [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)] [∀n,DecidableEq (κ n)] [∀n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {e:E→+*ℝ} {T:Test e} (R:Stages D T)


theorem native_mask {s N:ℕ} (j:ℕ) (hn:N≤(R.core j).V.card) (A:(R.core j).H.Space≃ₗ[T.F](J→T.F))
    (sc:(R.core j).V→T.Fˣ) (f:(J→T.F)→Bool) (test:FinTest f N s) :
    s*(univ.filter fun a=>∃i b:Fin 4,f (R.raw j A sc ((R.core j).point a i))≠f (R.raw j A sc ((R.core j).point a b))).card ≤
      (Fintype.card (R.core j).V)^2 := by
  obtain ⟨z,hz,hc,hl,_⟩ := R.primary j
  exact test.apply (fun i a=>(R.core j).point a i) _ (R.chart_trace j A sc) z (by simpa) hz hc hl (R.raw_nonzero j A sc)

end Erdos101.LiftData12.Stages



