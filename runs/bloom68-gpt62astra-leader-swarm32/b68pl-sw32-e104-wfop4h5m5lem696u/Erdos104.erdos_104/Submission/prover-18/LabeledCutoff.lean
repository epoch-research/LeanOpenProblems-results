import Submission.RetainedSlots
import Submission.SparseCutoff

/-! # Sparse-chart exclusion on the original selected labels

The relative old component need only have ordinary lifts on the original site and
center arrays. The site universe is the selected subset, and all center slots and
coalescing center-chord tests keep their original labels, not the abstract triples. -/

noncomputable section
namespace Erdos104.CurveDiagram
open Finset HeightFrame MarkedPocket PencilCore
open scoped ComplexConjugate

/-- A common regular ordinary snapshot on the two *labelled* rosters, in sum-index
form. In particular a proper ordinary fiber proves separate injectivity over the
original function field too. The old chart need not have a field conjugation. -/
structure PairEval {U O F : Type*} [Field F] (z w : U⊕O→F) where
  ring : Subring F
  ev : ring →+* ℂ
  Z : U ⊕ O → ring
  W : U ⊕ O → ring
  genZ : ∀i, (Z i:F)=z i
  genW : ∀i, (W i:F)=w i
  conjW : ∀i, ev (W i)=conj (ev (Z i))
  sites : Function.Injective (fun i:U ↦ ev (Z (.inl i)))
  centers : Function.Injective (fun e:O ↦ ev (Z (.inr e)))

section Eval
variable {F U O : Type*} [Field F] {z w : U⊕O→F} (p : PairEval z w)

/-- Direct constructor from arrays `.genZ/.genW/.realZ/.realW` such as those in
an actual ordinary specialization, with injective original ordinary coordinates. -/
def PairEval.of_arrays (S : Subring F) (ev : S→+*ℂ) (Z W : U⊕O→S) (realZ : U⊕O→ℂ)
    (gZ : ∀i,(Z i:F)=z i) (gW : ∀i,(W i:F)=w i) (rZ : ∀i,ev (Z i)=realZ i)
    (rW : ∀i,ev (W i)=conj (realZ i))
    (s : Function.Injective (fun i:U ↦ realZ (.inl i))) (c : Function.Injective (fun e:O ↦ realZ (.inr e))) : PairEval z w :=
  ⟨S,ev,Z,W,gZ,gW,fun i ↦ (rW i).trans (congrArg conj (rZ i)).symm,
   fun i j h ↦ s ((rZ _).symm.trans (h.trans (rZ _))),fun e f h ↦ c ((rZ _).symm.trans (h.trans (rZ _)))⟩

private lemma report {i j : U⊕O} (g : w i=w j) : p.ev (p.Z i)=p.ev (p.Z j) := by
  apply (starRingEnd ℂ).injective; rw [←p.conjW,←p.conjW]
  exact congrArg p.ev (Subtype.ext ((p.genW i).trans (g.trans (p.genW j).symm)))

include p

lemma PairEval.siteZ : Function.Injective (fun i:U ↦ z (.inl i)) := fun i j h ↦
  p.sites (congrArg p.ev (Subtype.ext ((p.genZ _).trans (h.trans (p.genZ _).symm))))

lemma PairEval.siteW : Function.Injective (fun i:U ↦ w (.inl i)) := fun _ _ h ↦ p.sites (report p h)
lemma PairEval.centerW : Function.Injective (fun e:O ↦ w (.inr e)) := fun _ _ h ↦ p.centers (report p h)
end Eval

lemma trans_of_avoids {F : Type*} [Field F] [Algebra ℂ F] {z : F}
    (hz : ∀a : ℂ,z≠algebraMap ℂ F a) : Transcendental ℂ z := by
  intro alg
  have h := mem_algebraicClosure_iff.mpr alg
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ F)] at h
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp h
  exact hz a ha.symm

/-- Split arrays over the original component and only its actual marked, pinned
incidences. Avoiding every old scalar is enough; no formal genus, height or
algebraic dimension information is given by the frontend. -/
structure Labeled {U O : Type*} (F : Type*) [Field F] [Algebra ℂ F] (slot : O→Fin 3→U) where
  z : U ⊕ O → F
  w : U ⊕ O → F
  paired : PairEval z w
  hit : ∀e k, (z (.inl (slot e k))-z (.inr e))*(w (.inl (slot e k))-w (.inr e))=1
  origin : ∃i:U, z (.inl i)=0 ∧ w (.inl i)=0
  spoke : ∃e k, z (.inl (slot e k))-z (.inr e)=1
  avoids : ∀e f : O,e≠f → ∀a:ℂ, (z (.inr e)-z (.inr f))*(w (.inr e)-w (.inr f))≠algebraMap ℂ F a

section Roster
variable {V C F : Type*} [DecidableEq V] [Field F] [Algebra ℂ F] {idx : C→Fin 3→V}
    {H U₀ n d} (A : Selection (slots idx) H U₀ n d) (P : Labeled F A.localSlot)

abbrev Labeled.site (i:A.U) : Pt F := (P.z (.inl i),P.w (.inl i))
abbrev Labeled.center (e:A.O) : Pt F := (P.z (.inr e),P.w (.inr e))

/-- Unmarked triples do not need a center. The filler off `A.T` is never queried. -/
def Labeled.extend (t : Finset A.U) : Pt F := if ht : t∈A.T then P.center A (A.rho.symm ⟨t,ht⟩) else (0,0)

@[simp] lemma Labeled.extend_eq (e : A.O) : P.extend A (A.rho e).val=P.center A e := by
  simp only [Labeled.extend,dif_pos (A.rho e).prop,A.rho.symm_apply_apply]

def Labeled.ordinary : Ordinary (P.site A) A.T (P.extend A) := by
  let r := P.paired
  refine Ordinary.of_records A.rho r.ring r.ev (fun i ↦ r.ev (r.Z (.inl i))) (fun e ↦ r.ev (r.Z (.inr e)))
    r.sites r.centers (fun i ↦ ⟨r.Z _,r.genZ _,rfl⟩) (fun i ↦ ⟨r.W _,r.genW _,r.conjW _⟩) ?_ ?_
  · intro e; rw [P.extend_eq]; exact ⟨r.Z _,r.genZ _,rfl⟩
  · intro e; rw [P.extend_eq]; exact ⟨r.W _,r.genW _,r.conjW _⟩

lemma Labeled.core (hN : d+1 ≤ A.U.card) : Core (P.site A) A.T (P.extend A) := by
  classical
  have rwslot (e:A.O) (i:A.U) : i∈(A.rho e).val ↔ ∃k,A.localSlot e k=i := by rw [A.rho_slots,mem_slots]
  obtain ⟨r,hr,hr'⟩ := P.origin
  obtain ⟨e,k,pin⟩ := P.spoke
  have N : 1<A.O.card := by
    by_contra! fail
    have h := A.dense.trans (Nat.mul_le_mul_left d fail)
    simp only [mul_one] at h
    nlinarith [hN, Nat.le_self_pow (by decide : 2≠0) A.U.card]
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp N
  let a : A.O := ⟨u,hu⟩; let b : A.O := ⟨v,hv⟩
  refine ⟨A.pocket,A.linear,P.paired.siteZ,P.paired.siteW,?_,A.three,?_,⟨r,Prod.ext hr hr'⟩,
    ⟨(A.rho e).val,(A.rho e).prop,A.localSlot e k,(rwslot ..).mpr ⟨k,rfl⟩,?_⟩,
    ⟨(A.rho a).val,(A.rho a).prop,(A.rho b).val,(A.rho b).prop,?_⟩⟩
  · intro t ht t' ht' hh
    change t∈A.T at ht; change t'∈A.T at ht'
    let e:=A.rho.symm ⟨t,ht⟩; let f:=A.rho.symm ⟨t',ht'⟩
    have ef : e=f := P.paired.centerW (by simpa only [Labeled.extend,dif_pos ht,dif_pos ht'] using hh)
    exact congrArg Subtype.val (by simpa only [e,f,A.rho.apply_symm_apply] using congrArg A.rho ef : (⟨t,ht⟩:A.T)=⟨t',ht'⟩)
  · intro t ht i hi
    let e := A.rho.symm ⟨t,ht⟩
    have hh : A.rho e=⟨t,ht⟩ := A.rho.apply_symm_apply _
    obtain ⟨k,hk⟩ := (rwslot e i).mp (by rw [hh]; exact hi)
    change chord (P.site A i) (P.extend A t)=1
    rw [←hk,Labeled.extend,dif_pos ht]; exact P.hit e k
  · rw [P.extend_eq]; exact pin
  · rw [P.extend_eq,P.extend_eq]; exact trans_of_avoids (P.avoids a b (fun h ↦ ne (congrArg Subtype.val h)))
end Roster

/-- Top-level original-label interface. A uniform sparse-bank ban rules out these
charts once the *square* of the number of seed scalars is a small fraction of n. -/
theorem labeled_ban (all : ∀d R, 0<d → ∃B,BankBan d R B) (d Q : ℕ) (hd : 0<d) :
    ∃ K : ℕ, 0<K ∧ ∀{F σ V C : Type} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F]
    [Fintype σ] [DecidableEq σ] [DecidableEq V] {idx : C→Fin 3→V} {H U₀ n},
    ∀(A : Selection (slots idx) H U₀ n d) (P : Labeled F A.localSlot) (v:σ→F) (L:ℕ),
    Box v L → L ≤ Fintype.card σ*Q → (∀j, ∃i:A.U, v j=P.z (.inl i) ∨ v j=P.w (.inl i)) →
    K*(Fintype.card σ+1)^2 ≤ A.U.card → False := by
  obtain ⟨B,hB,kill⟩ := sparse_ban all d Q hd
  let K := max B (d+1)
  refine ⟨K,hB.trans_le (le_max_left ..),?_⟩
  intro F σ V C _ _ _ _ _ _ idx H U₀ n A P v L hbox hL hforms hK
  have h1 := (Nat.le_mul_of_pos_right K (Nat.pow_pos (Nat.succ_pos (Fintype.card σ)) (n:=2))).trans hK
  apply kill (algebraMap ℚ ℂ) v L (P.site A) A.T (P.extend A) hbox hL (PencilCore.split_forms hforms)
  · rw [Fintype.card_coe]; exact (Nat.mul_le_mul_right _ (le_max_left ..)).trans hK
  · rw [Fintype.card_coe,← A.card_eq]; exact A.dense
  exacts [P.core A ((le_max_right ..).trans h1),P.ordinary A]

end Erdos104.CurveDiagram
