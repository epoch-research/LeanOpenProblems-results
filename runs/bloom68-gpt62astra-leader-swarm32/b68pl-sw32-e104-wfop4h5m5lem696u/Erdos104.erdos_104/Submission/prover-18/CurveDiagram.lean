import Submission.IntegerHeights
import Submission.GaugeSnapshot

/-! # From the sparse one-parameter model to the actual proper gauge diagram

The vertex type is unchanged. A mark is one of the original robust triples,
including its original center and all three actual endpoint slots. The dense high
submask is a finset of these same marks, with cap one on any prescribed slot pair. -/

noncomputable section
namespace Erdos104.CurveDiagram
open Finset FunctionHeight CurveBank HeightFrame PencilCore GaugeLayer TauCeti
open scoped ComplexConjugate

/-- Any prescribed endpoint indexing of the selected distinct-site triples, which
may for example be inherited from the original marked circles. -/
abbrev Slots {V : Type*} (J : Finset (Finset V)) := ∀e : J, Fin 3 ≃ (e.val : Finset V)

noncomputable def enumerate {V : Type*} {J : Finset (Finset V)} (three : ∀e∈J,e.card=3) : Slots J :=
  fun e ↦ (Fintype.equivFinOfCardEq (by simpa using three e.val e.2)).symm

section Field
variable {F V : Type*} [Field F] [Algebra ℂ F] [Fintype V] [DecidableEq V]
    {x : V→Pt F} {J : Finset (Finset V)} {q : Finset V→Pt F}

/-- Endpoint order can be chosen before the pencil or the high-chord selection. -/
def diagram (P : Core x J q) (s : Slots J) : Diagram F V J where
  z i := (x i).1
  w i := (x i).2
  z_inj := P.zx
  w_inj := P.wx
  Z e := (q e.val).1
  W e := (q e.val).2
  site e a := (s e a).val
  site_inj e := Subtype.coe_injective.comp (s e).injective
  inc e a := P.hit e.val e.2 _ (s e a).2

theorem cap (P : Core x J q) (s : Slots J) : (diagram P s).PairCap 1 := by
  classical
  intro a b hne i j
  let good (e:J) := (diagram P s).site e a=i ∧ (diagram P s).site e b=j
  letI : DecidablePred good := fun _ ↦ Classical.propDecidable _
  have count : (∑ e, χ (good e)) = (univ.filter good).card := by
    simpa only [χ,Nat.cast_id] using (sum_boole (R:=ℕ) good univ)
  rw [count]; apply card_le_one.mpr
  intro e he f hf
  obtain ⟨hei,hej⟩ := (mem_filter.mp he).2
  obtain ⟨hfi,hfj⟩ := (mem_filter.mp hf).2
  by_contra eqv
  have forbid := P.linear e.2 f.2 (Subtype.coe_injective.ne eqv)
  have ii : i ∈ (e.val : Finset V) ∧ i∈(f.val : Finset V) := ⟨hei ▸ (s e a).2,hfi ▸ (s f a).2⟩
  have jj : j ∈ (e.val : Finset V) ∧ j∈(f.val : Finset V) := ⟨hej ▸ (s e b).2,hfj ▸ (s f b).2⟩
  exact hne ((diagram P s).site_inj e (hei.trans ((forbid ii jj).trans hej.symm)))
end Field

/-- Proper evaluation on one old regular subring; only the actual marked centers
must have ordinary values. Neither the new field nor its constants are evaluated. -/
structure Ordinary {F V : Type*} [Field F] (x : V→Pt F) (J : Finset (Finset V))
    (q : Finset V→Pt F) where
  eval : RationalSnapshot.Snapshot F ℂ
  point : V→ℂ
  center : J→ℂ
  point_inj : Function.Injective point
  center_inj : Function.Injective center
  z_at : ∀i, eval.Supports (x i).1 (point i)
  w_at : ∀i, eval.Supports (x i).2 (conj (point i))
  Z_at : ∀e:J, eval.Supports (q e.val).1 (center e)
  W_at : ∀e:J, eval.Supports (q e.val).2 (conj (center e))

section Ordinary
variable {F M V : Type*} [Field F] [Field M]
    {x : V→Pt F} {J : Finset (Finset V)} {q : Finset V→Pt F} (o : Ordinary x J q)

def Ordinary.map (j : F →+* M) : Ordinary (fun i ↦ (j (x i).1,j (x i).2)) J
    (fun e ↦ (j (q e).1,j (q e).2)) where
  eval := o.eval.map j
  point := o.point
  center := o.center
  point_inj := o.point_inj
  center_inj := o.center_inj
  z_at i := (o.z_at i).map j
  w_at i := (o.w_at i).map j
  Z_at e := (o.Z_at e).map j
  W_at e := (o.W_at e).map j

private lemma lift {s : RationalSnapshot.Snapshot F ℂ} {x a} (h : s.Supports x a) :
    ∃ t : s.ring, (t:F)=x ∧ s.ev t=a := by
  obtain ⟨m,hm⟩ := h; exact ⟨⟨x,m⟩,rfl,hm⟩

def Ordinary.snapshot [Algebra ℂ F] [Fintype V] [DecidableEq V] (P : Core x J q) (s : Slots J) :
    (diagram P s).Snapshot where
  ring := o.eval.ring
  ev := o.eval.ev
  p := o.point
  q := o.center
  p_inj := o.point_inj
  q_inj := o.center_inj
  z_at i := lift (o.z_at i)
  w_at i := lift (o.w_at i)
  Z_at e := lift (o.Z_at e)
  W_at e := lift (o.W_at e)

end Ordinary

section Scale
variable {F V σ : Type} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [Fintype V]
    [DecidableEq V] [Fintype σ] {hF : IsFunctionField ℂ F} {τ : F} {x : V→Pt F} {J : Finset (Finset V)}
    {q : Finset V→Pt F} {y : σ→F} {W : σ→ℕ} {C : ℝ}

theorem high (P : Core x J q) (s : Slots J) (p : Controlled hF τ x J q y W C)
    {n d : ℕ} (hd : n^2 ≤ d*J.card) :
    let D := diagram P s
    ∃ H : Finset J, n^2 ≤ (d*⌈C⌉₊)*H.card ∧
      ∀ e∈H, ∃ a b, a≠b ∧ (p.raw:ℤ) < (Controlled.guard C:ℤ)*height hF (D.chord (D.site e a) (D.site e b)) := by
  classical
  obtain ⟨H,hs,hm,hz⟩ := p.high_mask hd
  refine ⟨H.subtype (·∈J),by rwa [card_subtype,filter_true_of_mem (fun _ he ↦ hs he)],?_⟩
  intro e he
  obtain ⟨i,hi,j,hj,hij,hz'⟩ := hz e.val (mem_subtype.mp he)
  let i' : e.val := ⟨i,hi⟩
  let j' : e.val := ⟨j,hj⟩
  refine ⟨(s e).symm i',(s e).symm j',(s e).symm.injective.ne (fun z ↦ hij (congrArg Subtype.val z)),?_⟩
  simpa only [diagram,Diagram.chord,Equiv.apply_symm_apply,i',j',HeightFrame.chord] using hz'
end Scale

/-- Exact marked, integral, properly specialized input to the gauge, plus a sparse
basis budget in the form used by the jet/contact construction. -/
structure Ready {F I E : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [Fintype I] [Fintype E] (hF : IsFunctionField ℂ F) (D : Diagram F I E) (d R H L : ℕ) where
  pos : 0 < H
  guard_pos : 0 < R
  raw_z : ∀i, height hF (D.z i) ≤ (H:ℤ)
  raw_w : ∀i, height hF (D.w i) ≤ (H:ℤ)
  raw_tau : height hF (algebraMap (RatFunc ℂ) F RatFunc.X) ≤ (H:ℤ)
  snap : D.Snapshot
  cap : D.PairCap 1
  marks : Finset E
  dense : (Fintype.card I)^2 ≤ d*marks.card
  high : ∀e∈marks, ∃a b, a≠b ∧ (H:ℤ) < (R:ℤ)*height hF (D.chord (D.site e a) (D.site e b))
  div : Divisor ℂ F
  effective : 0 ≤ div
  basis : Module.Basis (Fin (Module.finrank (RatFunc ℂ) F)) (RatFunc ℂ) F
  ord_basis : ∀v i, -div v ≤ v.ord (basis i)
  degree : Divisor.degree div ≤ ((L*H:ℕ):ℤ)
  genus_le : genus ℂ F ≤ L*H

/-- Complete handoff on literal `Sized.red.m.M` with inherited split coordinates. No
hidden change of field/index, rank assumption, or properness of valuation residues. -/
theorem fromSized {c0 E σ V : Type} [Field c0] [Field E] [Algebra ℂ E] [Fintype σ] [DecidableEq σ]
    [Fintype V] [DecidableEq V] {c : c0→+*ℂ} {v : σ→E} {L C}
    {x : V→Pt E} {T : Finset (Finset V)} {q : Finset V→Pt E}
    (p : Sized c v L x T q C) (o : Ordinary x T q) (s : Slots T) {d : ℕ}
    (hd : (Fintype.card V)^2 ≤ d*T.card) :
    Nonempty (Ready (isCurve p.red.m) (diagram p.red.core s) (d*⌈C⌉₊) (Controlled.guard C) p.red.data.raw L) := by
  let b := p.red.data
  obtain ⟨H,hm,hg⟩ := high p.red.core s b hd
  refine ⟨⟨b.raw_pos,b.guard_pos,fun i ↦ (b.raw_coords i).1,fun i ↦ (b.raw_coords i).2,?_,
    (o.map p.red.m.j).snapshot p.red.core s,cap p.red.core s,H,hm,hg,_,common_nonneg _ _ _,b.bank.b,
    b.bank.ord_basis _,?_,b.raw_genus p.width⟩⟩
  · rw [p.red.m.parameter]; exact b.raw_parameter
  · simpa only [Nat.cast_mul] using b.raw_degree p.width

end Erdos104.CurveDiagram
