import Submission.Proof.WindowMovieBins
import Submission.Proof.WindowMovieSchedule
import Submission.Proof.WindowMovieNames

/-! Deliver the physical parcels on one component. Representatives are chosen
once per global rational-function name, not once per arc or per role. -/
namespace Research104.WindowMovie
noncomputable section
open Finset VerticalCut MesoPack FiberSweep MvPolynomial
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1000000
variable {T : Table} {D t W B : ℕ} {C : Chart T D} {F : BaseData C t} {G : F.Atlas} {i : components F.q}

theorem tickets_sub {A J : Type*} [Fintype A] [Fintype J] (P : Paths J) (H : A×A → Finset ℂ) (U : Finset A) (j : J) :
    P.tickets (fun u : U×U ↦ H (u.1.val,u.2.val)) j≤P.tickets H j := by
  let g (u : U×U) := (u.1.val,u.2.val); have ig : Function.Injective g := fun _ _ e ↦ Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  let v (e : A×A) := ((H e).filter fun x ↦ x∈Set.range (P.x j)).card
  change ∑ u,v (g u)≤∑ e,v e; rw [←sum_image ig.injOn]; exact sum_le_sum_of_subset (subset_univ _)

def safeSite (z : F.safe i) : T.sites := ⟨z.val,F.sub i (mem_filter.mp (mem_filter.mp z.property).1).1⟩

def cutFee (D d L : ℕ) := 2*d*(L+L*D)+D
def issueFee (d L : ℕ) := 4*d*(2*L+10)^3

structure Parcel (S : Schedule F G i B W) (H : Name C × Name C → Finset ℂ) (K : ℕ) where
  Key : Type
  [fin : Fintype Key]
  home : Key → (G i).groups
  part : Key → Finset ℂ
  apart : ∀ k l,k≠l → Disjoint (part k) (part l)
  placed : ∀ k z,z∈part k → z∈F.safe i ∧ T.w z 2∈(home k).val
  cap : ∀ k,(part k).card≤K*t^2
  mass : ((F.safe i).card:ℝ) ≤ (∑ k,((part k).card:ℝ))+((2*W*Fintype.card (Name C)*cutFee D (F.d i) (F.L i):ℕ)+
    4*(∑ j,(S.P.tickets H j:ℝ))/t+2*(F.safe i).card*Real.exp (-(K:ℝ))+4*Fintype.card S.Key)
  visits : (∑ k,((names C (part k)).card:ℝ))≤4*(Fintype.card S.Key*(Fintype.card (Name C)+1:ℝ)+3*(∑ j,(S.P.tickets H j:ℝ))/t+36*(issueFee (F.d i) (F.L i):ℕ)*t)
attribute [instance] Parcel.fin

theorem deliver (reg : C.regular) (S : Schedule F G i B W) (H : Name C × Name C → Finset ℂ)
    (hit : ∀ i j x, i≠j → (rep C i).Hit (rep C j) x → x∈H (i,j)) (K : ℕ) (tp : 0<t) (wt : W≤t) : Nonempty (Parcel S H K) := by
  let U := (univ : Finset (Name C)).filter (fun a ↦ containedOver i.val (F.cuts i).fine.wall (rep C a))
  let f (a : U) := rep C a.val
  let H' (e : U×U) := H (e.1.val,e.2.val)
  have model (j : S.Key) := physical_model F G ⟨i,S.home j⟩
  let repName (r : Fin 2) (z : F.safe i) := named C (safeSite z) r
  have use (r : Fin 2) (z : F.safe i) : repName r z∈U := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    have nz := C.definedAt z.val (safeSite z).property r
    exact transport_contained (comp_ir i.property) (model (S.assign z)).2.1 ((F.safe_hit reg i z.property).2.2.2 r)
      (fun h ↦ nz (by change (C.atG r z.val).den.eval _=0; simp [h])) (rep_spec C _).2.2 (rep_spec C (repName r z)).1.symm (rep_spec C _).2.1
  let lab (r : Fin 2) (z : F.safe i) : U := ⟨repName r z,use r z⟩
  have nameEq (r z) : name (f (lab r z))=name (C.atG r z.val) := (rep_spec C (repName r z)).1
  have proper (z : F.safe i) : lab 0 z≠lab 1 z := by
    intro e; have n := (nameEq 0 z).symm.trans ((congrArg (name ∘ f) e).trans (nameEq 1 z))
    have nz (r) : (C.atG r z.val).den≠0 := fun h ↦ C.definedAt _ (safeSite z).property r (by change (C.atG r z.val).den.eval _=0; simp [h])
    exact (reg.2.2 _ (safeSite z).property) ((RatFunc.mk_eq_mk (nz 0) (nz 1)).mp n)
  have oq (j) (s : S.P.Dom j) : eval (xy (S.P.x j s)) i.val=0 := by rw [S.base]; exact (F.base_regular G ⟨i,S.home j⟩ (S.segment j s.property)).1
  obtain ⟨R⟩ := make_reels (L := F.L i) S.P f H' i.val (F.cuts i).fine.wall (fun a b x ne ↦ hit _ _ x (fun e ↦ ne (Subtype.ext e)))
    (fun a ↦ (rep_spec C a.val).2.1) (fun a ↦ (rep_spec C a.val).2.2) (fun a b ne ↦ rep_dist C _ _ (fun e ↦ ne (Subtype.ext e)))
    (fun a ↦ (mem_filter.mp a.property).2) oq (totalDegree_finsetProd ..) (F.dpos i) (fun ⟨j⟩ ↦ model j)
  let ord (z : F.safe i) := C.y z.val
  have rd (r z) (nz : (f (lab r z)).den.eval (markBase S.P S.assign S.time z)≠0) : (f (lab r z)).val (markBase S.P S.assign S.time z)=ord z := by
    rw [show markBase S.P S.assign S.time z=C.x z.val from S.read z] at nz ⊢
    exact (agree (nameEq ..) nz (C.definedAt _ (safeSite z).property r)).trans (C.read _ (safeSite z).property r)
  have inj : Function.Injective fun z : F.safe i ↦ (markBase S.P S.assign S.time z,ord z) := by
    intro z w e; have ey : ord z=ord w := congrArg Prod.snd e; exact Subtype.ext (C.inj (safeSite z).property (safeSite w).property (Prod.ext ((S.read z).symm.trans ((congrArg Prod.fst e).trans (S.read w))) ey))
  have uniq (r z w) (e : lab r z=lab r w) (a : S.assign z=S.assign w) (tm : S.time z=S.time w) : z=w := by
    have bx : markBase S.P S.assign S.time z=markBase S.P S.assign S.time w := by dsimp only [markBase]; rw [a,tm]
    exact Subtype.ext (C.graph_inj r (safeSite z).property (safeSite w).property ((nameEq r z).symm.trans ((congrArg (name ∘ f) e).trans (nameEq r w))) ((S.read z).symm.trans (bx.trans (S.read w))))
  obtain ⟨Z⟩ := cut_component S.P S.assign S.time lab ord S.listed proper f R rd inj uniq tp S.width wt K
  let part (k) := (Z.part k).image Subtype.val
  have sz (k) : (part k).card=(Z.part k).card := card_image_of_injective _ Subtype.val_injective
  let val (a : U) := a.val.val
  have namesEq (k) : names C (part k)=(endsIn (lab 0) (lab 1) (Z.part k)).image val := by simp [names,part,endsIn,image_union,image_image,Function.comp_def,val,lab,repName,named,safeSite]
  have bill : (∑ j,(S.P.tickets H' j:ℝ))≤∑ j,(S.P.tickets H j:ℝ) := sum_le_sum (fun j _ ↦ by exact_mod_cast tickets_sub S.P H U j)
  have ca : Fintype.card U≤Fintype.card (Name C) := (Fintype.card_coe _).symm ▸ card_le_univ U
  refine ⟨⟨Z.Key,fun k ↦ S.home (Z.home k),part,?_,?_,fun k ↦ (sz k).symm ▸ Z.cap k,?_,?_⟩⟩
  · intro k l ne; apply disjoint_left.mpr; intro z h h'; obtain ⟨u,hu,rfl⟩ := mem_image.mp h; obtain ⟨v,hv,e⟩ := mem_image.mp h'; exact disjoint_left.mp (Z.disj k l ne) hu ((Subtype.ext e : v=u) ▸ hv)
  · intro k z hz; obtain ⟨u,hu,rfl⟩ := mem_image.mp hz; exact ⟨u.property,Z.parent k u hu ▸ S.pin u⟩
  · simp only [sz]; have h := Z.mass; simp only [Fintype.card_coe] at h
    apply h.trans; unfold cutFee; gcongr; exact card_le_univ U
  · have le := sum_le_sum (s := univ) (fun k _ ↦ (Nat.cast_le (α := ℝ)).mpr (card_image_le (f := val) (s := endsIn (lab 0) (lab 1) (Z.part k))))
    simp only [←namesEq] at le; apply le.trans (Z.visits.trans ?_); unfold issueFee; gcongr
end
end Research104.WindowMovie
