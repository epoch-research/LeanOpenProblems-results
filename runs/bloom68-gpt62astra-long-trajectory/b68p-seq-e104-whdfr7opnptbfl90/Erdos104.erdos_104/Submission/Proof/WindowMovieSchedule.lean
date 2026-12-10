import Submission.Proof.WindowMovieSurface

/-! Physical subwindows retain the supplied parent catalog and the injective
complex base on the entire closed segment, not just the marked abscissas. -/
namespace Research104.WindowMovie
noncomputable section
open Finset MvPolynomial MesoPack VerticalCut VerticalCut.BaseData
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 900000
variable {T : Table} {D t : ℕ} {C : Chart T D} (F : BaseData C t) (G : F.Atlas)

theorem physical_model (j : F.Index G) : Irreducible (complexify j.1.val) ∧ Set.Infinite {x : ℂ | eval (xy x) j.1.val=0} ∧
    ∃ x y, eval (xy x) j.1.val=0 ∧ eval (point x y) (F.cuts j.1).fine.wall≠0 := by
  have inj : Function.Injective (F.basePoint G j) := fun a b h ↦ congrArg Prod.fst (((F.face_read G j a).symm.trans (congrArg (faces _) h)).trans (F.face_read G j b))
  have inf : ((F.basePoint G j) '' F.segment G j).Infinite := Set.Infinite.image inj.injOn ((Set.Ioo_infinite ((G j.1).order j.2)).mono Set.Ioo_subset_Icc_self)
  obtain ⟨s,hs,y,hy⟩ := F.window_fiber G j
  exact ⟨F.window_absolute G j,inf.mono (by rintro _ ⟨s,hs,rfl⟩; exact (F.base_regular G j hs).1),_,y,(F.base_regular G j hs).1,hy⟩

theorem base_cont (j : F.Index G) : Continuous (fun s : F.segment G j ↦ F.basePoint G j s.val) := by
  let g := (G j.1).sheet j.2
  have cv : Continuous (fun s : F.segment G j ↦ g.v s.val) := continuousOn_iff_continuous_domRestrict.mp (g.cont.mono ((G j.1).compactDomain j.2))
  have co (u : Fin 2) : Continuous (fun s : F.segment G j ↦ Arc.pos (F.axes j.1) (s.val,g.v s.val) u) := by
    change Continuous (fun s : F.segment G j ↦ ![s.val,g.v s.val] ((F.axes j.1).symm u)); generalize (F.axes j.1).symm u=k; fin_cases k
    · exact continuous_subtype_val
    · exact cv
  have id (s : F.segment G j) := (Complex.re_add_im (F.basePoint G j s.val)).symm
  simp_rw [funext id]; exact (Complex.continuous_ofReal.comp (co 0)).add ((Complex.continuous_ofReal.comp (co 1)).mul continuous_const)

structure Schedule (i : components F.q) (B W : ℕ) where
  Key : Type
  [fin : Fintype Key]
  P : Paths Key
  home : Key → (G i).groups
  segment : ∀ j,P.Dom j ⊆ F.segment G ⟨i,home j⟩
  base : ∀ j (s : P.Dom j),P.x j s=F.basePoint G ⟨i,home j⟩ s.val
  count : Fintype.card Key≤(G i).groups.card*B
  width : ∀ j,(P.marks j).card≤W
  assign : F.safe i → Key
  time : F.safe i → ℝ
  listed : ∀ z,time z∈P.marks (assign z)
  pin : ∀ z,T.w z.val 2∈(home (assign z)).val
  read : ∀ z,P.x (assign z) (P.atT (assign z) (time z))=C.x z.val
attribute [instance] Schedule.fin

theorem schedule (i : components F.q) {B W : ℕ} (wp : 0<W) (size : t≤B*W) : Nonempty (Schedule F G i B W) := by
  let V := G i
  let time (p : ℂ) := (faces (F.axes i) (C.vertical p)).1
  let M (j : V.groups) := j.val.image time
  have cap (j : V.groups) : (M j).card≤B*W := card_image_le.trans ((card_le_card (F.group_catalog G ⟨i,j⟩)).trans ((F.catalog_width _).trans size))
  let chunks (j : V.groups) := (chop (V.lo j) (V.hi j) (M j) (by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_image.mp h; exact V.interior j p hp) wp (cap j)).some
  let J := Σ j : V.groups,(chunks j).keys
  let l (j : J) := (chunks j.1).l j.2; let r (j : J) := (chunks j.1).r j.2
  let Dom (j : J) := Set.Icc (l j) (r j)
  have sub (j : J) : Dom j⊆F.segment G ⟨i,j.1⟩ := fun _ hs ↦ ⟨((chunks j.1).inside j.2).1.le.trans hs.1,hs.2.trans ((chunks j.1).inside j.2).2.2.le⟩
  let orig (u : Σ j,Dom j) : Σ k : F.Index G,F.segment G k := ⟨⟨i,u.1.1⟩,⟨u.2.val,sub _ u.2.property⟩⟩
  have inj : Function.Injective orig := by
    rintro ⟨⟨j,a⟩,s⟩ ⟨⟨k,b⟩,t⟩ eq
    have e : (⟨i,j⟩ : F.Index G)=⟨i,k⟩ := congrArg Sigma.fst eq
    obtain rfl : j=k := (Sigma.mk.inj_iff.mp e).2.eq
    have st : s.val=t.val := congrArg (fun z : Σ k : F.Index G,F.segment G k ↦ z.2.val) eq
    have ab : a=b := by
      by_contra ne; rcases (chunks j).sep a b ne with lt|lt
      · exact lt.not_ge ((show (chunks j).l b≤t.val from t.property.1).trans (st ▸ s.property.2))
      · exact lt.not_ge ((show (chunks j).l a ≤ s.val from s.property.1).trans (st.symm ▸ t.property.2))
    cases ab; cases Subtype.ext st; rfl
  let P : Paths J := {
    lo := l, hi := r, ord := fun j ↦ ((chunks j.1).inside j.2).2.1,
    x := fun j s ↦ F.basePoint G ⟨i,j.1⟩ s.val,
    cont := fun j ↦ (base_cont F G ⟨i,j.1⟩).comp (continuous_subtype_val.subtype_mk (fun s : Dom j ↦ sub j s.property)), inj := (F.base_inj G).comp inj,
    marks := fun j ↦ (chunks j.1).marks j.2, interior := fun j ↦ (chunks j.1).interior j.2 }
  have loc (z : F.safe i) : ∃ j : J,time (T.w z.val 2)∈P.marks j ∧ T.w z.val 2∈j.1.val ∧ F.basePoint G ⟨i,j.1⟩ (time (T.w z.val 2))=C.x z.val := by
    obtain ⟨k,hk,s,_,eq,_⟩ := F.locate G i z.property
    have rd := F.face_read G ⟨i,k⟩ s; rw [eq] at rd
    obtain ⟨a,ha⟩ := (chunks k).covers _ (mem_image_of_mem time hk); refine ⟨⟨k,a⟩,ha,hk,?_⟩; change F.basePoint G ⟨i,k⟩ _=_; rw [show time (T.w z.val 2)=s from congrArg Prod.fst rd]; exact eq
  choose j listed pin read using loc
  refine ⟨⟨J,P,Sigma.fst,sub,fun _ _ ↦ rfl,?_,fun k ↦ (chunks k.1).width k.2,j,fun z ↦ time (T.w z.val 2),listed,pin,?_⟩⟩
  · simp only [J,Fintype.card_sigma,Fintype.card_coe]; exact (sum_le_card_nsmul _ _ _ (fun k _ ↦ (chunks k).count)).trans_eq (by simp [V])
  · intro z; simpa only [P,Paths.atT,Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self (P.interior _ (listed z)))] using read z
end
end Research104.WindowMovie
