import Submission.Proof.WindowMovieMonic
import Submission.Proof.WindowMovieSample
import Submission.Proof.WindowMovieChop

/-! One shared signed perturbation for a whole component, not a separate
perturbation per arc. All projected issue fibers are charged on disjoint
actual base segments. -/
namespace Research104.WindowMovie
noncomputable section
open Finset Set MvPolynomial FiberSweep FiberSweep.Polar
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000
variable {A J : Type*} [Fintype A] [Fintype J]

abbrev Paths.Dom (P : Paths J) (j : J) := Set.Icc (P.lo j) (P.hi j)
abbrev Paths.atT (P : Paths J) (j : J) := projIcc _ _ (P.ord j).le

def Paths.tickets (P : Paths J) (H : A×A → Finset ℂ) (j : J) :=
  ∑ u, ((H u).filter fun x ↦ x∈Set.range (P.x j)).card

/-- Output interface from the shared surface. `same` is bidirectional and
holds also at contacts that are not measured marks. -/
structure Film (P : Paths J) (act : J → Finset A) (f : A → Graph) (H : A×A → Finset ℂ) (budget : ℕ) where
  strip : (j : J) → Strip (act j)
  times : ∀ j,(strip j).marks=P.marks j
  same : ∀ j,∀ u : P.Dom j,∀ g h : act j,
    (strip j).y g u.val=(strip j).y h u.val ↔ (f g.val).val (P.x j u)=(f h.val).val (P.x j u)
  pairs : ∀ j,(strip j).pairs≤P.tickets H j
  issues : (∑ j,(strip j).issues)≤budget

private theorem uniform_box {S G : Type*} [TopologicalSpace S] [CompactSpace S] [Fintype G]
    (b : S → ℝ×ℝ) (cb : Continuous b) (y : G → S → ℝ×ℝ) (cy : ∀ g,Continuous (y g))
    (p : P4) {h : ℕ} (hp : p.totalDegree≤h) {a : ℝ} (ha : a≠0) : ∃ R, ∀ s i j, ∀ u∈Set.Icc (y i s).1 (y j s).1, ∀ v,
    eval (frame (b s) u v) (force p h a)=0 → v∈Set.Icc (-R) R := by
  choose B hB using fun i : G ↦ isCompact_univ.bddAbove_image ((cy i).fst.abs.continuousOn)
  let U := (insert (0:ℝ) (Finset.univ.image B)).max' (insert_nonempty ..)
  have ub (i : G) (s : S) : |(y i s).1|≤U := (hB i ⟨s,Set.mem_univ _,rfl⟩).trans (le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  let K := S × Set.Icc (-U) U
  obtain ⟨R,ok⟩ := height_bound (fun k : K ↦ (b k.1).1) (fun k : K ↦ (b k.1).2) (fun k : K ↦ k.2.val)
    (cb.fst.comp continuous_fst) (cb.snd.comp continuous_fst) (continuous_subtype_val.comp continuous_snd) p hp ha
  exact ⟨R,fun s i j u hu ↦ ok (s,⟨u,(abs_le.mp (ub i s)).1.trans hu.1,hu.2.trans (abs_le.mp (ub j s)).2⟩)⟩

theorem signed_film (P : Paths J) (act : J → Finset A) (f : A → Graph) (H : A×A → Finset ℂ)
    (hit : ∀ i j x, i≠j → (f i).Hit (f j) x → x∈H (i,j))
    (b : ℂ → ℝ×ℝ) (cb : Continuous b) (bi : Function.Injective b) (raw : A → ℂ → ℝ×ℝ)
    (cy : ∀ j (g : act j), Continuous ((raw g.val) ∘ P.x j))
    (den : ∀ j (g : act j) (s : P.Dom j),(f g.val).den.eval (P.x j s)≠0)
    (rawEq : ∀ i j x,raw i x=raw j x ↔ (f i).val x=(f j).val x)
    (ε : ℝ) (ep : 0<ε)
    (noFalse : ∀ j (i k : act j) (s : P.Dom j), ∀ a∈Set.Ioo 0 ε, ∀ c∈Set.Ioo 0 ε,
      let u := raw i.val (P.x j s); let v := raw k.val (P.x j s); (u.1,u.2+a)=(v.1,v.2+c) → u=v)
    (p q : P4) {d L : ℕ} (dp : 0<d) (dq : q.totalDegree≤d) (mq : coeff (Finsupp.single 1 d) q≠0) (lp : p.totalDegree≤L)
    (onq : ∀ j (s : P.Dom j) u v, eval (frame (b (P.x j s)) u v) q=0)
    (k : A → ℕ) (kp : ∀ i,0<k i)
    (good : ∀ j (i : act j) (s : P.Dom j), let v := raw i.val (P.x j s); let z := frame (b (P.x j s)) v.1 v.2;
      (∀ h<k i.val,(profile z p).coeff h=0) ∧ 0<(profile z p).coeff (k i.val)) :
    Nonempty (Film P act f H (4*d*(2*L+10)^3)) := by
  let I := Σ j,act j
  let B (j) := b ∘ P.x j
  let Y (i : I) := (raw i.2.val) ∘ P.x i.1
  let Z (i : I) (s : P.Dom i.1) := frame (B i.1 s) (Y i s).1 (Y i s).2
  have cz (i : I) : Continuous (Z i) := continuous_frame.comp ((cb.comp (P.cont _)).prodMk ((cy ..).fst.prodMk (cy ..).snd))
  let avoid := ((univ : Finset (A×A)).biUnion H).image b ∪ univ.biUnion (fun j ↦ (P.marks j).image (B j ∘ P.atT j))
  let (i : I) : Nonempty (P.Dom i.1) := ⟨⟨_,left_mem_Icc.mpr (P.ord i.1).le⟩⟩
  obtain ⟨F,δ,_,sh,⟨E,bill,Eeq⟩,safe,quart,⟨am,c,ampos,forc⟩⟩ := shared_surface (fun i : I ↦ P.Dom i.1) Z cz p q dp dq mq lp (fun i ↦ k i.2) (fun i ↦ kp _) (fun i s ↦ (good i.1 i.2 s).1) (fun i s ↦ (good i.1 i.2 s).2) ep 0 0 avoid
  let sheet (i : I) := (sh i).some
  let loc (i : I) (s : P.Dom i.1) := ((Y i s).1,(Y i s).2+(sheet i).r s)
  let val (j) (g : act j) := loc ⟨j,g⟩ ∘ P.atT j
  let base (j) := B j ∘ P.atT j
  have cont (i : I) : Continuous (loc i) := (cy ..).fst.prodMk ((cy ..).snd.add (sheet i).continuous)
  have shiftEq (i : I) (s) : shift (Z i s) ((sheet i).r s)=frame (B i.1 s) (loc i s).1 (loc i s).2 := by
    funext a; fin_cases a <;> rfl
  have root (i : I) (s) : eval (frame (B i.1 s) (loc i s).1 (loc i s).2) F=0 := by
    have e := (sheet i).root s; rw [profile_val,shiftEq,map_add,eval_C] at e; linarith
  have pos (i : I) (s) : 0<eval (frame (B i.1 s) (loc i s).1 (loc i s).2) (pderiv 3 F) := by
    have e := (sheet i).simple s; rw [profile_der,shiftEq] at e; simpa only [map_add,pderiv_C,add_zero] using e
  have same (j) (s : P.Dom j) (i h : act j) : loc ⟨j,i⟩ s=loc ⟨j,h⟩ s ↔ (f i.val).val (P.x j s)=(f h.val).val (P.x j s) := by
    constructor
    · intro eq; exact (rawEq ..).mp (noFalse j i h s _ ((sheet ⟨j,i⟩).small s) _ ((sheet ⟨j,h⟩).small s) eq)
    · intro eq; have e := (rawEq ..).mpr eq
      have ey : Y ⟨j,i⟩ s=Y ⟨j,h⟩ s := e
      have er := (sheet ⟨j,i⟩).same (sheet ⟨j,h⟩) s s (by simp only [Z,ey])
      simp only [loc,ey,er]
  have inj : Function.Injective (fun u : Σ j,P.Dom j ↦ B u.1 u.2) := fun _ _ e ↦ P.inj (bi e)
  have ij (j) : Function.Injective (B j) := fun _ _ e ↦ Sigma.mk.inj_iff.mp (inj (show B j _=B j _ from e)) |>.2.eq
  let lev := avoid ∪ E.image (fun x ↦ (x 0,x 1))
  let ev (j) := (((lev.preimage (B j) (ij j).injOn).image Subtype.val).filter fun s ↦ s∈Set.Ioo (P.lo j) (P.hi j))
  have evI (j s) (hs : s∈Set.Ioo (P.lo j) (P.hi j)) : s∈ev j ↔ base j s∈lev := by
    let t : P.Dom j := ⟨s,Ioo_subset_Icc_self hs⟩
    change _ ↔ B j (P.atT j s) ∈ lev; rw [show P.atT j s=t from projIcc_of_mem _ _]
    simp only [ev,mem_filter,Finset.mem_image,Finset.mem_preimage,hs,and_true]; exact ⟨fun ⟨u,hu,e⟩ ↦ (show u=t from Subtype.ext e) ▸ hu,fun h ↦ ⟨t,h,rfl⟩⟩
  have mark (j z) (hz : z∈P.marks j) : base j z∈avoid := mem_union_right _ (mem_biUnion.mpr ⟨j,Finset.mem_univ _,mem_image_of_mem _ hz⟩)
  have collision (j z) (i h : act j) (ne : i≠h) (e : val j i z=val j h z) : P.x j (P.atT j z)∈H (i.val,h.val) :=
    hit _ _ _ (fun eq ↦ ne (Subtype.ext eq)) ⟨den j i (P.atT j z),den j h (P.atT j z),(same ..).mp e⟩
  have distinct (j z) (out : base j z∉avoid) : Function.Injective (val j · z) := by
    intro i h eq; by_contra ne; exact out (mem_union_left _ (mem_image_of_mem b (mem_biUnion.mpr ⟨_,Finset.mem_univ _,collision j z i h ne eq⟩)))
  have degree : (p+C c).totalDegree≤2*L := (totalDegree_add ..).trans (by simp; omega)
  choose R bound using fun j ↦ uniform_box (B j) (cb.comp (P.cont j)) (fun g : act j ↦ loc ⟨j,g⟩) (fun g ↦ cont ⟨j,g⟩) (p+C c) degree ampos.ne'
  let strip (j) : Strip (act j) := {
    lo := P.lo j, hi := P.hi j, ord := P.ord j, base := base j, y := val j, cb := (cb.comp (P.cont j)).comp continuous_projIcc,
    cy := fun g ↦ (cont ⟨j,g⟩).comp continuous_projIcc, F := F, l := 0, r := 0, R := R j, pool := E, marks := P.marks j, events := ev j,
    within := fun _ h ↦ (mem_filter.mp h).2, mark_event := fun z hz ↦ (evI j z (P.interior j hz)).mpr (mem_union_left _ (mark j z hz)),
    distinct := fun z hz nz ↦ distinct j z fun e ↦ nz ((evI j z hz).mpr (mem_union_left _ e)),
    rt := fun z _ i ↦ root ⟨j,i⟩ (P.atT j z), pos := fun z _ i ↦ pos ⟨j,i⟩ (P.atT j z),
    cover := fun z _ u v e ↦ (Eeq _).mpr ⟨onq ..,e⟩, quart := fun _ _ _ _ ↦ quart _ (onq ..),
    box := fun z _ i h u eq v ↦ forc ▸ bound j (P.atT j z) i h u eq v,
    seam := by
      rintro z hz ⟨u,v,issue⟩
      have hE := (Eeq _).mpr (And.intro (onq j (P.atT j z) u v) issue)
      have out : base j z∉avoid := fun h ↦ safe _ h issue
      exact ⟨(evI j z hz).mpr (mem_union_right _ (mem_image_of_mem _ hE)),fun h ↦ out (mark j z h),distinct j z out⟩ }
  refine ⟨⟨strip,fun _ ↦ rfl,fun j s i h ↦ by simpa only [strip,val,Function.comp_apply,Paths.atT,projIcc_val] using same j s i h,?_,?_⟩⟩
  · intro j
    let src := (ev j).sigma fun z ↦ pairSet (val j · z)
    let dst := univ.sigma (fun u : A×A ↦ (H u).filter fun x ↦ x∈Set.range (P.x j))
    have cnt : src.card≤dst.card := by
      apply card_le_card_of_injOn (fun z : Σ _ : ℝ, act j×act j ↦ (⟨(z.2.1.val,z.2.2.val),P.x j (P.atT j z.1)⟩ : Σ _ : A×A,ℂ))
      · rintro ⟨z,i,h⟩ hz; have e := (mem_sigma.mp hz).2; simp only [pairSet,mem_filter,Finset.mem_univ,true_and] at e; exact mem_sigma.mpr ⟨Finset.mem_univ _,mem_filter.mpr ⟨collision j z i h e.1 e.2,_,rfl⟩⟩
      · rintro ⟨z,i,h⟩ hz ⟨s,k,l⟩ hs eq
        have ex := congrArg (fun t : Σ _ : A×A,ℂ ↦ t.2) eq; have n := congrArg Sigma.fst eq
        have et := ij j (congrArg b ex); have zmem := (mem_filter.mp (mem_sigma.mp hz).1).2; have smem := (mem_filter.mp (mem_sigma.mp hs).1).2
        have e : z=s := by simpa only [Paths.atT,projIcc_of_mem _ (Ioo_subset_Icc_self zmem),projIcc_of_mem _ (Ioo_subset_Icc_self smem)] using congrArg Subtype.val et
        cases e; exact congrArg (Sigma.mk z) (Prod.ext (Subtype.ext (congrArg Prod.fst n)) (Subtype.ext (congrArg Prod.snd n)))
    simpa only [src,dst,card_sigma,Strip.pairs,strip,Paths.tickets] using cnt
  · let src := univ.sigma fun j ↦ (ev j).sigma (fun z ↦ E.filter fun x ↦ (x 0,x 1)=base j z)
    have cnt : src.card≤E.card := by
      apply card_le_card_of_injOn (fun u : Σ _ : J, Σ _ : ℝ,Point ↦ u.2.2)
      · exact fun _ h ↦ (mem_filter.mp (mem_sigma.mp (mem_sigma.mp h).2).2).1
      · rintro ⟨i,s,x⟩ hs ⟨j,t,y⟩ ht eq; change x=y at eq; subst y
        have sh := mem_sigma.mp (mem_sigma.mp hs).2; have th := mem_sigma.mp (mem_sigma.mp ht).2
        have same : (⟨i,P.atT i s⟩ : Σ j,P.Dom j)=⟨j,P.atT j t⟩ := inj ((mem_filter.mp sh.2).2.symm.trans (mem_filter.mp th.2).2)
        obtain rfl : i=j := congrArg Sigma.fst same
        have e := (Sigma.mk.inj_iff.mp same).2.eq
        have st : s=t := by simpa only [Paths.atT,projIcc_of_mem _ (Ioo_subset_Icc_self (mem_filter.mp sh.1).2),projIcc_of_mem _ (Ioo_subset_Icc_self (mem_filter.mp th.1).2)] using congrArg Subtype.val e
        cases st; rfl
    simpa only [src,card_sigma,Strip.issues,strip] using cnt.trans bill
end
end Research104.WindowMovie
