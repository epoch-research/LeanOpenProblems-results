import Submission.Proof.VerticalCutBranches
import Submission.Proof.VerticalCutGuards
import Submission.Proof.VerticalCutFiber

/-! A compact, pairwise disjoint monotone refinement of the coarse catalogs
for the movie. It uses ONLY base equations, physical C-pins and their cut;
there is no fine cut in the branch constructor. -/
namespace Research104.VerticalCut
noncomputable section
open MvPolynomial Finset Set MesoPack HamPartition
open scoped Classical
namespace BaseData
variable {T : Table} {D t : ℕ} {C : Chart T D} (F : BaseData C t)

abbrev Branches (i : components F.q) := Arc.Windows (F.axes i) i.val (F.guard i) (F.safePins i) (fun u ↦ faces (F.axes i) (C.vertical u))
abbrev Atlas := (i : components F.q) → F.Branches i

theorem atlas : Nonempty F.Atlas := ⟨fun i ↦ (Arc.windows _ _ _ (comp_ir i.property) _ _ (fun _ hu ↦ (mem_filter.mp hu).2)).some⟩

variable (G : F.Atlas)
abbrev Index := (i : components F.q) × (G i).groups
def seed (j : F.Index G) := ((G j.1).live j.2).choose
theorem seed_mem (j : F.Index G) : F.seed G j∈j.2.val := ((G j.1).live j.2).choose_spec

def addr (j : F.Index G) : F.Window := ⟨j.1,winAddr (code (F.cuts j.1).coarse.f (C.base (F.seed G j)))⟩
private theorem nonwall (i) {u} (hu : u∈F.safePins i) : eval (C.base u) (F.cuts i).coarse.wall≠0 := by
  have h := (mem_filter.mp hu).2.2.2; simp only [Arc.val,face_pos,guard,map_mul,mul_ne_zero_iff] at h; exact h.1

theorem class_code (j : F.Index G) {u} (hu : u∈j.2.val) : code (F.cuts j.1).coarse.f (C.base u)=code (F.cuts j.1).coarse.f (C.base (F.seed G j)) := by
  let i := j.1; let W := G i; let g := W.sheet j.2; let e := F.axes i
  let v (u : ℂ) := faces e (C.vertical u)
  have diff (k : Fin (F.cuts i).coarse.len) : ∀ s∈g.dom, Arc.val e ((F.cuts i).coarse.f k) (s,g.v s)≠0 := by
    intro s hs; have n := (g.sub s hs).2.2; apply (eval_wall_ne_zero (F.cuts i).coarse.f _).mp _ k
    exact (mul_ne_zero_iff.mp (by simpa only [Arc.val,guard,map_mul] using n)).1
  funext k; apply decide_eq_decide.mpr
  let f := (F.cuts i).coarse.f k; let h (s : ℝ) := Arc.val e f (s,g.v s)
  have cont : ContinuousOn h g.dom := (Arc.smooth e f).continuous.comp_continuousOn (continuous_id.continuousOn.prodMk g.cont)
  have nz := diff k
  have sign {a b : ℝ} (ha : a∈g.dom) (hb : b∈g.dom) (pa : 0<h a) : 0<h b := by
    by_contra! neg; obtain ⟨c,hc,eq⟩ := g.interval.isPreconnected.intermediate_value hb ha cont ⟨neg,pa.le⟩; exact nz _ hc eq
  have read {w} (hw : w∈j.2.val) : eval (C.base w) f=h (v w).1 := by
    have on : v w∈g.trace := W.follows j.2 w hw
    change _=eval (Arc.pos e ((v w).1,g.v (v w).1)) f; rw [on.2,Prod.mk.eta,face_pos]
  change (0<eval (C.base u) f)↔0<eval (C.base _) f; rw [read hu,read (F.seed_mem G j)]
  exact ⟨sign (W.follows _ _ hu).1 (W.follows _ _ (F.seed_mem G j)).1,sign (W.follows _ _ (F.seed_mem G j)).1 (W.follows _ _ hu).1⟩

theorem group_catalog (j : F.Index G) : j.2.val⊆F.catalog (F.addr G j) := by
  intro p hp; have mem := (G j.1).sub j.2 hp
  have h := in_pool (q := (F.cuts j.1).coarse) (mem_filter.mp mem).1 (F.nonwall j.1 mem)
  change p∈winPool _ _ _ (winAddr _) at h ⊢; rwa [F.class_code G j hp] at h

/-- Actual complex base of the window, not just its horizontal parameter. -/
def basePoint (j : F.Index G) (s : ℝ) : ℂ :=
  let a := Arc.pos (F.axes j.1) (s,((G j.1).sheet j.2).v s); ⟨a 0,a 1⟩
abbrev segment (j : F.Index G) := Icc ((G j.1).lo j.2) ((G j.1).hi j.2)
theorem face_read (j : F.Index G) (s : ℝ) : faces (F.axes j.1) (F.basePoint G j s)=(s,((G j.1).sheet j.2).v s) := by
  apply Arc.pos_inj (F.axes j.1); rw [face_pos]; funext k; fin_cases k <;> rfl

theorem base_regular (j : F.Index G) {s} (h : s∈F.segment G j) :
    eval (xy (F.basePoint G j s)) j.1.val=0 ∧ eval (xy (F.basePoint G j s)) (F.polar j.1)≠0 ∧ eval (xy (F.basePoint G j s)) (F.guard j.1)≠0 := by
  have on := ((G j.1).sheet j.2).sub s ((G j.1).compactDomain j.2 h)
  rw [←F.face_read G j s] at on
  simpa only [Arc.locus,Set.mem_ofPred_eq,Arc.val,face_pos,polar] using on

theorem base_inj : Function.Injective (fun u : (j : F.Index G) × F.segment G j ↦ F.basePoint G u.1 u.2.val) := by
  rintro ⟨⟨i,j⟩,a⟩ ⟨⟨l,k⟩,b⟩ eq
  have hit := F.base_regular G ⟨l,k⟩ b.property
  by_cases il : i=l
  · subst l
    have same := congrArg (faces (F.axes i)) eq
    change faces (F.axes i) (F.basePoint G ⟨i,j⟩ a.val)=faces (F.axes i) (F.basePoint G ⟨i,k⟩ b.val) at same
    rw [F.face_read G ⟨i,j⟩,F.face_read G ⟨i,k⟩] at same
    obtain rfl : j=k := by
      by_contra ne; apply Set.disjoint_left.mp ((G i).apart j k ne) (show (a.val,((G i).sheet j).v a.val)∈_ from ⟨(G i).compactDomain j a.property,rfl⟩)
      exact same ▸ (show (b.val,((G i).sheet k).v b.val)∈((G i).sheet k).trace from ⟨(G i).compactDomain k b.property,rfl⟩)
    have h : a=b := Subtype.ext (congrArg Prod.fst same); cases h; rfl
  · have other := (F.base_regular G ⟨i,j⟩ a.property).2.2
    rw [guard,map_mul] at other; have nz := (mul_ne_zero_iff.mp other).2
    unfold BaseData.other at nz; rw [map_prod] at nz
    change F.basePoint G ⟨i,j⟩ a.val=F.basePoint G ⟨l,k⟩ b.val at eq
    exact (prod_ne_zero_iff.mp nz l (mem_erase.mpr ⟨Ne.symm il,mem_univ _⟩) (eq.symm ▸ hit.1)).elim

theorem window_fiber (j : F.Index G) : ∃ s∈F.segment G j, ∃ y : ℂ, eval (point (F.basePoint G j s) y) (F.cuts j.1).fine.wall≠0 := by
  let S := (F.basePoint G j) '' F.segment G j
  have inj : Function.Injective (F.basePoint G j) := fun a b h ↦ congrArg Prod.fst (((F.face_read G j a).symm.trans (congrArg (faces _) h)).trans (F.face_read G j b))
  have inf : S.Infinite := Set.Infinite.image inj.injOn ((Set.Ioo_infinite ((G j.1).order j.2)).mono Ioo_subset_Icc_self)
  obtain ⟨_,⟨s,hs,rfl⟩,y,hy⟩ := fiber_witness j.1.val (comp_ir j.1.property) _ (F.cuts j.1).properCylinder inf (fun _ ⟨s,hs,e⟩ ↦ e ▸ (F.base_regular G j hs).1)
  exact ⟨s,hs,y,hy⟩

/-- The sweep input consists of actual finite, NONPOLE meetings on the
relative wall. The stronger semantic condition is available for both labels. -/
theorem safe_hit (reg : C.regular) (i) {z} (hz : z∈F.safe i) :
    (C.atG 0 z).Distinct (C.atG 1 z) ∧ (C.atG 0 z).Hit (C.atG 1 z) (C.x z) ∧
    eval (C.coord z) (F.cuts i).fine.wall=0 ∧ ∀ j,containedOver i.val (F.cuts i).fine.wall (C.atG j z) := by
  have req := mem_filter.mp (mem_filter.mp hz).1
  have hs := F.sub i req.1; have q := F.onCurve i _ (F.assigned i z req.1)
  have v := req.2.2 0 (C.x z) q (C.definedAt _ hs 0)
  change eval (point (C.x z) ((C.atG 0 z).val (C.x z))) _=0 at v
  have rd (j : Fin 2) : (C.atG j z).val (C.x z)=C.y z := C.read _ hs j
  rw [rd 0] at v
  exact ⟨reg.2.2 _ hs,⟨C.definedAt _ hs 0,C.definedAt _ hs 1,(rd 0).trans (rd 1).symm⟩,v,req.2.2⟩

/-- Recover a surviving physical site's actual abscissa in the interior
of its window, and both containment statements at every base nonpole. -/
theorem locate (i) {z} (hz : z∈F.safe i) : ∃ k : (G i).groups, T.w z 2∈k.val ∧ ∃ s∈Ioo ((G i).lo k) ((G i).hi k),
    F.basePoint G ⟨i,k⟩ s=C.x z ∧ ∀ j, containedOver i.val (F.cuts i).fine.wall (C.atG j z) := by
  obtain ⟨req,pin⟩ := mem_filter.mp hz; obtain ⟨k,mem⟩ := (G i).covers _ pin
  let u := faces (F.axes i) (C.x z)
  have h : u∈((G i).sheet k).trace := (G i).follows k _ mem
  refine ⟨k,mem,u.1,(G i).interior k _ mem,?_,(mem_filter.mp req).2.2⟩
  have eq := F.face_read G ⟨i,k⟩ u.1; rw [h.2] at eq
  have pt := congrArg (Arc.pos (F.axes i)) eq
  have r : xy (F.basePoint G ⟨i,k⟩ u.1)=xy (C.x z) := by simpa only [Prod.mk.eta,u,face_pos] using pt
  exact Complex.ext (congrFun r 0) (congrFun r 1)

theorem totals {s : ℕ} (sp : 0<s) (deg : F.q.totalDegree≤16*s) (cost : F.Costs s) :
    Fintype.card (F.Index G) ≤ 12*(bOne+608)*s^2 ∧
    (∑ i,(F.req i).card) ≤ (∑ i,(F.safe i).card)+ T.pins.card*(1024*s^2) := by
  have sd := F.sum_d.trans deg
  have low (i) : F.d i≤16*s := (single_le_sum (f := F.d) (fun j _ ↦ Nat.zero_le _) (mem_univ i)).trans sd
  have per (i) : (G i).groups.card ≤ 12*(F.d i*(F.a i+1)+(38*s)*F.d i) := by
    have d := F.guard_deg i; apply (G i).count.trans; rw [Nat.mul_assoc 12]; apply Nat.mul_le_mul_left 12
    rw [mul_comm (38*s),←Nat.mul_add]; apply Nat.mul_le_mul_left
    have hi : i.val.totalDegree≤16*s := low i; omega
  have d := sum_le_sum (s := univ) (fun i _ ↦ per i); simp only [←mul_sum,sum_add_distrib] at d
  constructor
  · rw [Fintype.card_sigma]; simp only [Fintype.card_coe]; nlinarith only [d,Nat.mul_le_mul_left 12 cost.coarse,Nat.mul_le_mul_left (12*(38*s)) sd]
  · have per' (i) : (F.req i).card ≤ (F.safe i).card + T.pins.card*((64*s)*F.d i) := by
      apply (F.safe_loss i).trans; apply Nat.add_le_add_left; apply Nat.mul_le_mul_left; have := Nat.mul_le_mul_left (2*F.d i) (Nat.add_le_add (low i) deg); nlinarith only [this]
    have z := sum_le_sum (s := univ) (fun i _ ↦ per' i); simp only [sum_add_distrib,←mul_sum] at z
    exact z.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left (64*s) sd).trans_eq (by ring))) _)
end BaseData
end
end Research104.VerticalCut
