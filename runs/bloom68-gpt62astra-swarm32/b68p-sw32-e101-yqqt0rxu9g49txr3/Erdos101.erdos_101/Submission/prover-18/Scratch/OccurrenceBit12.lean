import Submission.Scratch.OccurrenceNames12

/-! # One fresh bit per true line class, sampled after the limit
In a fiber of coinciding (slope,intercept) retain a class only if it alone has bit 1.
A whole four-row has strictly positive conditional survival probability when its four
coefficients are distinct and each geometric fiber is finite. No second moment is needed.
The stored occurrence colors, NOT the arbitrary iid seed indices, shift by grid translation.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped NNReal ENNReal
set_option synthInstance.maxSize 8192
namespace Erdos101.OccurrenceGrid
variable {M : ℝ≥0}
namespace Bit
abbrev Seeds := Occ → Bool
abbrev Screen (M : ℝ≥0) := Book M × Seeds

def coin : Measure Bool := uniformOn univ
instance : IsProbabilityMeasure coin := inferInstanceAs (IsProbabilityMeasure (uniformOn _))
def iid : Measure Seeds := Measure.infinitePi (fun _ : Occ => coin)
instance : IsProbabilityMeasure iid := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

def paint (X : Book M) (t : Seeds) : Screen M := by
  classical exact (X,fun a => if live X a.1 then t (parent X a) else false)

theorem measurable_paint : Measurable (uncurry (paint (M := M))) := by
  classical
  apply measurable_fst.prodMk (measurable_pi_lambda _ _); intro a
  have hm : Measurable fun p : Occ × Seeds => p.2 p.1 := measurable_from_prod_countable_right fun _ => measurable_pi_apply _
  exact Measurable.ite (measurable_fst (isClopen_live _).2.measurableSet)
    (hm.comp (((continuous_parent a).measurable.comp measurable_fst).prodMk measurable_snd)) measurable_const

theorem measurable_paintAt (X : Book M) : Measurable (paint X) := measurable_paint.comp measurable_prodMk_left

def law (μ : Measure (Book M)) : Measure (Screen M) := (μ.prod iid).map (uncurry paint)
instance {μ : Measure (Book M)} [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ) :=
  Measure.isProbabilityMeasure_map measurable_paint.aemeasurable

theorem fst_law (μ : Measure (Book M)) : MeasurePreserving Prod.fst (law μ) μ := by
  refine ⟨measurable_fst,?_⟩; rw [law,Measure.map_map measurable_fst measurable_paint]
  exact measurePreserving_fst.map_eq

def move (z : Cell) (Y : Screen M) : Screen M := (shift z Y.1, fun a => Y.2 (back z a))
@[simp] theorem move_zero (Y : Screen M) : move 0 Y = Y := by simp [move,back]
theorem move_add (z w : Cell) (Y : Screen M) : move z (move w Y) = move (z+w) Y := by simp [move,back,shift_add,add_assoc]
theorem continuous_move (z : Cell) : Continuous (move (M := M) z) :=
  ((continuous_shift z).comp continuous_fst).prodMk (by fun_prop)

/-- Pointwise equivariance of the conditional marking law, even for an empty or finite
active roster. The two restrictions of the infinite product are genuine injections. -/
theorem map_paint_move {X : Book M} (he : Equivalence (same X)) (z : Cell) :
    iid.map (move z ∘ paint X) = iid.map (paint (shift z X)) := by
  classical
  let J := {a // rep (shift z X) a}
  let re (t : J → Bool) : Screen M := (shift z X, fun a => if ha : live (shift z X) a.1 then
    t ⟨parent (shift z X) a, rep_parent (equiv_shift he z) ha⟩ else false)
  have hm : Measurable re := by
    apply measurable_const.prodMk (measurable_pi_lambda _ _); intro a
    by_cases ha : live (shift z X) a.1 <;> simp only [ha,↓reduceDIte] <;> fun_prop
  let dst : J → Occ := Subtype.val
  let src : J → Occ := fun i => oldName X z i
  have ds : Injective dst := Subtype.val_injective
  have ss : Injective src := Subtype.val_injective.comp (nameEquiv he z).injective
  have hre (j : J → Occ) (hj : Injective j) : iid.map (re ∘ (fun t i => t (j i))) = (Measure.infinitePi (fun _ : J => coin)).map re := by
    rw [←Measure.map_map hm (by fun_prop), iid,Measure.map_infinitePi_infinitePi_of_inj hj]
  have hs : move z ∘ paint X = re ∘ (fun t i => t (src i)) := by
    funext t; refine Prod.ext rfl ?_; funext a
    by_cases ha : live (shift z X) a.1
    · have h : live X (back z a).1 := ha
      simp only [comp_apply,move,paint,re,ha,h,↓reduceDIte,↓reduceIte,src,oldName_parent he z a ha]
    · have h : ¬live X (back z a).1 := ha
      simp [move,paint,re,ha,h]
  have hd : paint (shift z X) = re ∘ (fun t i => t (dst i)) := by
    funext t; refine Prod.ext rfl ?_; funext a; by_cases h : live (shift z X) a.1 <;> simp only [paint,re,dst,comp_apply,h,↓reduceDIte,↓reduceIte]
  rw [hs,hd,hre src ss,hre dst ds]

theorem preserving_move {μ : Measure (Book M)} [IsProbabilityMeasure μ] (he : ∀ᵐ X ∂μ, Equivalence (same X))
    (z : Cell) (hz : MeasurePreserving (shift z) μ μ) : MeasurePreserving (move z) (law μ) (law μ) := by
  have hm := (continuous_move (M := M) z).measurable
  refine ⟨hm,?_⟩; ext A hA
  have h := measurable_paint (M := M) hA
  rw [law,Measure.map_map hm measurable_paint,Measure.map_apply (hm.comp measurable_paint) hA,
    Measure.map_apply measurable_paint hA,Measure.prod_apply ((hm.comp measurable_paint) hA),Measure.prod_apply h]
  refine Eq.trans (lintegral_congr_ae ?_) (hz.lintegral_comp (measurable_measure_prodMk_left h))
  filter_upwards [he] with X hX
  have H := congrArg (fun ν : Measure (Screen M) => ν A) (map_paint_move hX z)
  rw [Measure.map_apply (hm.comp (measurable_paintAt _)) hA,Measure.map_apply (measurable_paintAt _) hA] at H
  exact H

/-- All rival occurrences of the same geometric line but a different true name must be off. -/
def picked (h : ℝ) (Y : Screen M) (a : Occ) : Prop :=
  live Y.1 a.1 ∧ Y.2 a = true ∧ ∀ b, live Y.1 b.1 → coeff h Y.1 b = coeff h Y.1 a → ¬same Y.1 b a → Y.2 b = false

def kept (h : ℝ) (Y : Screen M) (c : Cell) := live Y.1 c ∧ ∀ k : Fin 4, picked h Y (c,k)
def lineMask (h : ℝ) (Y : Screen M) (a : Occ) := rep Y.1 a ∧ picked h Y a

private theorem mforall {A I : Type*} [MeasurableSpace A] [Countable I] (P : I → A → Prop)
    (hm : ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∀ i, P i x} := by
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter hm

theorem measurableSet_picked (h : ℝ) (a : Occ) : MeasurableSet {Y : Screen M | picked h Y a} := by
  have hbit (b : Occ) (t : Bool) : MeasurableSet {Y : Screen M | Y.2 b = t} :=
    (show Measurable (fun Y : Screen M => Y.2 b) from (measurable_pi_apply b).comp measurable_snd) (measurableSet_singleton t)
  refine (measurable_fst (isClopen_live _).2.measurableSet).inter ((hbit _ _).inter (mforall _ ?_))
  intro b
  exact (measurable_fst (isClopen_live _).2.measurableSet).imp ((measurableSet_eq_fun
    ((continuous_coeff h b).measurable.comp measurable_fst) ((continuous_coeff h a).measurable.comp measurable_fst)).imp
    ((measurable_fst (isClopen_same b a).compl.2.measurableSet).imp (hbit _ _)))

theorem measurableSet_kept (h : ℝ) (c : Cell) : MeasurableSet {Y : Screen M | kept h Y c} := by
  apply (measurable_fst (isClopen_live _).2.measurableSet).inter
  exact mforall _ fun k => measurableSet_picked h (c,k)

theorem measurableSet_lineMask (h : ℝ) (a : Occ) : MeasurableSet {Y : Screen M | lineMask h Y a} :=
  (measurable_fst (isClopen_rep _).2.measurableSet).inter (measurableSet_picked h _)

theorem picked_move_iff (h : ℝ) (Y : Screen M) (z : Cell) (a : Occ) : picked h (move z Y) a ↔ picked h Y (back z a) := by
  change (_ ∧ _ ∧ ∀ b, live Y.1 (back z b).1 → coeff h (shift z Y.1) b = coeff h (shift z Y.1) a → _ → _) ↔ _
  simp only [coeff_shift,(rootLine_injective _).eq_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro H b; simpa only [back,neg_add_cancel_right,same,move,shift] using H (back (-z) b)
  · exact fun H b => H (back z b)

theorem kept_move_iff (h : ℝ) (Y : Screen M) (z c : Cell) : kept h (move z Y) c ↔ kept h Y (c+z) :=
  and_congr_right fun _ => forall_congr' fun k => picked_move_iff h Y z (c,k)

theorem simple {h : ℝ} {Y : Screen M} (he : Equivalence (same Y.1)) :
    InjOn (coeff h Y.1) {a | lineMask h Y a} := by
  intro a ha b hb hc
  by_contra! hne
  have hn : ¬same Y.1 a b := fun H => hne (eq_of_rep_of_same he ha.1 hb.1 H)
  have H := hb.2.2.2 a ha.1.1 hc hn
  exact Bool.noConfusion (ha.2.2.1.symm.trans H)

def finiteFibers (h : ℝ) (X : Book M) : Prop := ∀ l : Plane, {a | rep X a ∧ coeff h X a = l}.Finite

theorem cylinder_pos (J : Finset Occ) (color : Occ → Bool) :
    0 < iid {t | ∀ a ∈ J, t a = color a} := by
  change 0 < Measure.infinitePi _ ((J : Set Occ).pi (fun i => {color i}))
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have hcoin (b : Bool) : coin {b} = 1/2 := by rw [coin,uniformOn_univ]; simp
  simp_rw [hcoin,Finset.prod_const]
  exact (pow_ne_zero _ (ENNReal.div_pos_iff.mpr ⟨one_ne_zero,by norm_num⟩).ne').bot_lt

theorem positive_at {h : ℝ} {X : Book M} (he : Equivalence (same X))
    (hcoef : ∀ a b, live X a.1 → live X b.1 → same X a b → coeff h X a = coeff h X b)
    (hf : finiteFibers h X) {c : Cell} (hc : live X c) (hd : Injective (fun k : Fin 4 => coeff h X (c,k))) :
    0 < iid {t | kept h (paint X t) c} := by
  classical
  let r (k : Fin 4) := parent X (c,k)
  let L := ⋃ k : Fin 4, {a | rep X a ∧ coeff h X a = coeff h X (c,k)}
  have hfin : L.Finite := finite_iUnion fun _ => hf _
  let f (a : Occ) := decide (a ∈ range r)
  have hgeom (a : Occ) (ha : live X a.1) : coeff h X (parent X a) = coeff h X a :=
    (hcoef _ _ ha (live_parent he ha).1 (live_parent he ha).2).symm
  refine (cylinder_pos hfin.toFinset f).trans_le (measure_mono ?_)
  intro t ht; refine ⟨hc,?_⟩; intro k
  have hr : r k ∈ L := mem_iUnion.mpr ⟨k,rep_parent he (a := (c,k)) hc,hgeom (c,k) hc⟩
  have hk := ht _ (hfin.mem_toFinset.mpr hr)
  refine ⟨hc,?_,?_⟩
  · change (if live X c then t (r k) else false) = true
    simpa only [if_pos hc,hk,f,decide_eq_true_eq] using (show r k ∈ range r from ⟨k,rfl⟩)
  · intro b hb hbC hba
    have hbc : coeff h X b = coeff h X (c,k) := hbC
    have hl : parent X b ∈ L := mem_iUnion.mpr ⟨k,rep_parent he hb,(hgeom b hb).trans hbc⟩
    have ht' := ht _ (hfin.mem_toFinset.mpr hl)
    have hn : parent X b ∉ range r := by
      rintro ⟨j,hj⟩
      have H : same X (c,j) b := (parent_eq_parent_iff he (a := (c,j)) hc hb).mp hj
      have hjk : j = k := hd ((hcoef _ _ hc hb H).trans hbc)
      subst j; exact hba (he.symm H)
    change (if live X b.1 then t (parent X b) else false) = false
    change live X b.1 at hb
    rw [if_pos hb,ht']; exact decide_eq_false hn

/-- Positive probability of a *real retained row*, not just a nonempty simple line mask. -/
theorem positive_kept {h : ℝ} {μ : Measure (Book M)} [IsProbabilityMeasure μ] (c : Cell)
    (hl : 0 < μ {X | live X c})
    (H : ∀ᵐ X ∂μ, Equivalence (same X) ∧
      (∀ a b, live X a.1 → live X b.1 → same X a b → coeff h X a = coeff h X b) ∧
      finiteFibers h X ∧ (live X c → Injective (fun k : Fin 4 => coeff h X (c,k)))) :
    0 < law μ {Y | kept h Y c} := by
  have hm := measurableSet_kept (M := M) h c
  rw [law,Measure.map_apply measurable_paint hm,Measure.prod_apply (measurable_paint hm),
    lintegral_pos_iff_support (measurable_measure_prodMk_left (measurable_paint hm))]
  refine hl.trans_le (measure_mono_ae ?_)
  filter_upwards [H] with X hX hx
  exact (positive_at hX.1 hX.2.1 hX.2.2.1 hx (hX.2.2.2 hx)).ne'

/-- Output roster consists of exactly the named parents of ACTUALLY RETAINED rows. -/
def issued (h : ℝ) (Y : Screen M) (a : Occ) : Prop := ∃ c k, kept h Y c ∧ parent Y.1 (c,k) = a

theorem measurableSet_issued (h : ℝ) (a : Occ) : MeasurableSet {Y : Screen M | issued h Y a} := by
  simp only [issued,Set.ofPred_exists]; apply MeasurableSet.iUnion; intro c; apply MeasurableSet.iUnion; intro k
  exact (measurableSet_kept _ _).inter (measurableSet_eq_fun ((continuous_parent _).measurable.comp measurable_fst) measurable_const)

theorem issued_rep {h : ℝ} {Y : Screen M} (He : Equivalence (same Y.1)) {a : Occ} : issued h Y a → rep Y.1 a := by
  rintro ⟨c,k,hc,rfl⟩; exact rep_parent He (a := (c,k)) hc.1

theorem issued_simple {h : ℝ} {Y : Screen M} (he : Equivalence (same Y.1))
    (hg : ∀ a b, live Y.1 a.1 → live Y.1 b.1 → same Y.1 a b → coeff h Y.1 a = coeff h Y.1 b) :
    InjOn (coeff h Y.1) {a | issued h Y a} := by
  rintro a ⟨c,k,hc,rfl⟩ b ⟨e,j,hf,rfl⟩ hh
  by_contra hne
  have hn := (parent_eq_parent_iff he (a := (c,k)) (b := (e,j)) hc.1 hf.1).not.mp hne
  have x := live_parent he (a := (c,k)) hc.1
  have y := live_parent he (a := (e,j)) hf.1
  have h := (hf.2 j).2.2 (c,k) hc.1 ((hg _ _ hc.1 x.1 x.2).trans (hh.trans (hg _ _ hf.1 y.1 y.2).symm)) hn
  exact Bool.noConfusion ((hc.2 k).2.1.symm.trans h)

theorem issued_move_iff {h : ℝ} {Y : Screen M} (he : Equivalence (same Y.1)) (z : Cell) (a : Occ)
    (ha : rep (shift z Y.1) a) : issued h (move z Y) a ↔ issued h Y (oldName Y.1 z a) := by
  constructor
  · rintro ⟨c,k,hc,rfl⟩; exact ⟨c+z,k,(kept_move_iff h Y z c).mp hc,(oldName_parent he z (c,k) hc.1).symm⟩
  · rintro ⟨c,k,hc,hp⟩
    have hc' : kept h (move z Y) (c-z) := (kept_move_iff h Y z (c-z)).mpr (by simpa using hc)
    refine ⟨c-z,k,hc',?_⟩
    let b := parent (shift z Y.1) (c-z,k)
    have hb : rep (shift z Y.1) b := rep_parent (equiv_shift he z) (a := (c-z,k)) hc'.1
    have hold : oldName Y.1 z b = oldName Y.1 z a := by
      rw [show oldName Y.1 z b = _ from oldName_parent he z (c-z,k) hc'.1]
      simpa [back] using hp
    exact congrArg Subtype.val ((nameEquiv he z).injective (show nameEquiv he z ⟨b,hb⟩ = nameEquiv he z ⟨a,ha⟩ from Subtype.ext hold))

/-- True new-to-old line-name bijection; event names have the literal reindexing `c ↦ c+z`. -/
def issuedEquiv {h : ℝ} {Y : Screen M} (he : Equivalence (same Y.1)) (z : Cell) :
    {a // issued h (move z Y) a} ≃ {a // issued h Y a} where
  toFun a := ⟨oldName Y.1 z a,(issued_move_iff he z a (issued_rep (equiv_shift he z) a.prop)).mp a.prop⟩
  invFun b := let b' := (nameEquiv he z).symm ⟨b.val,issued_rep he b.prop⟩
    ⟨b'.val, (issued_move_iff he z b'.val b'.prop).mpr (by
      change issued h Y ((nameEquiv he z) b').val
      simpa [b'] using b.prop)⟩
  left_inv a := Subtype.ext (congrArg (fun i : {a // rep (shift z Y.1) a} => i.val) ((nameEquiv he z).symm_apply_apply ⟨a.val,issued_rep (equiv_shift he z) a.prop⟩))
  right_inv b := Subtype.ext (congrArg (fun i : {a // rep Y.1 a} => i.val) ((nameEquiv he z).apply_symm_apply ⟨b.val,issued_rep he b.prop⟩))

end Bit
end Erdos101.OccurrenceGrid
