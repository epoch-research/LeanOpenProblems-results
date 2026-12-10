import Submission.StablePattern

/-! # Euclidean pins on an actual cofinal robust pocket

Changing the origin and dividing by a true unit spoke preserves every actual primary
and reflected hit. The reflected-star upper bound counts original *indices*, even
when reflected values coincide, and a sampler's left/right order is arbitrary. -/

noncomputable section
namespace Erdos104.PinnedPocket
open Finset SnapshotCore CircleJacobian StablePocket

/-- A pinned complex coordinate. -/
def aff (p u x : ℂ) : ℂ := (x-p)/u

lemma aff_sub (p u x y : ℂ) : aff p u x-aff p u y=(x-y)/u := by unfold aff; ring
lemma aff_reflect (p u x y q : ℂ) : aff p u (x+y-q)=aff p u x+aff p u y-aff p u q := by unfold aff; ring
lemma aff_norm (p u : ℂ) (hu : ‖u‖=1) (x y : ℂ) : ‖aff p u x-aff p u y‖= ‖x-y‖ := by
  rw [aff_sub,norm_div,hu,div_one]
lemma unit_ne {u : ℂ} (h : ‖u‖=1) : u≠0 := by rintro rfl; norm_num at h
lemma aff_inj (p u : ℂ) (hu : ‖u‖=1) : Function.Injective (aff p u) := by
  intro x y h; apply sub_eq_zero.mp; rw [← norm_eq_zero,← aff_norm p u hu x y,h,sub_self,norm_zero]
lemma aff_inverse (p u : ℂ) (hu : ‖u‖=1) (w : ℂ) : aff p u (w*u+p)=w := by
  simp only [aff,add_sub_cancel_right,mul_div_cancel_right₀ _ (unit_ne hu)]

def point (p u : ℂ) (x : Pt ℝ) : Pt ℝ := ((aff p u (z x)).re,(aff p u (z x)).im)
@[simp] lemma point_z (p u : ℂ) (x : Pt ℝ) : z (point p u x) = aff p u (z x) := rfl
lemma z_inj : Function.Injective z := by
  rintro ⟨x,y⟩ ⟨v,w⟩ h; exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
lemma point_inj (p u : ℂ) (hu : ‖u‖=1) : Function.Injective (point p u) := by
  intro x y h; exact z_inj (aff_inj p u hu (congrArg z h))
lemma z_sub (x y : Pt ℝ) : z (x-y)=z x-z y := rfl
lemma z_neg (x : Pt ℝ) : z (-x)= -z x := rfl
lemma z_add (x y : Pt ℝ) : z (x+y)=z x+z y := rfl

lemma point_unit (p u : ℂ) (hu : ‖u‖=1) {x y : Pt ℝ} (hit : norm2 (x-y)=1) :
    norm2 (point p u x - point p u y)=1 := by
  rw [← unit_iff,point_z,point_z,aff_norm _ _ hu]; exact (unit_iff _ _).mpr hit

lemma unpin_opposite (p u : ℂ) (hu : ‖u‖=1) {x y o : Pt ℝ}
    (h : point p u x - point p u o = -(point p u y-point p u o)) : x-o= -(y-o) := by
  apply z_inj; have hh := congrArg z h
  simp only [z_sub,z_neg,point_z,aff_sub] at hh ⊢
  rw [← neg_div] at hh; exact (div_left_inj' (unit_ne hu)).mp hh

/-- A genuine pinned Cartesian snapshot retaining the literal `idx` function. -/
def snapshot {E I : Type*} (S : CircleJacobian.Snapshot E I) (p u : ℂ) (hu : ‖u‖=1) : CircleJacobian.Snapshot E I where
  x := fun c => proj (point p u (pts S.x c.1)) c.2
  o := point p u ∘ S.o
  idx := S.idx
  sites_inj := (point_inj p u hu).comp S.sites_inj
  centers_inj := (point_inj p u hu).comp S.centers_inj
  idx_inj := S.idx_inj
  hit := fun e j => point_unit p u hu (S.hit e j)
  notOpp := fun e j k h eq => S.notOpp e j k h (unpin_opposite p u hu eq)

@[simp] lemma snap_idx {E I : Type*} (S : CircleJacobian.Snapshot E I) (p u : ℂ) (hu : ‖u‖=1) :
    (snapshot S p u hu).idx = S.idx := rfl
@[simp] lemma snap_pt {E I : Type*} (S : CircleJacobian.Snapshot E I) (p u : ℂ) (hu : ‖u‖=1) (i : I) :
    z (pts (snapshot S p u hu).x i) = (z (pts S.x i)-p)/u := rfl
@[simp] lemma snap_o {E I : Type*} (S : CircleJacobian.Snapshot E I) (p u : ℂ) (hu : ‖u‖=1) (e : E) :
    z ((snapshot S p u hu).o e) = (z (S.o e)-p)/u := rfl

private lemma other_slots (j a b : Fin 3) (ja : j≠a) (jb : j≠b) (ab : a≠b) :
    (a=j+1 ∧ b=j+2) ∨ (a=j+2 ∧ b=j+1) := by
  revert j a b; decide

lemma other_center {E I : Type*} (s : Shot E I) (e : E) {i a b : I} (him : i∈s.sites e)
    (ham : a∈s.sites e) (hbm : b∈s.sites e) (hia : i≠a) (hib : i≠b) (hab : a≠b) :
    s.alt i e = s.p a+s.p b-s.o e := by
  obtain ⟨j,rfl⟩ := s.mem_sites.mp him; obtain ⟨v,rfl⟩ := s.mem_sites.mp ham; obtain ⟨w,rfl⟩ := s.mem_sites.mp hbm
  rcases other_slots j v w (fun h => hia (congrArg _ h)) (fun h => hib (congrArg _ h)) (fun h => hab (congrArg _ h)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [Shot.alt,Shot.at_slot,Shot.altAt]
  · simp only [Shot.alt,Shot.at_slot,Shot.altAt]; rw [add_comm]

/-- Scalar inputs to the three-pair sampler after a pin, on original center indices. -/
structure Sample {W : Type*} (T : Finset W) (i : ℂ) (q alt : W→ℂ) (B : ℕ) : Prop where
  inj : Set.InjOn q ↑T
  hit : ∀e∈T, ‖q e-i‖=1
  cap : ∀w:ℂ, w≠i → (T.filter (fun e => ‖w-alt e‖=1)).card ≤ B

theorem Sample.pin {W : Type*} {T : Finset W} {i : ℂ} {q s : W→ℂ} {B : ℕ}
    (h : Sample T i q s B) (p u : ℂ) (hu : ‖u‖=1) :
    Sample T (aff p u i) (aff p u ∘ q) (aff p u ∘ s) B := by
  refine ⟨fun x hx y hy eq => h.inj hx hy (aff_inj p u hu eq),fun e he => ?_,fun w hw => ?_⟩
  · rw [Function.comp_apply,aff_norm p u hu]; exact h.hit e he
  · have ww := aff_inverse p u hu w
    have hx : w*u+p≠i := by intro e; exact hw (ww.symm.trans (congrArg _ e))
    apply (le_of_eq (congrArg card (filter_congr (q:=fun e => ‖(w*u+p)-s e‖=1) ?_))).trans (h.cap _ hx)
    intro e _; simp only [Function.comp_apply,← aff_norm p u hu (w*u+p) (s e),ww]

/-- Reindexing the actual visible positions does not require injectivity of the
reflected-center *values*: only the native row map is injective. -/
theorem Sample.via {V W : Type*} {T : Finset W} {i : ℂ} {q s : W→ℂ} {B : ℕ} (h : Sample T i q s B)
    (U : Finset V) (w : V ↪ W) (hw : ∀e∈U,w e∈T) : Sample U i (q ∘ w) (s ∘ w) B := by
  refine ⟨fun e he f hf eq => w.injective (h.inj (hw _ he) (hw _ hf) eq),fun e he => h.hit _ (hw _ he),?_⟩
  intro x hx; exact (card_le_card_of_injOn w (fun e he => mem_filter.mpr ⟨hw _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩)
    w.injective.injOn).trans (h.cap x hx)

variable {E I : Type*} [Fintype I] [DecidableEq I] [Fintype E]
    {f : ℕ→Shot E I} {idx : E→Fin 3→I} {n J k : ℕ} (r : Run f idx n J k)

abbrev site (t : ℕ) (p u : ℂ) (i : r.sel.U) := aff p u (z ((f (r.cut t)).p i))
abbrev cen (t : ℕ) (p u : ℂ) (e : r.sel.O) := aff p u (z ((f (r.cut t)).o e))

/-- Pinned `q` and pinned reflected partner centers from the whole proper substar. -/
theorem sampler (t : ℕ) (i : r.sel.U) (T : Finset r.sel.O) (ht : T⊆(r.snap t).star i) (p u : ℂ) (hu : ‖u‖=1) :
    Sample T (site r t p u i) (cen r t p u) (fun e => aff p u (z ((f (r.cut t)).alt i e.1))) (n/(16*J*k)) := by
  obtain ⟨hq,hpu,hs⟩ := r.sampler t i T ht
  exact Sample.pin ⟨hq,hpu,hs⟩ p u hu

lemma local_mem (t : ℕ) {e : r.sel.O} {i : r.sel.U}
    (h : i∈MarkedPocket.slots r.sel.localSlot e) : (i:I)∈(f (r.cut t)).sites e := by
  obtain ⟨j,hj⟩ := MarkedPocket.mem_slots.mp h
  exact ((f (r.cut t)).mem_sites).mpr ⟨j,by rw [r.fixed t]; exact congrArg Subtype.val hj⟩

/-- An original sampled row, exactly with the designated owner and left/right order.
`alt` below is the literal pinned partner sum minus the pinned center. -/
structure Proper (i a b q s : ℂ) : Prop where
  ia : i≠a
  ib : i≠b
  ab : a≠b
  qi : ‖i-q‖=1
  qa : ‖a-q‖=1
  qb : ‖b-q‖=1
  reflect : s=a+b-q
  distinct : s≠q

theorem sampled {W : Type*} [Fintype W] (t : ℕ) (i : r.sel.U) (w : W ↪ r.sel.O) (a b : W → ↥r.sel.U)
    (own : ∀e, i∈MarkedPocket.slots r.sel.localSlot (w e))
    (pair : ∀e, (MarkedPocket.slots r.sel.localSlot (w e)).erase i={a e,b e}) (ab : ∀e,a e≠b e)
    (p u : ℂ) (hu : ‖u‖=1) : let P := site r t p u; let q := cen r t p u ∘ w;
      let s (e : W) := P (a e)+P (b e)-q e
      Sample univ (P i) q s (n/(16*J*k)) ∧ ∀e, Proper (P i) (P (a e)) (P (b e)) (q e) (s e) := by
  classical
  let Q := f (r.cut t)
  let T := univ.image w
  have ht : T ⊆ (r.snap t).star i := by
    rintro _ he; obtain ⟨e,_,rfl⟩ := mem_image.mp he
    rw [CircleJacobian.Snapshot.mem_star,r.snap_idx]; exact MarkedPocket.mem_slots.mp (own e)
  have obs (e : W) : i.val∈Q.sites (w e).val := local_mem r t (own e)
  have hh (e : W) : (a e≠i ∧ (a e).val∈Q.sites (w e).val) ∧ (b e≠i ∧ (b e).val∈Q.sites (w e).val) := by
    have ha := mem_erase.mp (show a e∈(MarkedPocket.slots r.sel.localSlot (w e)).erase i by rw [pair]; simp)
    have hb := mem_erase.mp (show b e∈(MarkedPocket.slots r.sel.localSlot (w e)).erase i by rw [pair]; simp)
    exact ⟨⟨ha.1,local_mem r t ha.2⟩,hb.1,local_mem r t hb.2⟩
  have hother (e : W) : Q.alt i (w e) = Q.p (a e)+Q.p (b e)-Q.o (w e) :=
    other_center Q _ (obs e) (hh e).1.2 (hh e).2.2 (fun h => (hh e).1.1 (Subtype.ext h.symm))
      (fun h => (hh e).2.1 (Subtype.ext h.symm)) (fun h => ab e (Subtype.ext h))
  have eq (e : W) : aff p u (z (Q.alt i (w e))) = site r t p u (a e)+site r t p u (b e)-cen r t p u (w e) := by
    rw [hother e,z_sub,z_add,aff_reflect]
  constructor
  · have h := (sampler r t i T ht p u hu).via univ w (fun e _ => mem_image_of_mem w (mem_univ e))
    exact ⟨h.inj,h.hit,fun x hx => (le_of_eq (congrArg card (filter_congr (fun e _ => by simp only [Function.comp_apply]; rw [← eq])))).trans (h.cap x hx)⟩
  · intro e
    have hi : Function.Injective (site r t p u) := (aff_inj p u hu).comp (z_inj.comp (Q.pi.comp Subtype.val_injective))
    have hunit (v : r.sel.U) (hm : v.val∈Q.sites (w e).val) : ‖site r t p u v-cen r t p u (w e)‖=1 :=
      (aff_norm p u hu _ _).trans ((unit_iff _ _).mpr (Q.unit_of_mem hm))
    have hg : Q.good (w e) := (mem_filter.mp (mem_filter.mp (r.clean t (w e).2)).1).2
    refine ⟨hi.ne (hh e).1.1.symm,hi.ne (hh e).2.1.symm,hi.ne (ab e),hunit _ (obs e),hunit _ (hh e).1.2,hunit _ (hh e).2.2,rfl,?_⟩
    dsimp only [Function.comp_apply]; rw [← eq]; exact (aff_inj p u hu).ne (z_inj.ne (Q.alt_ne hg _))

lemma pin_unit (t : ℕ) (e : r.sel.O) (j : Fin 3) :
    ‖z (pts (r.snap t).x ((r.snap t).idx e j))-z ((r.snap t).o e)‖=1 :=
  (unit_iff _ _).mpr ((r.snap t).hit e j)

theorem rank {N m : ℕ} {A : Collapse.Pattern N m} {hpop : Collapse.Populated A} {J c N₀ : ℕ}
    (P : Ready A hpop J c N₀) (t : ℕ) (p u : ℂ) (hu : ‖u‖=1) :
    2*P.run.sel.U.card ≤ (snapshot (P.run.snap t) p u hu).Jac.rank +384*(12*J) :=
  P.rank _ (P.run.snap_idx t)
end Erdos104.PinnedPocket
