import Submission.E571.FlagDefs

/-! Geometry of an actual flag and its decorated sampling frame. The full path
of every bond incident to `I` is present in both; only short leaves can be
removed in a frame. In particular the proof of connectedness stays *inside*
the indicated induced graph. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper

/-- Changing both the vertex labels and the root labels changes neither the
avoidance test nor its threshold. -/
theorem Ample.rename_iff {X Y R S V : Type*} {T : SimpleGraph X} {U : SimpleGraph Y}
    (e : T ≃g U) (r : R ≃ S) {p : R → X} {q : S → Y} (hp : ∀ a, e (p a) = q (r a))
    {G : SimpleGraph V} {m : ℕ} (v : S → V) :
    Ample T p G m (v ∘ r) ↔ Ample U q G m v := by
  constructor
  · intro h ban hb
    obtain ⟨f,roots,avoid⟩ := h ban hb
    refine ⟨f.comp e.symm.toCopy, ?_, ?_⟩
    · intro b; obtain ⟨a,rfl⟩ := r.surjective b
      change f (e.symm (q (r a))) = _
      rw [← hp, e.symm_apply_apply]; exact roots a
    · intro y hy
      apply avoid (e.symm y)
      rintro ⟨a,ha⟩
      exact hy ⟨r a,(hp a).symm.trans ((congrArg e ha).trans (e.apply_symm_apply y))⟩
  · intro h ban hb
    obtain ⟨f,roots,avoid⟩ := h ban hb
    refine ⟨f.comp e.toCopy, fun a => (congrArg f (hp a)).trans (roots (r a)), ?_⟩
    intro x hx; apply avoid (e x)
    rintro ⟨b,hb⟩; obtain ⟨a,rfl⟩ := r.surjective b
    exact hx ⟨a,e.injective ((hp a).trans hb)⟩

namespace Kernel
variable {K : Kernel} {I : Finset K.A} {σ : K.A → K.A} {k : ℕ}

theorem Region.nonempty (hI : K.Region I) : I.Nonempty := by
  obtain ⟨x⟩ := hI.conn.nonempty; exact ⟨x.val,x.prop⟩

theorem Decoration.eq_self_of_notMem (hσ : K.Decoration I σ) {x : K.A} (hx : x ∉ I) : σ x = x :=
  by_contra fun hn => hx (hσ.internal x hn).1

variable (K)

@[simp] theorem mem_cellSet (x : K.A) : x ∈ K.cellSet ↔ K.IsCell x := by simp [cellSet]

theorem mem_around {x : K.A} : x ∈ K.around I ↔ x ∈ I ∨ ∃ y ∈ I, K.D.Adj y x := by
  simp [around,adj_comm]

theorem decoration_id (I : Finset K.A) : K.Decoration I id := ⟨by simp, by simp⟩

@[simp] theorem frame_id (k : ℕ) (I : Finset K.A) : K.frame k I id = K.body k I := by
  ext (x | c | ej) <;> exact ⟨And.left, fun h => ⟨h,by trivial⟩⟩

@[simp] theorem framePos_id (k : ℕ) (I : Finset K.A) : K.framePos k I id = K.flagPos k I := by
  funext x; simp [framePos,flagPos]

@[simp] theorem center_mem_frame (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (x : K.A) :
    K.center k x ∈ K.frame k I σ ↔ x ∈ K.around I := ⟨And.left,fun h => ⟨h,trivial⟩⟩

@[simp] theorem short_mem_frame (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (c : K.Cell) :
    K.short k c ∈ K.frame k I σ ↔ c.val ∈ I ∧ σ c.val = c.val := Iff.rfl

@[simp] theorem middle_mem_frame (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (e : K.D.edgeSet) (j : PathTools.Cut k) :
    K.middle k e j ∈ K.frame k I σ ↔ ∃ x ∈ I, x ∈ e.val := ⟨And.left,fun h => ⟨h,trivial⟩⟩

/-- A direction-independent label: the underlying unordered bond at a strict
interior, and the repeated node at a center or a short. -/
def carrierPair (k : ℕ) : K.Role k → Sym2 K.A
  | .inl x => s(x,x)
  | .inr (.inl c) => s(c.val,c.val)
  | .inr (.inr (e,_)) => e.val

@[simp] theorem carrierPair_anchor (k : ℕ) (x : K.A) : K.carrierPair k (K.anchor k x) = s(x,x) := by
  unfold anchor; split <;> rfl

/-- `fromEnd` at a strict interior has precisely the stated bond as its
carrier; the *position* in that bond can of course be reversed. -/
theorem fromEnd_cut_middle {x y : K.A} (h : K.D.Adj x y) (j : PathTools.Cut k) :
    ∃ t : PathTools.Cut k, K.fromEnd k x y j.val = K.middle k ⟨s(x,y),h⟩ t := by
  simp only [fromEnd,dif_pos h]
  split
  · exact ⟨j,K.atBond_cut ..⟩
  · let t : PathTools.Cut k := ⟨j.val.rev,
      fun he => j.prop.2 (by simpa using congrArg Fin.rev he),
      fun he => j.prop.1 (by simpa using congrArg Fin.rev he)⟩
    exact ⟨t,K.atBond_cut k _ t⟩

theorem carrierPair_fromEnd_cut {x y : K.A} (h : K.D.Adj x y) (j : PathTools.Cut k) :
    K.carrierPair k (K.fromEnd k x y j.val) = s(x,y) := by
  obtain ⟨t,he⟩ := K.fromEnd_cut_middle h j; rw [he]; rfl

/-- The position used in `framePos`. It is strict for all lengths in the cut induction. -/
abbrev flagStep (k : ℕ) : Fin (k+1) := ⟨min 1 k,by omega⟩

def flagStepCut (hk : 2 ≤ k) : PathTools.Cut k := ⟨flagStep k,
  fun he => by have : min 1 k = 0 := congrArg Fin.val he; omega,
  fun he => by have : min 1 k = k := congrArg Fin.val he; omega⟩

theorem carrierPair_framePos (hk : 2 ≤ k) (hσ : K.Decoration I σ) (x : K.A) :
    K.carrierPair k (K.framePos k I σ x) = s(x,σ x) := by
  by_cases hx : x ∈ I
  · by_cases he : σ x = x
    · simp [framePos,hx,he]
    · simpa only [framePos,if_pos hx,if_neg he,flagStepCut,flagStep] using
        K.carrierPair_fromEnd_cut (hσ.internal x he).2.2 (flagStepCut hk)
  · simp [framePos,hx,hσ.eq_self_of_notMem hx,carrierPair]

/-- Two projected positions on the same bond would have to be opposite
choices. This includes the midpoint coincidence at length two. -/
theorem framePos_injective (hk : 2 ≤ k) (hσ : K.Decoration I σ) : Injective (K.framePos k I σ) := by
  intro x y h
  have he := congrArg (K.carrierPair k) h
  rw [K.carrierPair_framePos hk hσ,K.carrierPair_framePos hk hσ] at he
  rcases Sym2.eq_iff.mp he with hh | ⟨hx,hy⟩
  · exact hh.1
  · by_contra hn
    exact hσ.no_pair x (fun he => hn (he.symm.trans hy)) ((congrArg σ hy).trans hx.symm)

theorem flagPos_injective (hk : 2 ≤ k) (I : Finset K.A) : Injective (K.flagPos k I) := by
  simpa using K.framePos_injective hk (K.decoration_id I)

/-- Every coordinate of an incident bond belongs to the frame, including the
far center even when it is outside the region. -/
theorem fromEnd_mem_frame (hk : 0 < k) (σ : K.A → K.A) {x y : K.A} (hx : x ∈ I)
    (h : K.D.Adj x y) (j : Fin (k+1)) : K.fromEnd k x y j ∈ K.frame k I σ := by
  by_cases h₀ : j = 0
  · subst j; rw [K.fromEnd_zero hk h,center_mem_frame]; exact K.mem_around.mpr (.inl hx)
  by_cases h₁ : j = Fin.last k
  · subst j; rw [K.fromEnd_last hk h,center_mem_frame]; exact K.mem_around.mpr (.inr ⟨x,hx,h⟩)
  · obtain ⟨t,he⟩ := K.fromEnd_cut_middle h (⟨j,h₀,h₁⟩ : PathTools.Cut k)
    rw [he,middle_mem_frame]; exact ⟨x,hx,Sym2.mem_mk_left ..⟩

/-- The frame is generated by the centers in the region, the kept spokes'
leaves and the *whole* oriented paths starting on incident bonds. -/
theorem mem_frame_iff (hk : 0 < k) {a : K.Role k} : a ∈ K.frame k I σ ↔
    (∃ x ∈ I, a = K.center k x) ∨
    (∃ c : K.Cell, c.val ∈ I ∧ σ c.val = c.val ∧ a = K.short k c) ∨
    ∃ x ∈ I, ∃ y, K.D.Adj x y ∧ ∃ j, a = K.fromEnd k x y j := by
  constructor
  · intro ha; rcases a with x | c | ⟨e,t⟩
    · rcases K.mem_around.mp ((K.center_mem_frame ..).mp ha) with hx | ⟨y,hy,h⟩
      · exact .inl ⟨x,hx,rfl⟩
      · exact .inr (.inr ⟨y,hy,x,h,Fin.last k,(K.fromEnd_last hk h).symm⟩)
    · exact .inr (.inl ⟨c,ha.1,ha.2,rfl⟩)
    · obtain ⟨x,hx,hxe⟩ := (K.middle_mem_frame ..).mp ha
      have hor : x = e.val.out.1 ∨ x = e.val.out.2 := Sym2.mem_iff.mp
        (show x ∈ s(e.val.out.1,e.val.out.2) by rw [show s(e.val.out.1,e.val.out.2) = e.val from Quot.out_eq _]; exact hxe)
      rcases hor with rfl | rfl
      · exact .inr (.inr ⟨_,hx,_,K.bond_out_adj e,t.val,by simp⟩)
      · exact .inr (.inr ⟨_,hx,_,(K.bond_out_adj e).symm,t.val.rev,by simp⟩)
  · rintro (⟨x,hx,rfl⟩ | ⟨c,hc,he,rfl⟩ | ⟨x,hx,y,h,j,rfl⟩)
    · exact (K.center_mem_frame ..).mpr (K.mem_around.mpr (.inl hx))
    · exact ⟨hc,he⟩
    · exact K.fromEnd_mem_frame hk σ hx h j

/-- Frame positions as genuine vertices of the induced sampling tree. -/
theorem framePos_mem (hk : 0 < k) (hσ : K.Decoration I σ) (x : ↥(K.around I)) :
    K.framePos k I σ x ∈ K.frame k I σ := by
  by_cases hx : x.val ∈ I
  · by_cases he : σ x.val = x.val
    · simp only [framePos,if_pos hx,if_pos he]; unfold anchor; split
      · exact ⟨hx,he⟩
      · exact (K.center_mem_frame ..).mpr x.prop
    · simp only [framePos,if_pos hx,if_neg he]; exact K.fromEnd_mem_frame hk σ hx (hσ.internal x he).2.2 _
  · simpa only [framePos,if_neg hx,center_mem_frame] using x.prop

def frameRoot (hk : 0 < k) (hσ : K.Decoration I σ) (x : ↥(K.around I)) : ↥(K.frame k I σ) :=
  ⟨_,K.framePos_mem hk hσ x⟩

theorem flagEvent_iff {V : Type*} {G : SimpleGraph V} (hk : 0 < k) (hσ : K.Decoration I σ)
    (m : ℕ) (f : ↥(K.frame k I σ) → V) : K.FlagEvent k I σ G m f ↔
    K.FlagAmple k I G m (f ∘ K.frameRoot hk hσ) := by
  constructor
  · rintro ⟨v,hv,he⟩
    convert hv using 1
    funext x; obtain ⟨z,hz,hv⟩ := he x
    exact (congrArg f (Subtype.ext hz.symm : K.frameRoot hk hσ x = z)).trans hv
  · intro h; exact ⟨_,h,fun x => ⟨K.frameRoot hk hσ x,rfl,rfl⟩⟩

/-- Connectivity of the center paths, extended to the remaining positions.
No condition on `σ` is needed to delete an arbitrary set of short leaves. -/
theorem frame_isTree (hk : 0 < k) (hI : K.Region I) (σ : K.A → K.A) :
    (K.GraphOn k (K.frame k I σ)).IsTree := by
  let F := K.GraphOn k (K.frame k I σ)
  let c (x : ↥I) : ↥(K.frame k I σ) := ⟨K.center k x,(K.center_mem_frame ..).mpr (K.mem_around.mpr (.inl x.prop))⟩
  let p (x : ↥I) (y : K.A) (h : K.D.Adj x y) : Path k →g F :=
    ⟨fun j => ⟨_,K.fromEnd_mem_frame hk σ x.prop h j⟩, fun hij => (K.fromEndCopy k h).toHom.map_adj hij⟩
  have p₀ (x : ↥I) (y) (h : K.D.Adj x y) : p x y h 0 = c x := Subtype.ext (K.fromEnd_zero hk h)
  have cc (x y : ↥I) : F.Reachable (c x) (c y) := by
    obtain ⟨w⟩ := hI.conn x y
    induction w with
    | nil => rfl
    | @cons x z y h _ ih =>
      have hp := ((pathGraph_connected k) 0 (Fin.last k)).map (p x z h)
      rw [p₀ x z h,show p x z h (Fin.last k) = c z from Subtype.ext (K.fromEnd_last hk h)] at hp
      exact hp.trans ih
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ?_,(K.phys_isTree hk).isAcyclic.induce _⟩
  obtain ⟨b,hb⟩ := hI.nonempty
  refine ⟨c ⟨b,hb⟩,?_⟩; rintro ⟨a,ha⟩
  rcases (K.mem_frame_iff hk).mp ha with ⟨x,hx,rfl⟩ | ⟨d,hd,_,rfl⟩ | ⟨x,hx,y,h,j,rfl⟩
  · exact cc _ ⟨x,hx⟩
  · exact (cc _ ⟨d.val,hd⟩).trans (show F.Adj (c ⟨d.val,hd⟩) ⟨_,ha⟩ from K.adj_short k d).reachable
  · have hp := ((pathGraph_connected k) 0 j).map (p ⟨x,hx⟩ y h)
    rw [p₀ ⟨x,hx⟩ y h] at hp; exact (cc _ _).trans hp

theorem body_isTree (hk : 0 < k) (hI : K.Region I) : (K.GraphOn k (K.body k I)).IsTree := by
  rw [← K.frame_id k I]; exact K.frame_isTree hk hI id

end Kernel
end Erdos571.Upper
