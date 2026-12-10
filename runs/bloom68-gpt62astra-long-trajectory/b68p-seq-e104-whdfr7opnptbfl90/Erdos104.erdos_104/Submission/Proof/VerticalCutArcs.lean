import Mathlib

/-! A regular planar locus which is locally a graph over the first coordinate
splits into disjoint interval graphs. We need only the classes of a FINITE
sample, not a global curve normalization. -/
namespace Research104.VerticalCut.Arc
noncomputable section
open Set Filter
open scoped Classical Topology
abbrev Plane := ℝ × ℝ
structure Sheet (S : Set Plane) where
  dom : Set ℝ
  op : IsOpen dom
  interval : OrdConnected dom
  v : ℝ → ℝ
  cont : ContinuousOn v dom
  sub : ∀ t ∈ dom, (t,v t)∈S

def Sheet.trace {S} (g : Sheet S) : Set Plane := {p | p.1∈g.dom ∧ g.v p.1=p.2}
theorem Sheet.stays {S} (g : Sheet S) : g.trace ⊆ S := fun p hp ↦ (Prod.ext rfl hp.2 : (p.1,g.v p.1)=p) ▸ g.sub p.1 hp.1

/-- The section contains all nearby points of the locus in a 2D box, not
just all nearby points of the section. -/
def Local (S : Set Plane) := ∀ p∈S, ∃ g : Sheet S, p∈g.trace ∧ ∀ᶠ z in 𝓝 p, z∈S → z∈g.trace

def Together {S : Set Plane} (p q : Plane) := ∃ g : Sheet S, p∈g.trace ∧ q∈g.trace
variable {S : Set Plane} (loc : Local S)

include loc in
private theorem same_near (g h : Sheet S) {p : Plane} (hg : p∈g.trace) (hh : p∈h.trace) : g.v =ᶠ[𝓝 p.1] h.v := by
  obtain ⟨a,_,one⟩ := loc p (g.stays hg)
  have read (f : Sheet S) (hf : p∈f.trace) : f.v =ᶠ[𝓝 p.1] a.v := by
    have t := continuousAt_id.prodMk (f.cont.continuousAt (f.op.mem_nhds hf.1))
    have tend : Tendsto (fun u ↦ (u,f.v u)) (𝓝 p.1) (𝓝 p) := (Prod.ext rfl hf.2 : (p.1,f.v p.1)=p) ▸ t.tendsto
    filter_upwards [tend.eventually one,f.op.mem_nhds hf.1] with u hu hd; exact (hu (f.sub u hd)).2.symm
  exact (read g hg).trans (read h hh).symm

include loc in
private theorem join (g h : Sheet S) {p : Plane} (hg : p∈g.trace) (hh : p∈h.trace) : ∃ a : Sheet S, g.trace⊆a.trace ∧ h.trace⊆a.trace := by
  let I := g.dom ∩ h.dom; let inst : OrdConnected I := g.interval.inter h.interval
  let _ : PreconnectedSpace I := Subtype.preconnectedSpace inst.isPreconnected
  let E := {k : I | g.v k=h.v k}
  have op : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr; intro k (eq : g.v k=h.v k)
    exact continuous_subtype_val.continuousAt.tendsto.eventually (same_near loc g h (p := (k.val,g.v k)) ⟨k.property.1,rfl⟩ ⟨k.property.2,eq.symm⟩)
  have cl : IsClosed E := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (g.cont.mono inter_subset_left)) (continuousOn_iff_continuous_domRestrict.mp (h.cont.mono inter_subset_right))
  have all := IsClopen.eq_univ ⟨cl,op⟩ (show E.Nonempty from ⟨⟨p.1,hg.1,hh.1⟩,hg.2.trans hh.2.symm⟩)
  let v := g.dom.piecewise g.v h.v
  have left : EqOn v g.v g.dom := fun _ hu ↦ if_pos hu
  have right : EqOn v h.v h.dom := by
    intro u hu; by_cases mem : u∈g.dom
    · rw [left mem]; exact (show (⟨u,mem,hu⟩ : I)∈E from all ▸ mem_univ _)
    · exact if_neg mem
  let a : Sheet S := ⟨_,g.op.union h.op,(IsPreconnected.union p.1 hg.1 hh.1 g.interval.isPreconnected h.interval.isPreconnected).ordConnected,v,
    (g.cont.congr left).union_of_isOpen (h.cont.congr right) g.op h.op,
    fun u hu ↦ hu.elim (fun d ↦ left d ▸ g.sub u d) (fun d ↦ right d ▸ h.sub u d)⟩
  exact ⟨a,fun z hz ↦ ⟨Or.inl hz.1,(left hz.1).trans hz.2⟩,fun z hz ↦ ⟨Or.inr hz.1,(right hz.1).trans hz.2⟩⟩

theorem Together.symm {p q : Plane} (h : Together (S := S) p q) : Together (S := S) q p := by obtain ⟨g,a,b⟩ := h; exact ⟨g,b,a⟩
include loc in
theorem Together.trans {p q r : Plane} (h : Together (S := S) p q) (k : Together (S := S) q r) : Together (S := S) p r := by
  obtain ⟨g,a,b⟩ := h; obtain ⟨f,c,d⟩ := k; obtain ⟨u,hu,hv⟩ := join loc g f b c; exact ⟨u,hu a,hv d⟩
theorem Together.one {p q : Plane} (h : Together (S := S) p q) (eq : p.1=q.1) : p=q := by
  obtain ⟨g,a,b⟩ := h; exact Prod.ext eq (a.2.symm.trans ((congrArg g.v eq).trans b.2))

include loc in
theorem local_class (p : Plane) (hp : p∈S) : ∀ᶠ z in 𝓝 p, z∈S → Together (S := S) p z := by
  obtain ⟨g,a,b⟩ := loc p hp; exact b.mono fun z hz h ↦ ⟨g,a,hz h⟩

include loc in
theorem refl {p : Plane} (hp : p∈S) : Together (S := S) p p := mem_of_mem_nhds (local_class loc p hp) hp

include loc in
theorem close_class {p z : Plane} (hc : z∈closure {u | Together (S := S) p u}) (hz : z∈S) : Together (S := S) p z := by
  obtain ⟨u,h,old⟩ := mem_closure_iff_nhds.mp hc _ (local_class loc z hz)
  have old' : Together (S := S) p u := old
  exact old'.trans loc (h (old'.choose.stays old'.choose_spec.2)).symm

include loc in
/-- A finite group in one class has ONE section through all its points,
whose domain is open, so the extreme marks are also interior. -/
theorem common_sheet (p : Plane) (hp : p∈S) (X : Finset Plane) (cl : ∀ u∈X,Together (S := S) p u) : ∃ g : Sheet S, p∈g.trace ∧ ∀ u∈X,u∈g.trace := by
  induction X using Finset.induction_on with
  | empty => obtain ⟨g,h,_⟩ := loc p hp; exact ⟨g,h,by simp⟩
  | insert a s _ ih =>
    obtain ⟨g,pg,hg⟩ := ih fun u hu ↦ cl u (Finset.mem_insert_of_mem hu)
    obtain ⟨f,pf,af⟩ := cl a (Finset.mem_insert_self ..)
    obtain ⟨v,vg,vf⟩ := join loc g f pg pf
    exact ⟨v,vg pg,fun u hu ↦ (Finset.mem_insert.mp hu).elim (fun e ↦ e ▸ vf af) (fun h ↦ vg (hg u h))⟩

end
end Research104.VerticalCut.Arc
