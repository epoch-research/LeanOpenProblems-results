import Submission.ShadowLiftAPI
import Submission.ShadowSupportBasic
import Submission.ShadowMarkedCount
import Submission.ShadowTraceAPI

/-! Geometry of safe wedges, with ordinary host vertices in every slot. -/
namespace Shadow713.Host
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

theorem hex_swap {x y : V} (h : HexPair G x y) : HexPair G y x := by
  obtain ⟨a,z,b,i,h,e,f,d₁,d₂,d₃⟩ := h
  exact ⟨b,z,a,i,Support.reverse4 h,f,e,d₃,d₂,d₁⟩

theorem safe_swap {x y : V} (h : Safe G x y) : Safe G y x := by
  obtain ⟨d,n,⟨a,h₁,h₂⟩,s⟩ := h
  exact ⟨d.symm,fun e ↦ n e.symm,⟨a,h₂,h₁⟩,fun e ↦ s (hex_swap e)⟩

theorem channel_swap {a h z m b : V} (c : Channel G a h z m b) : Channel G b m z h a :=
  ⟨Support.reverse4 c.1,c.2.2,c.2.1⟩

/-- Totalized so that coordinates can be used in finite-set images and filters. -/
def spoke (G : SimpleGraph V) (a b : V) : V :=
  if h : ∃ x, G.Adj a x ∧ G.Adj b x then h.choose else a

theorem spoke_edges {a b : V} (h : Safe G a b) :
    G.Adj a (spoke G a b) ∧ G.Adj b (spoke G a b) := by
  obtain ⟨_,_,e,_⟩ := h; simpa [spoke,e] using e.choose_spec

theorem spoke_unique (sq : SquareFree G) {a b i : V} (h : Safe G a b)
    (u : G.Adj a i) (v : G.Adj b i) : spoke G a b = i :=
  sq h.1 (spoke_edges h).1 (spoke_edges h).2 u v

theorem spoke_swap (sq : SquareFree G) {a b : V} (h : Safe G a b) : spoke G a b = spoke G b a :=
  spoke_unique sq h (spoke_edges (safe_swap h)).2 (spoke_edges (safe_swap h)).1

/-- Different spokes at their common center suffice to concatenate two safe wedges. -/
theorem channel_of_spokes {a b z h m : V} (d : a ≠ b) (u : Safe G a z) (v : Safe G b z)
    (ah : G.Adj a h) (zh : G.Adj z h) (bm : G.Adj b m) (zm : G.Adj z m) (s : h ≠ m) :
    Channel G a h z m b := by
  exact ⟨⟨ah,zh.symm,zm,bm.symm,d,u.1,fun e ↦ u.2.1 (e ▸ zm.symm),s,
    fun e ↦ v.2.1 (e ▸ zh.symm),v.1.symm⟩,u,v⟩

/-- At fixed ends, the first interior determines the middle even for non-far ends. -/
theorem first_unique (sq : SquareFree G) {a b h z z' m m' : V}
    (u : Channel G a h z m b) (v : Channel G a h z' m' b) : z = z' := by
  obtain ⟨⟨_,hz,zm,mb,_,_,_,hm,hb,zb⟩,_,bz⟩ := u
  obtain ⟨⟨_,hz',zm',mb',_,_,_,hm',_,zb'⟩,_,bz'⟩ := v
  by_contra d
  have mm : m ≠ m' := fun e ↦ d (sq hm hz zm.symm hz' (e ▸ zm'.symm))
  exact bz.2.2.2 ⟨m',z',h,m,⟨mb'.symm,zm'.symm,hz'.symm,hz,zb.symm,zb'.symm,hb.symm,
    hm'.symm,fun e ↦ bz.2.1 (e ▸ mb'.symm),Ne.symm d⟩,mb.symm,zm,mm,
    fun e ↦ bz'.2.1 (e ▸ mb.symm),hm.symm⟩

theorem last_unique (sq : SquareFree G) {a b h h' z z' m : V}
    (u : Channel G a h z m b) (v : Channel G a h' z' m b) : z = z' :=
  first_unique sq (channel_swap u) (channel_swap v)

/-- Distance-three uniqueness used for collisions against the moving closing spokes. -/
theorem short_unique (sq : SquareFree G) {a b h h' z z' : V} (far : Far G a b)
    (u : Safe G a z) (v : Safe G a z') (e : G.Adj a h) (f : G.Adj h z) (g : G.Adj z b)
    (e' : G.Adj a h') (f' : G.Adj h' z') (g' : G.Adj z' b) : z = z' := by
  by_contra d
  have hb : h ≠ b := fun q ↦ far.2.1 (q ▸ e)
  have hh : h ≠ h' := fun q ↦ d (sq hb f g.symm (q ▸ f') g'.symm)
  exact u.2.2.2 ⟨h',z',b,h,⟨e',f',g',g.symm,u.1,v.1,far.1,
    fun q ↦ far.2.1 (q ▸ e'),fun q ↦ u.2.1 (q ▸ e'),Ne.symm d⟩,e,f.symm,hh,
    fun q ↦ v.2.1 (q ▸ e),hb⟩

variable [Fintype V]

/-- Middles parametrize channels, since both safe joins are unique. -/
def centres (G : SimpleGraph V) (a b : V) := univ.filter fun z ↦
  a ≠ b ∧ Safe G a z ∧ Safe G b z ∧ spoke G a z ≠ spoke G b z

theorem from_centre {a b z : V} (h : z ∈ centres G a b) :
    Channel G a (spoke G a z) z (spoke G b z) b := by
  obtain ⟨d,u,v,s⟩ := (mem_filter.mp h).2
  exact channel_of_spokes d u v (spoke_edges u).1 (spoke_edges u).2 (spoke_edges v).1 (spoke_edges v).2 s

theorem to_centre (sq : SquareFree G) {a h z m b : V} (c : Channel G a h z m b) : z ∈ centres G a b := by
  obtain ⟨⟨e,f,g,j,d,_,_,s,_,_⟩,u,v⟩ := c
  exact mem_filter.mpr ⟨mem_univ _,d,u,v,by rwa [spoke_unique sq u e f.symm,spoke_unique sq v j.symm g]⟩

theorem far_centre {a b z : V} (f : Far G a b) (u : Safe G a z) (v : Safe G b z) : z ∈ centres G a b :=
  mem_filter.mpr ⟨mem_univ _,f.1,u,v,fun e ↦ f.2.2 ⟨_,(spoke_edges u).1,e ▸ (spoke_edges v).1⟩⟩

theorem first_inj (sq : SquareFree G) (a b : V) : Set.InjOn (spoke G a) (centres G a b) := by
  intro x hx y hy e
  exact first_unique sq (from_centre hx) (e ▸ from_centre hy)

theorem last_inj (sq : SquareFree G) (a b : V) : Set.InjOn (spoke G b) (centres G a b) := by
  intro x hx y hy e
  exact last_unique sq (from_centre hx) (e ▸ from_centre hy)

theorem centres_cap (sq : SquareFree G) (a b : V) : (centres G a b).card ≤ deg G a :=
  card_le_card_of_injOn (t := Support.nb G a) (spoke G a)
    (fun _ h ↦ Support.mem_nb.mpr (from_centre h).1.1) (first_inj sq a b)

def safeSet (G : SimpleGraph V) (p : V) := univ.filter (Safe G p)
@[simp] theorem mem_safeSet {p x : V} : x ∈ safeSet G p ↔ Safe G p x := by simp [safeSet]

abbrev Point (G : SimpleGraph V) (p : V) := {x : V // Safe G p x}
noncomputable instance (G : SimpleGraph V) (p : V) : Fintype (Point G p) := Fintype.ofFinite _

theorem card_point (p : V) : Fintype.card (Point G p) = (safeSet G p).card := by
  rw [← Fintype.card_coe]; apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun _ ↦ mem_safeSet.symm)

/-- Keep incidence separate from the eventual declaration of bad pairs. -/
def trace (G : SimpleGraph V) (p : V) (bad : Point G p → Point G p → Prop) : Trace (Point G p) V where
  inc x b := Far G p b ∧ Safe G b x.val
  bad := bad

variable {p : V} {bad : Point G p → Point G p → Prop}
@[simp] theorem mem_block {x : Point G p} {b : V} : x ∈ (trace G p bad).block b ↔ Far G p b ∧ Safe G b x := by exact ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem block_centre {b : V} {x : Point G p} (h : x ∈ (trace G p bad).block b) : x.val ∈ centres G p b :=
  far_centre (mem_block.mp h).1 x.property (mem_block.mp h).2

theorem block_cap (sq : SquareFree G) (b : V) : ((trace G p bad).block b).card ≤ deg G p :=
  (card_le_card_of_injOn _ (fun _ h ↦ block_centre h) Subtype.val_injective.injOn).trans (centres_cap sq p b)

theorem spokes_differ (sq : SquareFree G) {x y : Point G p} {b : V} (d : x ≠ y)
    (hx : x ∈ (trace G p bad).block b) (hy : y ∈ (trace G p bad).block b) : spoke G b x ≠ spoke G b y :=
  fun e ↦ d (Subtype.ext (last_inj sq p b (block_centre hx) (block_centre hy) e))

theorem pool_centre (sq : SquareFree G) {x y : Point G p} (d : x ≠ y) {b : V}
    (hx : x ∈ (trace G p bad).block b) (hy : y ∈ (trace G p bad).block b) : b ∈ centres G x y := by
  obtain ⟨_,u⟩ := mem_block.mp hx; obtain ⟨_,v⟩ := mem_block.mp hy
  refine mem_filter.mpr ⟨mem_univ _,Subtype.val_injective.ne d,safe_swap u,safe_swap v,?_⟩
  rw [← spoke_swap sq u,← spoke_swap sq v]; exact spokes_differ sq d hx hy

@[simp] theorem mem_pairPool {T : Trace (Point G p) V} {b : V} {x y : Point G p} :
    b ∈ T.pool {x,y} ↔ x ∈ T.block b ∧ y ∈ T.block b := by simp [Trace.pool,insert_subset_iff]

theorem pool_sub (sq : SquareFree G) {x y : Point G p} (d : x ≠ y) :
    (trace G p bad).pool {x,y} ⊆ centres G x y := fun _ h ↦ pool_centre sq d (mem_pairPool.mp h).1 (mem_pairPool.mp h).2

theorem pair_cap (sq : SquareFree G) {x y : Point G p} (d : x ≠ y) :
    (trace G p bad).mult {x,y} ≤ deg G x := (card_le_card (pool_sub sq d)).trans (centres_cap sq x y)

end
end Shadow713.Host
