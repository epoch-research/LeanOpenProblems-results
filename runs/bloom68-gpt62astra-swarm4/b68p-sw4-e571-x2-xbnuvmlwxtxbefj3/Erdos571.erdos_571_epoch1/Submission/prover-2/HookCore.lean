import Submission.Densification

/-!
# Extracting a core with actual two-edge arms

An input tuple has roles `u,a,x,z,b,v`, in that order. `extract` selects two
hubs and **one** arm for each endpoint, not one arm per edge. Its edges are
certified by membership of the *assigned* six-tuple in the input family.

The role loss is `6^6` (enumerate all colorings). On light outer segments,
index each feasible midpoint in the corresponding common neighborhood;
selecting a single pair of indices costs at most `M^2`. Lightness of the
*inner* segments instead bounds the local multiplicity of the midpoint color.
-/

namespace Erdos571.HookCore

open Finset Function SimpleGraph

variable {I V : Type*}

/-! ## Two finite averaging arguments -/

open scoped Classical in
/-- Prescribe the roles of one injective tuple. Recolor its image and save the
old colors there: this encodes every coloring using one compatible coloring
and at most `|I|^|I|` choices. -/
private theorem repair_budget [Fintype I] [Nonempty I] [Fintype V]
    (w : I → V) (hw : Injective w) :
    Fintype.card (V → I) ≤ (univ.filter (fun c : V → I => ∀ i, c (w i) = i)).card *
      (Fintype.card I) ^ (Fintype.card I) := by
  classical
  let T := univ.filter (fun c : V → I => ∀ i, c (w i) = i)
  let repair (c : V → I) (v : V) := if v ∈ Set.range w then invFun w v else c v
  have hr (c) : repair c ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    simp [repair, leftInverse_invFun hw i]
  let enc (c : V → I) : T × (I → I) := (⟨repair c, hr c⟩, c ∘ w)
  have hinj : Injective enc := by
    intro c d he
    funext v
    by_cases hv : v ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hv
      exact congrFun (congrArg Prod.snd he) i
    · have h := congrFun (congrArg (fun p : T × (I → I) => p.1.val) he) v
      simpa only [enc, repair, if_neg hv] using h
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, T] using
    Fintype.card_le_of_injective enc hinj

/-- Tuples meeting the prescribed role pools in order. -/
noncomputable def inRoles (Ω : Finset (I → V)) (c : V → I) : Finset (I → V) :=
  open Classical in Ω.filter (fun w => ∀ i, c (w i) = i)

@[simp] theorem mem_inRoles {Ω : Finset (I → V)} {c : V → I} {w : I → V} :
    w ∈ inRoles Ω c ↔ w ∈ Ω ∧ ∀ i, c (w i) = i := by classical simp [inRoles]

/-- An ordered role partition retaining at least a `1/|I|^|I|` fraction of
any finite family of injective `I`-tuples. The numerator need not be divisible
by the loss. -/
theorem exists_roleMap [Fintype I] [Nonempty I] [Fintype V]
    (Ω : Finset (I → V)) (hi : ∀ w ∈ Ω, Injective w) :
    ∃ c : V → I, Ω.card ≤ (Fintype.card I) ^ (Fintype.card I) *
      (inRoles Ω c).card := by
  classical
  let colors : Finset (V → I) := univ
  let ok (w : I → V) (c : V → I) := ∀ i, c (w i) = i
  let L := (Fintype.card I) ^ (Fintype.card I)
  obtain ⟨c, _, hc⟩ := colors.exists_max_image (fun c => (bipartiteBelow ok Ω c).card)
    univ_nonempty
  have he : bipartiteBelow ok Ω c = inRoles Ω c := by ext w; simp [bipartiteBelow, ok]
  refine ⟨c, Nat.le_of_mul_le_mul_left (c := colors.card) ?_ univ_nonempty.card_pos⟩
  calc
    colors.card * Ω.card = ∑ _w ∈ Ω, colors.card := by simp [mul_comm]
    _ ≤ ∑ w ∈ Ω, (bipartiteAbove ok colors w).card * L :=
      sum_le_sum fun w hw => repair_budget w (hi w hw)
    _ = (∑ c' ∈ colors, (bipartiteBelow ok Ω c').card) * L := by
      rw [← sum_mul, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ (colors.card * (bipartiteBelow ok Ω c).card) * L :=
      Nat.mul_le_mul_right _ (sum_le_card_nsmul _ _ _ hc)
    _ = _ := by rw [he]; change (_ * _) * L = _ * (L * _); ac_rfl

/-- A largest nonempty fiber, with the budget in division-free form. -/
private theorem largest_fiber {A B : Type*} [DecidableEq B] (P : Finset A) (T : Finset B)
    (f : A → B) (hne : P.Nonempty) (hf : ∀ w ∈ P, f w ∈ T) :
    ∃ k ∈ T, (P.filter (fun w => f w = k)).Nonempty ∧
      P.card ≤ T.card * (P.filter (fun w => f w = k)).card := by
  classical
  obtain ⟨w, hw⟩ := hne
  obtain ⟨k, hk, hmax⟩ := T.exists_max_image (fun k => (P.filter (fun w => f w = k)).card)
    ⟨f w, hf w hw⟩
  have hb := card_le_mul_card_image_of_maps_to hf _ hmax
  refine ⟨k, hk, card_pos.mp ?_, (by simpa only [mul_comm T.card] using hb)⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, zero_mul] at hb
  exact (not_le_of_gt (card_pos.mpr ⟨w, hw⟩)) hb

/-! ## Light walks and synchronized midpoint choices -/

/-- Common neighbors in a finite host, with no public decidability requirement. -/
noncomputable def common [Fintype V] (G : SimpleGraph V) (y z : V) : Finset V :=
  open Classical in univ.filter fun t => G.Adj t y ∧ G.Adj t z

@[simp] theorem mem_common [Fintype V] {G : SimpleGraph V} {t y z : V} :
    t ∈ common G y z ↔ G.Adj t y ∧ G.Adj t z := by classical simp [common]

/-- Translation to the usual Mathlib codegree. -/
theorem card_common [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (y z : V) :
    (common G y z).card = Fintype.card (G.commonNeighbors y z) := by
  classical
  rw [← Set.toFinset_card]
  congr 1
  ext t; simp [SimpleGraph.mem_commonNeighbors, adj_comm]

/-- No two distinct positions are related. This is independent of injectivity
unless the relation is reflexive. -/
def Clean (R : V → V → Prop) (w : I → V) : Prop := Pairwise (fun i j => ¬ R (w i) (w j))

theorem Clean.comp {K : Type*} {R : V → V → Prop} {w : I → V} (h : Clean R w)
    {f : K → I} (hf : Injective f) : Clean R (w ∘ f) := fun _ _ hij => h (hf.ne hij)

/-- This is definitionally the walk predicate in `LightPaths.mem_lightPaths_five`. -/
def Good [Fintype V] (G : SimpleGraph V) (M : ℕ) (w : Fin 6 → V) : Prop :=
  (∀ i : Fin 5, G.Adj (w i.castSucc) (w i.succ)) ∧ Injective w ∧
    ∀ i : Fin 4, (common G (w i.castSucc.castSucc) (w i.succ.succ)).card < M

/-- Traversal order of all six roles. -/
def path6 (u a x z b v : V) : Fin 6 → V := ![u, a, x, z, b, v]

private noncomputable def slot (s : Finset V) (t : V) : ℕ :=
  open Classical in if h : t ∈ s then (s.equivFin ⟨t, h⟩).val else 0

private noncomputable def readSlot (s : Finset V) (r : ℕ) (fallback : V) : V :=
  if h : r < s.card then s.equivFin.symm ⟨r, h⟩ else fallback

private theorem slot_lt {s : Finset V} {t : V} (h : t ∈ s) : slot s t < s.card := by
  classical
  simp [slot, h]

private theorem read_slot {s : Finset V} {t : V} (h : t ∈ s) (d : V) :
    readSlot s (slot s t) d = t := by
  classical
  simp [readSlot, slot, h]

/-- Label a walk by its hubs and the two *local* ranks of its intermediate
vertices. In each label class the midpoint is a function of the corresponding
core vertex, independent of the other end of the central edge. -/
private theorem pin_arms [Fintype V] {G : SimpleGraph V} {M : ℕ} (S : Finset (Fin 6 → V))
    (hne : S.Nonempty) (hg : ∀ w ∈ S, Good G M w) :
    ∃ (u v : V) (a b : V → V) (P : Finset (Fin 6 → V)), P ⊆ S ∧ P.Nonempty ∧
      S.card ≤ ((Fintype.card V)^2 * M^2) * P.card ∧
      ∀ w ∈ P, path6 u (a (w 2)) (w 2) (w 3) (b (w 3)) v = w := by
  classical
  let key (w : Fin 6 → V) := ((w 0, w 5),
    (slot (common G (w 0) (w 2)) (w 1), slot (common G (w 3) (w 5)) (w 4)))
  let T : Finset ((V × V) × (ℕ × ℕ)) := univ ×ˢ (range M ×ˢ range M)
  have leftMem {w} (h : Good G M w) : w 1 ∈ common G (w 0) (w 2) :=
    mem_common.mpr ⟨(h.1 0).symm, h.1 1⟩
  have rightMem {w} (h : Good G M w) : w 4 ∈ common G (w 3) (w 5) :=
    mem_common.mpr ⟨(h.1 3).symm, h.1 4⟩
  have hkey (w) (hw : w ∈ S) : key w ∈ T := by
    have h := hg w hw
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_range.mpr ((slot_lt (leftMem h)).trans (h.2.2 0)),
       mem_range.mpr ((slot_lt (rightMem h)).trans (h.2.2 3))⟩⟩
  obtain ⟨⟨⟨u,v⟩, r,t⟩, _, hpos, hb⟩ := largest_fiber S T key hne hkey
  let a (x : V) := readSlot (common G u x) r u
  let b (z : V) := readSlot (common G z v) t v
  refine ⟨u,v,a,b,_, filter_subset _ _, hpos, ?_, ?_⟩
  · simpa [T, sq] using hb
  intro w hw
  obtain ⟨hS, he⟩ := mem_filter.mp hw
  have hgw := hg w hS
  obtain ⟨⟨hu, hv⟩, hr, ht⟩ := (Prod.ext_iff.mp he).imp Prod.ext_iff.mp Prod.ext_iff.mp
  change w 0 = u at hu
  change w 5 = v at hv
  change slot _ _ = r at hr
  change slot _ _ = t at ht
  obtain rfl := hu
  obtain rfl := hv
  obtain rfl := hr
  obtain rfl := ht
  have ha : a (w 2) = w 1 := read_slot (leftMem hgw) _
  have hb' : b (w 3) = w 4 := read_slot (rightMem hgw) _
  rw [ha, hb']
  funext i; fin_cases i <;> rfl

/-! ## The extracted finite relation -/

/-- A supported two-hub core. Role pools are the fibers of `role`, so that
*all* unlike roles are separated, even on edges with no endpoint in common.
Midpoints within one role are not asserted to be distinct: that is exactly
what a rainbow core copy must guarantee. -/
structure Core [Fintype V] (G : SimpleGraph V) (M : ℕ) where
  role : V → Fin 6
  u : V
  v : V
  X : Finset V
  Z : Finset V
  a : X → V
  b : Z → V
  J : Finset (X × Z)
  nonempty : J.Nonempty
  usedX : ∀ x : X, ∃ z : Z, (x,z) ∈ J
  usedZ : ∀ z : Z, ∃ x : X, (x,z) ∈ J
  roles : ∀ e ∈ J, ∀ i, role (path6 u (a e.1) e.1 e.2 (b e.2) v i) = i
  good : ∀ e ∈ J, Good G M (path6 u (a e.1) e.1 e.2 (b e.2) v)

namespace Core

variable [Fintype V] {G : SimpleGraph V} {M : ℕ} (C : Core G M)

/-- The assigned tuple, using the same arm whenever a core vertex is repeated. -/
abbrev path (x : C.X) (z : C.Z) : Fin 6 → V := path6 C.u (C.a x) x z (C.b z) C.v

/-- The core as a two-sorted relation, with no duplicate edges. -/
def Rel (x : C.X) (z : C.Z) : Prop := (x,z) ∈ C.J

/-- The bipartite simple graph of the finite relation `J`. -/
abbrev graph := Densification.relGraph C.Rel

/-- The six disjoint role pools, in traversal order. -/
def pool (i : Fin 6) : Set V := {t | C.role t = i}

theorem pool_disjoint {i j : Fin 6} (h : i ≠ j) : Disjoint (C.pool i) (C.pool j) :=
  Set.disjoint_left.mpr fun _ hi hj => h (hi.symm.trans hj)

@[simp] theorem role_u : C.role C.u = 0 :=
  let ⟨e, he⟩ := C.nonempty; C.roles e he 0

@[simp] theorem role_a (x : C.X) : C.role (C.a x) = 1 :=
  let ⟨z, h⟩ := C.usedX x; C.roles (x,z) h 1

@[simp] theorem role_x (x : C.X) : C.role x = 2 :=
  let ⟨z, h⟩ := C.usedX x; C.roles (x,z) h 2

@[simp] theorem role_z (z : C.Z) : C.role z = 3 :=
  let ⟨x, h⟩ := C.usedZ z; C.roles (x,z) h 3

@[simp] theorem role_b (z : C.Z) : C.role (C.b z) = 4 :=
  let ⟨x, h⟩ := C.usedZ z; C.roles (x,z) h 4

@[simp] theorem role_v : C.role C.v = 5 :=
  let ⟨e, he⟩ := C.nonempty; C.roles e he 5

theorem ua (x : C.X) : G.Adj C.u (C.a x) :=
  let ⟨z, h⟩ := C.usedX x; (C.good (x,z) h).1 0

theorem ax (x : C.X) : G.Adj (C.a x) x :=
  let ⟨z, h⟩ := C.usedX x; (C.good (x,z) h).1 1

theorem xz {x : C.X} {z : C.Z} (h : C.Rel x z) : G.Adj (x : V) z := (C.good (x,z) h).1 2

theorem zb (z : C.Z) : G.Adj (z : V) (C.b z) :=
  let ⟨x, h⟩ := C.usedZ z; (C.good (x,z) h).1 3

theorem bv (z : C.Z) : G.Adj (C.b z) C.v :=
  let ⟨x, h⟩ := C.usedZ z; (C.good (x,z) h).1 4

private theorem side_card_le [DecidableRel G.Adj] {D : ℕ} (hmax : ∀ y, G.degree y ≤ D)
    (u : V) (X : Finset V) (a : X → V) (hu : ∀ x, G.Adj u (a x))
    (hx : ∀ x, G.Adj (a x) x) : X.card ≤ D^2 := by
  classical
  calc
    X.card ≤ ((G.neighborFinset u).biUnion (G.neighborFinset ·)).card := card_le_card (by
      intro x h
      exact mem_biUnion.mpr ⟨a ⟨x,h⟩, (G.mem_neighborFinset ..).mpr (hu _), (G.mem_neighborFinset ..).mpr (hx ⟨x,h⟩)⟩)
    _ ≤ (G.neighborFinset u).card * D := card_biUnion_le_card_mul _ _ _ fun y _ =>
      (G.card_neighborFinset_eq_degree y).le.trans (hmax _)
    _ ≤ D^2 := by rw [card_neighborFinset_eq_degree, sq]; exact Nat.mul_le_mul_right _ (hmax _)

theorem card_X_le [DecidableRel G.Adj] {D : ℕ} (hmax : ∀ y, G.degree y ≤ D) : C.X.card ≤ D^2 :=
  side_card_le hmax C.u C.X C.a C.ua C.ax

theorem card_Z_le [DecidableRel G.Adj] {D : ℕ} (hmax : ∀ y, G.degree y ≤ D) : C.Z.card ≤ D^2 :=
  side_card_le hmax C.v C.Z C.b (fun z => (C.bv z).symm) (fun z => (C.zb z).symm)

end Core

/-- On synchronized tuples, projection to the central edge loses *nothing*.
We use the actual supports of the two projections (no isolated placeholders). -/
private theorem realize [Fintype V] {G : SimpleGraph V} {M : ℕ} (P : Finset (Fin 6 → V))
    (hne : P.Nonempty) (role : V → Fin 6) (u v : V) (a b : V → V)
    (hr : ∀ w ∈ P, ∀ i, role (w i) = i) (hg : ∀ w ∈ P, Good G M w)
    (hf : ∀ w ∈ P, path6 u (a (w 2)) (w 2) (w 3) (b (w 3)) v = w) :
    ∃ C : Core G M, (∀ e ∈ C.J, C.path e.1 e.2 ∈ P) ∧ C.J.card = P.card := by
  classical
  let X := P.image (fun w => w 2)
  let Z := P.image (fun w => w 3)
  let dst (w : P) : X × Z :=
    (⟨w.val 2, mem_image_of_mem _ w.prop⟩, ⟨w.val 3, mem_image_of_mem _ w.prop⟩)
  let make (e : X × Z) := path6 u (a e.1) e.1 e.2 (b e.2) v
  have pin (w : P) : make (dst w) = w.val := hf w w.prop
  let J := P.attach.image dst
  have hits (w : P) : dst w ∈ J := mem_image_of_mem _ (mem_attach _ _)
  have cert (e) (he : e ∈ J) : make e ∈ P := by
    obtain ⟨w, _, rfl⟩ := mem_image.mp he
    rw [pin]; exact w.prop
  let C : Core G M := {
    role, u, v, X, Z, a := fun x => a x, b := fun z => b z, J
    nonempty := let ⟨w, hw⟩ := hne; ⟨dst ⟨w,hw⟩, hits _⟩
    usedX := by
      intro x
      obtain ⟨w, hw, h⟩ := mem_image.mp x.prop
      let q : P := ⟨w,hw⟩
      have he : (dst q).1 = x := Subtype.ext h
      exact ⟨(dst q).2, he ▸ hits q⟩
    usedZ := by
      intro z
      obtain ⟨w, hw, h⟩ := mem_image.mp z.prop
      let q : P := ⟨w,hw⟩
      have he : (dst q).2 = z := Subtype.ext h
      exact ⟨(dst q).1, he ▸ hits q⟩
    roles := fun e h => hr (make e) (cert e h)
    good := fun e h => hg (make e) (cert e h) }
  refine ⟨C, cert, (card_image_of_injOn (f := dst) ?_).trans (card_attach ..)⟩
  intro w _ t _ he
  exact Subtype.ext ((pin w).symm.trans ((congrArg make he).trans (pin t)))

/-- Two fixed hubs, disjoint role pools, and a dense core of realizable central
edges. Membership in the *original* family is retained: any extra per-path
filter (e.g. pairwise nonconflict) is inherited without changing the bound.
Nonemptiness is needed to produce actual hubs even in an arbitrary finite host. -/
theorem extract [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {M D : ℕ}
    (Ω : Finset (Fin 6 → V)) (hne : Ω.Nonempty) (hg : ∀ w ∈ Ω, Good G M w)
    (hmax : ∀ y, G.degree y ≤ D) :
    ∃ C : Core G M, (∀ e ∈ C.J, C.path e.1 e.2 ∈ Ω) ∧ C.X.card + C.Z.card ≤ 2*D^2 ∧
      Ω.card ≤ (6^6 * (Fintype.card V)^2 * M^2) * C.J.card := by
  classical
  obtain ⟨c, hc⟩ := exists_roleMap Ω fun w hw => (hg w hw).2.1
  let S := inRoles Ω c
  have hS : Ω.card ≤ 6^6 * S.card := by simpa only [Fintype.card_fin] using hc
  have hneS : S.Nonempty := by
    by_contra! h
    exact hne.card_pos.not_ge (by simpa [h] using hS)
  obtain ⟨u,v,a,b,P,hPS,hneP,hb,hpin⟩ := pin_arms S hneS (fun w hw => hg w (mem_inRoles.mp hw).1)
  have hPΩ : P ⊆ Ω := fun _ hw => (mem_inRoles.mp (hPS hw)).1
  obtain ⟨C,hC,hcard⟩ := realize P hneP c u v a b (fun w hw => (mem_inRoles.mp (hPS hw)).2)
    (fun w hw => hg w (hPΩ hw)) hpin
  refine ⟨C, fun e he => hPΩ (hC e he), ?_, ?_⟩
  · simpa only [two_mul] using Nat.add_le_add (C.card_X_le hmax) (C.card_Z_le hmax)
  · rw [hcard]
    exact hS.trans ((Nat.mul_le_mul_left (6^6) hb).trans_eq (by ac_rfl))

namespace Core

variable [Fintype V] {G : SimpleGraph V} {M : ℕ} (C : Core G M)

theorem dist_u_le (x : C.X) : G.dist C.u x ≤ 2 :=
  G.dist_le (.cons (C.ua x) (.cons (C.ax x) .nil))

theorem dist_v_le (z : C.Z) : G.dist C.v z ≤ 2 :=
  G.dist_le (.cons (C.bv z).symm (.cons (C.zb z).symm .nil))

/-- The tagged graph has exactly as many *unordered* edges as the relation
has ordered pairs: orientation is fixed by the part tags. -/
theorem card_edgeFinset [Fintype C.graph.edgeSet] : C.graph.edgeFinset.card = C.J.card := by
  classical
  let tag (e : C.X × C.Z) : Sym2 (C.X ⊕ C.Z) := s(.inl e.1, .inr e.2)
  have ht : Injective tag := by
    rintro ⟨x,z⟩ ⟨x',z'⟩ he
    simpa [tag, Sym2.eq_iff] using he
  have he : C.graph.edgeFinset = C.J.image tag := by
    ext e
    constructor
    · refine Sym2.ind (fun p q => ?_) e
      rw [mem_edgeFinset, mem_edgeSet]
      rcases p with x | z <;> rcases q with x' | z'
      · exact False.elim
      · exact fun h => mem_image_of_mem tag (a := (x,z')) h
      · exact fun h => Sym2.eq_swap ▸ mem_image_of_mem tag (a := (x',z)) h
      · exact False.elim
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact mem_edgeFinset.mpr hp
  rw [he, card_image_of_injective _ ht]

/-- The endpoint feature, forgetting the tag. -/
def vertex : C.X ⊕ C.Z → V := Sum.elim Subtype.val Subtype.val

/-- The midpoint feature, i.e. the color seen by a rainbow-copy theorem. -/
def color : C.X ⊕ C.Z → V := Sum.elim C.a C.b

theorem vertex_injective : Injective C.vertex := by
  apply Sum.elim_injective.mpr
  refine ⟨Subtype.val_injective, Subtype.val_injective, fun x z h => ?_⟩
  have he := congrArg C.role h
  simp at he

theorem adj_vertex {p q} (h : C.graph.Adj p q) : G.Adj (C.vertex p) (C.vertex q) := by
  rcases p with x | z <;> rcases q with x' | z'
  exacts [False.elim h, C.xz h, (C.xz h).symm, False.elim h]

theorem adj_color (q) : G.Adj (C.vertex q) (C.color q) := by
  rcases q with x | z
  exacts [(C.ax x).symm, C.zb z]

/-- The hub used by the neighbors of `p`, not by `p` itself. -/
def oppositeHub : C.X ⊕ C.Z → V := Sum.elim (fun _ => C.v) (fun _ => C.u)

theorem adj_oppositeHub {p q} (h : C.graph.Adj p q) : G.Adj (C.oppositeHub p) (C.color q) := by
  rcases p with x | z <;> rcases q with x' | z'
  exacts [False.elim h, (C.bv z').symm, C.ua x', False.elim h]

/-- An inner light pair, across a central edge. -/
theorem inner_light {p q} (h : C.graph.Adj p q) :
    (common G (C.vertex p) (C.color q)).card < M := by
  rcases p with x | z <;> rcases q with x' | z'
  · exact False.elim h
  · exact (C.good (x,z') h).2.2 2
  · have he : common G (z : V) (C.a x') = common G (C.a x') z := by ext; simp [and_comm]
    change (common G (z : V) (C.a x')).card < M
    rw [he]; exact (C.good (x',z) h).2.2 1
  · exact False.elim h

/-- In any fixed core neighborhood there are at most `M` neighbors of a given
midpoint color. Nonempty color classes actually have size `< M`. -/
theorem card_color_le [DecidableRel C.graph.Adj] [DecidableEq V] (p) (k : V) :
    ((C.graph.neighborFinset p).filter (fun q => C.color q = k)).card ≤ M := by
  classical
  let N := (C.graph.neighborFinset p).filter (fun q => C.color q = k)
  rcases N.eq_empty_or_nonempty with he | ⟨q,hq⟩
  · change N.card ≤ M; simp [he]
  have unpack {t} (ht : t ∈ N) : C.graph.Adj p t ∧ C.color t = k :=
    (mem_filter.mp ht).imp_left (C.graph.mem_neighborFinset p t).mp
  obtain ⟨hpq, hk⟩ := unpack hq
  have light := C.inner_light hpq
  rw [hk] at light
  exact (card_le_card_of_injOn C.vertex (t := common G (C.vertex p) k) (fun t ht =>
    let ⟨hpt, htk⟩ := unpack ht
    mem_common.mpr ⟨(C.adj_vertex hpt).symm, htk ▸ C.adj_color t⟩) C.vertex_injective.injOn).trans light.le

/-! ### Transfer of general locally bounded conflicts -/

/-- At least one of `q`'s two features conflicts with `k`. -/
def Hits (R : V → V → Prop) (q : C.X ⊕ C.Z) (k : V) : Prop :=
  R (C.vertex q) k ∨ R (C.color q) k

/-- The relation induced by any of the four possible feature conflicts. -/
def Conflict (R : V → V → Prop) (q p : C.X ⊕ C.Z) : Prop :=
  C.Hits R q (C.vertex p) ∨ C.Hits R q (C.color p)

theorem conflict_refl {R : V → V → Prop} (h : ∀ t, R t t) (p) : C.Conflict R p p :=
  .inl (.inl (h _))

theorem conflict_symm {R : V → V → Prop} (h : ∀ {i j}, R i j → R j i) {p q}
    (hpq : C.Conflict R p q) : C.Conflict R q p := by
  rcases hpq with (h₁ | h₂) | (h₃ | h₄)
  exacts [.inl (.inl (h h₁)), .inr (.inl (h h₂)), .inl (.inr (h h₃)), .inr (.inr (h h₄))]

/-- A graph-local bound (a uniform bound in *every* neighborhood, for *every*
fixed obstacle, not just for obstacles adjacent to the center). -/
noncomputable def localSet {W : Type*} [Fintype W] (H : SimpleGraph W) (P : W → Prop) (p : W) : Finset W :=
  open Classical in univ.filter fun q => H.Adj p q ∧ P q

@[simp] theorem mem_localSet {W : Type*} [Fintype W] {H : SimpleGraph W} {P : W → Prop} {p q} :
    q ∈ localSet H P p ↔ H.Adj p q ∧ P q := by classical simp [localSet]

theorem localSet_eq_filter {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (P : W → Prop) [DecidablePred P] (p) : localSet H P p = (H.neighborFinset p).filter P := by
  ext; simp

private theorem card_localSet_or_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    (P Q : W → Prop) (p) : (localSet H (fun q => P q ∨ Q q) p).card ≤
      (localSet H P p).card + (localSet H Q p).card := by
  classical
  have he : localSet H (fun q => P q ∨ Q q) p = localSet H P p ∪ localSet H Q p := by
    ext; simp [and_or_left]
  rw [he]; apply card_union_le

/-- Uniform bound per fixed *host* feature. The endpoint contribution is `s`;
for the midpoint contribution the eligible colors all lie in *one hub
neighborhood*, and each contributes at most `M`. -/
theorem card_hits_le (R : V → V → Prop) {s : ℕ}
    (hR : ∀ y k, (localSet G (R · k) y).card ≤ s) (p : C.X ⊕ C.Z) (k : V) :
    (localSet C.graph (fun q => C.Hits R q k) p).card ≤ s*(1+M) := by
  classical
  let A := localSet C.graph (fun q => R (C.vertex q) k) p
  let B := localSet C.graph (fun q => R (C.color q) k) p
  have hA : A.card ≤ s := (card_le_card_of_injOn C.vertex (t := localSet G (R · k) (C.vertex p))
    (fun q hq => mem_localSet.mpr ((mem_localSet.mp hq).imp_left (fun h => C.adj_vertex h)))
    C.vertex_injective.injOn).trans (hR _ _)
  let T := localSet G (R · k) (C.oppositeHub p)
  have hBT (q) (hq : q ∈ B) : C.color q ∈ T :=
    mem_localSet.mpr ((mem_localSet.mp hq).imp_left (fun h => C.adj_oppositeHub h))
  have hB : B.card ≤ M * T.card := by
    apply card_le_mul_card_image_of_maps_to hBT
    intro c _
    apply le_trans (card_le_card ?_) (C.card_color_le p c)
    apply filter_subset_filter
    intro q hq; exact (C.graph.mem_neighborFinset p q).mpr (mem_localSet.mp hq).1
  calc
    _ ≤ A.card + B.card := card_localSet_or_le C.graph _ _ p
    _ ≤ s + M*s := Nat.add_le_add hA (hB.trans (Nat.mul_le_mul_left _ (hR _ _)))
    _ = _ := by ring

/-- The full transfer bound for an arbitrary relation. It does not itself
require symmetry, reflexivity, or cleanliness: those are preserved separately
by `conflict_symm`, `conflict_refl` and the original-path certificate in `extract`. -/
theorem card_conflict_le (R : V → V → Prop) {s : ℕ}
    (hR : ∀ y k, (localSet G (R · k) y).card ≤ s) (p t : C.X ⊕ C.Z) :
    (localSet C.graph (fun q => C.Conflict R q t) p).card ≤ 2*s*(1+M) := by
  calc
    _ ≤ _ := card_localSet_or_le C.graph _ _ p
    _ ≤ s*(1+M) + s*(1+M) := Nat.add_le_add (C.card_hits_le R hR p (C.vertex t))
      (C.card_hits_le R hR p (C.color t))
    _ = _ := by ring

/-- The two hubs and both features of one (possibly arbitrary) core vertex. -/
def arm (p : C.X ⊕ C.Z) : Fin 4 → V := ![C.u, C.v, C.vertex p, C.color p]

/-- A supported endpoint is on a certified edge. Consequently, inside either arm,
all features are compatible with one another and with *both* hubs, not merely
with the near hub. Pairs of features on different arms are tested by `Conflict`. -/
theorem clean_arm {R : V → V → Prop} (h : ∀ e ∈ C.J, Clean R (C.path e.1 e.2))
    (p : C.X ⊕ C.Z) : Clean R (C.arm p) := by
  rcases p with x | z
  · obtain ⟨z, hxz⟩ := C.usedX x
    let f : Fin 4 → Fin 6 := ![0,5,2,1]
    have he : C.arm (.inl x) = C.path x z ∘ f := by funext i; fin_cases i <;> rfl
    rw [he]; exact (h (x,z) hxz).comp (by decide : Injective f)
  · obtain ⟨x, hxz⟩ := C.usedZ z
    let f : Fin 4 → Fin 6 := ![0,5,3,4]
    have he : C.arm (.inr z) = C.path x z ∘ f := by funext i; fin_cases i <;> rfl
    rw [he]; exact (h (x,z) hxz).comp (by decide : Injective f)

end Core

/-- Conflict-preserving version of `extract`. No equivalence-relation assumption
is needed. For symmetric/reflexive input the induced relation is again
symmetric/reflexive (`Core.conflict_symm`, `Core.conflict_refl`). -/
theorem extract_clean [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {M D s : ℕ}
    (Ω : Finset (Fin 6 → V)) (hne : Ω.Nonempty) (hg : ∀ w ∈ Ω, Good G M w)
    (hmax : ∀ y, G.degree y ≤ D) (R : V → V → Prop) (hclean : ∀ w ∈ Ω, Clean R w)
    (hR : ∀ y k, (Core.localSet G (R · k) y).card ≤ s) :
    ∃ C : Core G M, (∀ e ∈ C.J, C.path e.1 e.2 ∈ Ω) ∧ C.X.card + C.Z.card ≤ 2*D^2 ∧
      Ω.card ≤ (6^6 * (Fintype.card V)^2 * M^2) * C.J.card ∧
      (∀ p, Clean R (C.arm p)) ∧
      ∀ p t, (Core.localSet C.graph (fun q => C.Conflict R q t) p).card ≤ 2*s*(1+M) := by
  obtain ⟨C, hcert, hsize, hcount⟩ := extract G Ω hne hg hmax
  exact ⟨C, hcert, hsize, hcount, C.clean_arm (fun e he => hclean _ (hcert e he)), C.card_conflict_le R hR⟩

end Erdos571.HookCore
