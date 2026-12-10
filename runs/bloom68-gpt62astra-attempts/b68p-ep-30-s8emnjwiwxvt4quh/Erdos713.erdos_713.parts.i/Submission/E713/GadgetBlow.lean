import Submission.E713.Gadget

/-!
# Copies of the saturated-witness gadget in full five-fold blow-ups

In a linear base an eight-arm fan occupies every spare slot in the two center fibers.
This aligns the bottom pins and then the right parent pairs. In the other direction we
only need large degrees at active vertices, not linearity.
-/

open SimpleGraph Finset

namespace E713
namespace Gadget

variable {V : Type*} {B : SimpleGraph V}

private def fiber (v : V) : Finset (V × Fin 5) :=
  univ.map ⟨Prod.mk v, fun _ _ h => (Prod.mk.inj h).2⟩

@[simp] private theorem mem_fiber {z : V × Fin 5} {v : V} : z ∈ fiber v ↔ z.1 = v := by
  rcases z with ⟨w,i⟩
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := mem_map.mp h
    exact (congrArg Prod.fst hj).symm
  · rintro rfl
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩

/-- The two center fibers of a saturated fan have no room for an outside vertex. -/
theorem fan8_saturated (lin : Linear B) {a c z : V × Fin 5} (F : FanAt (blow B 5) 8 a c)
    (hz : z.1 = a.1 ∨ z.1 = c.1) : z = a ∨ z = c ∨ ∃ p, F.inner p = z := by
  classical
  have hit (i : Fin 8) : ∃ e : Bool,
      (F.inner (i,e)).1 = a.1 ∨ (F.inner (i,e)).1 = c.1 := by
    rcases lin (F.path i).1 F.adj (F.path i).2.1.symm (F.path i).2.2 with h | h
    · exact ⟨true, Or.inl h.symm⟩
    · exact ⟨false, Or.inr h⟩
  choose e he using hit
  let m : Fin 8 ↪ V × Fin 5 := ⟨fun i => F.inner (i,e i), fun _ _ h =>
    (Prod.mk.inj (F.inner.injective h)).1⟩
  let M := univ.map m
  have ha : a ∉ M := fun h => by
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact (F.fresh (i,e i)).1 hi
  have hc : c ∉ M := fun h => by
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact (F.fresh (i,e i)).2 hi
  have hsub : insert a (insert c M) ⊆ fiber a.1 ∪ fiber c.1 := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    rw [mem_union, mem_fiber, mem_fiber]
    exact he i
  have eq := Finset.eq_of_subset_of_card_le hsub (by
    apply (card_union_le _ _).trans
    rw [card_insert_of_notMem (by simp [F.adj.ne, ha]), card_insert_of_notMem hc]
    simp [M, fiber])
  have hz' : z ∈ insert a (insert c M) := by simpa [eq] using hz
  rcases mem_insert.mp hz' with h | h
  · exact Or.inl h
  rcases mem_insert.mp h with h | h
  · exact Or.inr (Or.inl h)
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  exact Or.inr (Or.inr ⟨(i,e i),hi⟩)

/-- Two terminals of any bottom pin project to the same base vertex. -/
theorem PinAt.aligned (lin : Linear B) {u x : V × Fin 5} (P : PinAt (blow B 5) u x) :
    u.1 = x.1 := by
  refine (lin (P.square false false) (P.square false true) (P.square true false)
    (P.square true true)).resolve_right ?_
  intro hab
  rcases fan8_saturated lin P.fan (z := P.inside .b) (Or.inl hab.symm) with h | h | ⟨⟨i,e⟩,h⟩
  · exact PinV.noConfusion (P.inside.injective h)
  · exact PinV.noConfusion (P.inside.injective h)
  · exact PinV.noConfusion (P.inside.injective h : PinV.arm i e = .b)

/-- In a P⁺ every child pair is aligned. If the parents had distinct base labels,
all six children would lie over their unique common neighbor. -/
theorem PlusAt.aligned (lin : Linear B) {y v : V × Fin 5} (P : PlusAt (blow B 5) y v) :
    y.1 = v.1 := by
  have pair (i : Fin 3) : (P.children (i,false)).1 = (P.children (i,true)).1 :=
    (P.pins i).aligned lin
  have h₀ (i : Fin 3) : B.Adj y.1 (P.children (i,false)).1 := P.spoke i false
  have h₁ (i : Fin 3) : B.Adj v.1 (P.children (i,false)).1 := by
    rw [pair]
    exact P.spoke i true
  by_contra hn
  have all (i : Fin 3) : (P.children (i,false)).1 = (P.children (0,false)).1 :=
    (lin (h₀ i) (h₀ 0) (h₁ i) (h₁ 0)).resolve_left hn
  have all' (z : Fin 3 × Bool) : (P.children z).1 = (P.children (0,false)).1 := by
    rcases z with ⟨i, _ | _⟩
    · exact all i
    · exact (pair i).symm.trans (all i)
  have impossible := Fintype.card_le_of_injective (fun z => (P.children z).2)
    (fun z z' h => P.children.injective (Prod.ext ((all' z).trans (all' z').symm) h))
  norm_num [Fintype.card_prod] at impossible

/-- All five ports of each role are aligned. -/
theorem ports_aligned (lin : Linear B) (f : Copy H (blow B 5)) (d : Role) (p : Fin 5) :
    (f (frame (port d p))).1 = (f (frame (port d 0))).1 := by
  refine Fin.cases rfl (fun j => ?_) p
  cases d with
  | inl l => exact ((pinOfCopy f (.inl (l,j))).aligned lin).symm
  | inr r => exact ((plusOfCopy f r j).aligned lin).symm

/-- The port slots give a permutation of the five slots over the projected pivot. -/
theorem ports_fill (lin : Linear B) (f : Copy H (blow B 5)) (d : Role) :
    Function.Bijective (fun p => (f (frame (port d p))).2) := by
  have inj : Function.Injective (fun p => (f (frame (port d p))).2) := by
    intro i j h
    have hh := f.injective (Prod.ext ((ports_aligned lin f d i).trans (ports_aligned lin f d j).symm) h)
    exact (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj hh))).2
  exact ⟨inj, Finite.surjective_of_injective inj⟩

/-- Project a copy by taking the first coordinate of the pivot of each role. -/
def projectCopy (lin : Linear B) (f : Copy H (blow B 5)) : Copy D B := by
  let π (d : Role) := (f (frame (port d 0))).1
  have cross (l r) (inc : incD l r) : B.Adj (π (.inl l)) (π (.inr r)) := by
    change B.Adj (f (frame (port (.inl l) 0))).1 (f (frame (port (.inr r) 0))).1
    rw [← ports_aligned lin f (.inl l) (leftSlot l r).succ,
      ← ports_aligned lin f (.inr r) (rightSlot l r).succ]
    exact (requirementsOfCopy f).matching l r inc
  refine ⟨⟨π, ?_⟩, ?_⟩
  · rintro (l|r) (l'|r') h
    · exact h.elim
    · exact cross l r' h
    · exact (cross l' r h).symm
    · exact h.elim
  · intro d d' h
    obtain ⟨i,hi⟩ := (ports_fill lin f d).2 (f (frame (port d' 0))).2
    have hh := f.injective (Prod.ext ((ports_aligned lin f d i).trans h) hi)
    exact (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj hh))).1

end Gadget

/-- A full five-fold blow-up of a linear base avoiding the non-Fano graph is gadget-free. -/
theorem H_free_blow {V : Type*} {B : SimpleGraph V} (lin : Linear B) (hD : D.Free B) :
    H.Free (blow B 5) := fun ⟨f⟩ => hD ⟨Gadget.projectCopy lin f⟩

namespace Gadget

/- ### A labeled template for the lift

In addition to the old roles there is one base vertex per child pair. At a bottom pin
we reserve `a,b,c` and eight leaves. The first four arms use four extra slots of `a`,
the last four use four extra slots of `c`.
-/

private abbrev FrameBase := Role ⊕ ChildKey
private inductive PinBase where
  | a | b | c | leaf (i : Fin 8)
  deriving DecidableEq
private abbrev Base := FrameBase ⊕ (BottomKey × PinBase)

private def root : BottomKey → FrameBase
  | .inl (l,_) => .inl (.inl l)
  | .inr k => .inr k

private def frameClone : FrameV → FrameBase × Fin 5
  | .inl (r,p) => (.inl r, p)
  | .inr (k,e) => (.inr k, pick 0 1 e)

private theorem frameClone_inj : Function.Injective frameClone := by
  rintro (⟨r,i⟩|⟨k,e⟩) (⟨r',i'⟩|⟨k',e'⟩) h
  · simpa [frameClone] using h
  · simp [frameClone] at h
  · simp [frameClone] at h
  · cases e <;> cases e' <;> simp_all [frameClone, pick]

private def pinClone : PinV → PinBase × Fin 5
  | .a => (.a, 0)
  | .b => (.b, 0)
  | .c => (.c, 0)
  | .arm i false => if i.val < 4 then (.leaf i, 0) else (.c, (Fin.ofNat 4 i.val).succ)
  | .arm i true => if i.val < 4 then (.a, (Fin.ofNat 4 i.val).succ) else (.leaf i, 0)

private theorem pinClone_inj : Function.Injective pinClone := by
  intro x y
  exact (show ∀ x y, pinClone x = pinClone y → x = y by decide) x y

private def clone : HV → Base × Fin 5
  | .inl z => (.inl (frameClone z).1, (frameClone z).2)
  | .inr (k,q) => (.inr (k,(pinClone q).1), (pinClone q).2)

private theorem clone_inj : Function.Injective clone := by
  rintro (z|⟨k,q⟩) (z'|⟨k',q'⟩) h
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact congrArg Sum.inl (frameClone_inj (Prod.ext (Sum.inl.inj h₁) h₂))
  · simp [clone] at h
  · simp [clone] at h
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨rfl,h₃⟩ := Prod.mk.inj (Sum.inr.inj h₁)
    exact congrArg (site k) (pinClone_inj (Prod.ext h₃ h₂))

variable {V : Type*} {B : SimpleGraph V}

private def place (lab : Base ↪ V) : HV ↪ V × Fin 5 where
  toFun v := (lab (clone v).1, (clone v).2)
  inj' _ _ h := clone_inj (Prod.ext (lab.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)

private def hub (i : Fin 8) : PinBase := if i.val < 4 then .a else .c

/-- Specification of the base labels, before taking any clone slots. -/
private structure Layout (B : SimpleGraph V) (f : Copy D B) where
  lab : Base ↪ V
  role : ∀ d, lab (.inl (.inl d)) = f d
  childAdj : ∀ k : ChildKey, B.Adj (lab (.inl (.inl (.inr k.1)))) (lab (.inl (.inr k)))
  witnessAdj : ∀ k w, B.Adj (lab (.inl (root k))) (lab (.inr (k, pick .a .b w)))
  center : ∀ k, B.Adj (lab (.inr (k,.a))) (lab (.inr (k,.c)))
  leaves : ∀ k i, B.Adj (lab (.inr (k,hub i))) (lab (.inr (k,.leaf i)))

private def Layout.copy {f : Copy D B} (L : Layout B f) : Copy H (blow B 5) := by
  apply copyOfRequirements (place L.lab)
  constructor
  · intro l r h
    change B.Adj (L.lab (.inl (.inl (.inl l)))) (L.lab (.inl (.inl (.inr r))))
    rw [L.role, L.role]
    exact f.toHom.map_adj (show D.Adj (.inl l) (.inr r) from h)
  · intro k e
    exact L.childAdj k
  · intro k e w
    have h := L.witnessAdj k w
    cases k <;> cases w <;> exact h
  · exact L.center
  · intro k i
    let q (z : PinV) := L.lab (.inr (k,(pinClone z).1))
    change B.Adj (q .a) (q (.arm i false)) ∧ B.Adj (q (.arm i false)) (q (.arm i true)) ∧
      B.Adj (q (.arm i true)) (q .c)
    have h := L.leaves k i
    by_cases hi : i.val < 4
    · simp only [q, pinClone, hub, if_pos hi] at h ⊢
      exact ⟨h, h.symm, L.center k⟩
    · simp only [q, pinClone, hub, if_neg hi] at h ⊢
      exact ⟨L.center k, h, h.symm⟩

private theorem Layout.copy_port {f : Copy D B} (L : Layout B f) (d : Role) (p : Fin 5) :
    L.copy (frame (port d p)) = (f d,p) := Prod.ext (L.role d) rfl

/- ### Placing the base labels while avoiding all previous choices -/

variable [∀ v, Fintype (B.neighborSet v)]

/-- Extend an injective placement by attaching labeled leaves. Each parent's neighbor
set, after reserving the old labels, has enough room for *all* the new leaves. -/
private theorem growLayer {A T : Type*} [Fintype A] [Fintype T] (f : A ↪ V) (par : T → A)
    (act : ∀ a, 0 < B.degree (f a))
    (deg : ∀ t, Fintype.card A + Fintype.card T ≤ B.degree (f (par t))) :
    ∃ g : A ⊕ T ↪ V, (∀ a, g (.inl a) = f a) ∧ (∀ t, B.Adj (f (par t)) (g (.inr t))) ∧
      ∀ a, 0 < B.degree (g a) := by
  classical
  let old := univ.map f
  let S (t : T) := B.neighborFinset (f (par t)) \ old
  have big (t : T) : Fintype.card T ≤ (S t).card := by
    apply le_trans _ (le_card_sdiff old (B.neighborFinset (f (par t))))
    simp only [old, card_map, card_univ, card_neighborFinset_eq_degree]
    have := deg t
    omega
  obtain ⟨x, inj, hx⟩ := (all_card_le_biUnion_card_iff_existsInjective' S).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨t,ht⟩
    · simp
    · exact (s.card_le_univ.trans (big t)).trans (card_le_card (subset_biUnion_of_mem S ht)))
  have fresh (t : T) (a : A) : x t ≠ f a := fun h => (mem_sdiff.mp (hx t)).2
    (mem_map.mpr ⟨a, mem_univ _, h.symm⟩)
  have edge (t : T) : B.Adj (f (par t)) (x t) := (B.mem_neighborFinset _ _).mp (mem_sdiff.mp (hx t)).1
  let g : A ⊕ T ↪ V := ⟨Sum.elim f x, by
    rintro (a|t) (a'|t') h
    · exact congrArg Sum.inl (f.injective h)
    · exact (fresh t' a h.symm).elim
    · exact (fresh t a' h).elim
    · exact congrArg Sum.inr (inj h)⟩
  refine ⟨g, fun _ => rfl, edge, ?_⟩
  rintro (a|t)
  · exact act a
  · exact (edge t).degree_pos_right

private abbrev Stage₂ := FrameBase ⊕ (BottomKey × Bool)
private abbrev Stage₃ := Stage₂ ⊕ BottomKey
private abbrev Stage₄ := Stage₃ ⊕ (BottomKey × Fin 8)

private def layer : Base → Stage₄
  | .inl z => .inl (.inl (.inl z))
  | .inr (k,.a) => .inl (.inl (.inr (k,false)))
  | .inr (k,.b) => .inl (.inl (.inr (k,true)))
  | .inr (k,.c) => .inl (.inr k)
  | .inr (k,.leaf i) => .inr (k,i)

private theorem layer_inj : Function.Injective layer := by
  rintro (z|⟨k,p⟩) (z'|⟨k',p'⟩) h
  · simpa [layer] using h
  · cases p' <;> simp [layer] at h
  · cases p <;> simp [layer] at h
  · cases p <;> cases p' <;> simp_all [layer]

private def leafPar (z : BottomKey × Fin 8) : Stage₃ :=
  if z.2.val < 4 then .inl (.inr (z.1,false)) else .inr z.1

private theorem layer_sizes : Fintype.card Role + Fintype.card ChildKey ≤ 1620 ∧
    Fintype.card FrameBase + Fintype.card (BottomKey × Bool) ≤ 1620 ∧
    Fintype.card Stage₂ + Fintype.card BottomKey ≤ 1620 ∧
    Fintype.card Stage₃ + Fintype.card (BottomKey × Fin 8) ≤ 1620 := by
  norm_num [Stage₃, Stage₂, FrameBase, BottomKey, Role, ChildKey, Fintype.card_sum, Fintype.card_prod]

theorem role_has_neighbor (d : Role) : ∃ d', D.Adj d d' := by
  cases d with
  | inl l =>
    obtain ⟨r,h⟩ := (show ∀ l, ∃ r, incD l r by decide) l
    exact ⟨.inr r, h⟩
  | inr r =>
    obtain ⟨l,h⟩ := (show ∀ r, ∃ l, incD l r by decide) r
    exact ⟨.inl l, h⟩

private theorem existsLayout (f : Copy D B) (deg : ∀ v, 0 < B.degree v → 1619 < B.degree v) :
    Nonempty (Layout B f) := by
  have act₀ (d : Role) : 0 < B.degree (f.toEmbedding d) := by
    obtain ⟨_,h⟩ := role_has_neighbor d
    exact (f.toHom.map_adj h).degree_pos_left
  have grow {A T : Type} [Fintype A] [Fintype T] (g : A ↪ V) (par : T → A)
      (live : ∀ a, 0 < B.degree (g a)) (size : Fintype.card A + Fintype.card T ≤ 1620) :=
    growLayer g par live (fun t => size.trans (deg (g (par t)) (live (par t))))
  obtain ⟨g₁, keep₁, att₁, act₁⟩ := grow (A := Role) (T := ChildKey) f.toEmbedding
    (fun k : ChildKey => .inr k.1) act₀ layer_sizes.1
  obtain ⟨g₂, keep₂, att₂, act₂⟩ := grow (A := FrameBase) (T := BottomKey × Bool) g₁
    (fun z : BottomKey × Bool => root z.1) act₁ layer_sizes.2.1
  obtain ⟨g₃, keep₃, att₃, act₃⟩ := grow (A := Stage₂) (T := BottomKey) g₂
    (fun k : BottomKey => .inr (k,false)) act₂ layer_sizes.2.2.1
  obtain ⟨g₄, keep₄, att₄, _⟩ := grow (A := Stage₃) (T := BottomKey × Fin 8) g₃ leafPar act₃ layer_sizes.2.2.2
  let lab : Base ↪ V := ⟨fun v => g₄ (layer v), g₄.injective.comp layer_inj⟩
  have eval (v : Base) : lab v = g₄ (layer v) := rfl
  refine ⟨{ lab := lab, role := ?_, childAdj := ?_, witnessAdj := ?_, center := ?_, leaves := ?_ }⟩
  · intro d
    simp only [eval, layer, keep₄, keep₃, keep₂, keep₁]
    rfl
  · intro k
    simpa only [eval, layer, keep₄, keep₃, keep₂, keep₁] using att₁ k
  · intro k w
    cases w
    · simpa only [eval, layer, keep₄, keep₃, keep₂, pick] using att₂ (k,false)
    · simpa only [eval, layer, keep₄, keep₃, keep₂, pick] using att₂ (k,true)
  · intro k
    simpa only [eval, layer, keep₄, keep₃] using att₃ k
  · intro k i
    by_cases h : i.val < 4
    · simpa only [eval, hub, layer, leafPar, if_pos h, keep₄] using att₄ (k,i)
    · simpa only [eval, hub, layer, leafPar, if_neg h, keep₄] using att₄ (k,i)

/-- Lift a given non-Fano copy, with its ports in the prescribed slots over that copy.
The base needs only finite neighbor sets. Isolates are harmless. -/
theorem liftWithPorts (f : Copy D B) (deg : ∀ v, 0 < B.degree v → 1619 < B.degree v) :
    ∃ F : Copy H (blow B 5), ∀ d p, F (frame (port d p)) = (f d,p) := by
  obtain ⟨L⟩ := existsLayout f deg
  exact ⟨L.copy, L.copy_port⟩

end Gadget

/-- The converse to projection does not require linearity. The degree bound accounts for
all 1,620 base labels of the template (including the old roles). -/
theorem H_contained_blow {V : Type*} {B : SimpleGraph V} [∀ v, Fintype (B.neighborSet v)]
    (hD : D ⊑ B) (deg : ∀ v, 0 < B.degree v → 1619 < B.degree v) : H ⊑ blow B 5 := by
  obtain ⟨f⟩ := hD
  obtain ⟨F,_⟩ := Gadget.liftWithPorts f deg
  exact ⟨F⟩

/-- A convenient form for peeling with the coarser cutoff `2 * v(H)` in the notes. -/
theorem D_free_of_H_free_blow {V : Type*} {B : SimpleGraph V} [∀ v, Fintype (B.neighborSet v)]
    (hf : H.Free (blow B 5)) (deg : ∀ v, 0 < B.degree v → 2 * Fintype.card HV < B.degree v) :
    D.Free B := fun hD => hf (H_contained_blow hD (fun v h => by
      have := deg v h
      rw [card_HV] at this
      omega))

end E713
