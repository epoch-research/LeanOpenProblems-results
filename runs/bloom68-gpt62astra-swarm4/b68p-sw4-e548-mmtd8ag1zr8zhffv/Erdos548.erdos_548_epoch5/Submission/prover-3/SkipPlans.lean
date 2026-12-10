import Submission.SkipDefs

/-! Rerooting a legal schedule and constructing one for a finite nontrivial tree. -/

namespace SkipTree.Plan

open SimpleGraph

variable {V : Type*}

/-- Roles of a legal plan are all distinct. -/
theorem Legal.nodup {p : Plan V} (hp : Legal p) : p.roles.Nodup := by
  induction hp with
  | seed x y h => simp [h]
  | add hp a z ha hz ih =>
    rw [add_roles]
    exact List.perm_append_comm.nodup_iff.mpr (by simpa using List.nodup_cons.mpr ⟨hz, ih⟩)

/-- Both endpoints of every scheduled edge are already roles in the plan. -/
theorem Legal.edge_mem_roles {p : Plan V} (hp : Legal p) {a b : V} (he : (a,b) ∈ p.edges) :
    a ∈ p.roles ∧ b ∈ p.roles := by
  induction hp with
  | seed x y h =>
    obtain ⟨rfl, rfl⟩ : a = x ∧ b = y := by simpa using he
    simp
  | @add p hp u z hu hz ih =>
    simp only [add_edges, List.mem_append, List.mem_singleton, Prod.mk.injEq] at he
    rcases he with he | ⟨rfl, rfl⟩
    · obtain ⟨ha, hb⟩ := ih he
      simp [ha, hb]
    · simp [hu]

private theorem relRefl (p : Plan V) : Rel p p :=
  ⟨.refl _, .refl _, fun _ _ h => .inl h⟩

private theorem relTrans {p q r : Plan V} (h : Rel p q) (k : Rel q r) : Rel p r where
  roles := h.roles.trans k.roles
  parents := h.parents.trans k.parents
  edges a b he := by
    rcases k.edges a b he with he | he
    · exact h.edges a b he
    · exact (h.edges b a he).symm

private theorem relAdd {p q : Plan V} (h : Rel p q) (a z : V) : Rel (p.add a z) (q.add a z) where
  roles := by simpa only [add_roles] using h.roles.append_right [z]
  parents := by simpa only [add_parents] using h.parents.append_right [a]
  edges u v he := by
    simp only [add_edges, List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he
    · rcases h.edges u v he with e | e
      · exact .inl (.inl e)
      · exact .inr (.inl e)
    · exact .inl (.inr he)

/-- Move the root edge across a new leaf at the second root. The old root edge becomes
     the first attachment, and all old steps can then be replayed in order. -/
private def pivot (p : Plan V) (z : V) : Plan V := ⟨p.y, z, (p.y, p.x) :: p.steps⟩

private theorem mem_pivot_roles (p : Plan V) (z t : V) :
    t ∈ (pivot p z).roles ↔ t ∈ p.roles ∨ t = z := by
  simp only [pivot, roles, List.map_cons, List.mem_cons]
  tauto

private theorem legalPivot {p : Plan V} (hp : Legal p) {z : V} (hz : z ∉ p.roles) :
    Legal (pivot p z) := by
  induction hp with
  | seed x y h =>
    have hx : z ≠ x := fun e => hz (by simp [e])
    have hy : z ≠ y := fun e => hz (by simp [e])
    exact (Legal.seed y z hy.symm).add y x (by simp) (by simp [h, hx.symm])
  | @add p hp a w ha hw ih =>
    simp only [add_roles, List.mem_append, List.mem_singleton, not_or] at hz
    exact (ih hz.1).add a w ((mem_pivot_roles p z a).mpr (.inl ha))
      (fun h => ((mem_pivot_roles p z w).mp h).elim hw (Ne.symm hz.2))

private theorem relPivot (p : Plan V) (z : V) : Rel (p.add p.y z) (pivot p z) where
  roles := by
    rw [add_roles]
    exact (List.perm_append_comm (l₁ := p.roles) (l₂ := [z])).trans
      (List.perm_middle (l₁ := [z, p.x]) (l₂ := p.steps.map Prod.snd) (a := p.y))
  parents := by
    rw [add_parents]
    exact List.perm_append_comm (l₁ := p.parents) (l₂ := [p.y])
  edges a b he := by
    simp only [pivot, edges, List.mem_cons, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hs
    · left; simp
    · right; simp [edges, add]
    · left; simp [edges, add, hs]

/-- Reroot a legal plan at any given role, preserving the multiset of roles, the
multiset of parents (slot owners), and the undirected interpretation of all edges. -/
theorem reroot {p : Plan V} (hp : Legal p) {a : V} (ha : a ∈ p.roles) :
    ∃ q : Plan V, Legal q ∧ q.y = a ∧ Rel p q := by
  induction hp generalizing a with
  | seed x y h =>
    simp at ha
    rcases ha with rfl | rfl
    · refine ⟨seed y a, .seed y a h.symm, rfl, ?_⟩
      refine ⟨List.Perm.swap _ _ [], .refl _, ?_⟩
      intro u v he
      obtain ⟨rfl, rfl⟩ : u = y ∧ v = a := by simpa using he
      exact .inr (by simp)
    · exact ⟨seed x a, .seed x a h, rfl, relRefl _⟩
  | @add p hp b z hb hz ih =>
    simp only [add_roles, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨q, hq, hya, hr⟩ := ih ha
      refine ⟨q.add b z, hq.add b z (hr.roles.mem_iff.mp hb) (fun h => hz (hr.roles.mem_iff.mpr h)),
        hya, relAdd hr b z⟩
    · obtain ⟨q, hq, hyb, hr⟩ := ih hb
      subst b
      exact ⟨pivot q a, legalPivot hq (fun h => hz (hr.roles.mem_iff.mpr h)), rfl,
        relTrans (relAdd hr q.y a) (relPivot q a)⟩

variable {W : Type*}

private def transport (f : V → W) (p : Plan V) : Plan W :=
  ⟨f p.x, f p.y, p.steps.map (Prod.map f f)⟩

private theorem transport_roles (f : V → W) (p : Plan V) :
    (transport f p).roles = p.roles.map f := by
  simp [transport, roles, List.map_map, Function.comp_def]

private theorem transport_edge (f : V → W) {p : Plan V} {x y : V} (h : (x,y) ∈ p.edges) :
    (f x, f y) ∈ (transport f p).edges :=
  List.mem_map_of_mem (f := Prod.map f f) h

private theorem legalTransport (f : V → W) (hf : Function.Injective f) {p : Plan V} (hp : Legal p) :
    Legal (transport f p) := by
  induction hp with
  | seed x y h => exact .seed _ _ (hf.ne h)
  | @add p hp a z ha hz ih =>
    have hadd : transport f (p.add a z) = (transport f p).add (f a) (f z) := by
      simp [add, transport]
    rw [hadd]
    apply ih.add (f a) (f z)
    · rw [transport_roles]; exact List.mem_map_of_mem ha
    · rw [transport_roles]
      intro hm
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hm
      exact hz (hf e ▸ hv)

/-- Delete a leaf, schedule the remaining induced tree, then attach the leaf. In the
base case the remaining vertex and the leaf are the two roots. -/
theorem exists_of_tree {V : Type*} [Finite V] [Nontrivial V] (T : SimpleGraph V) (ht : T.IsTree) :
    ∃ p : Plan V, Legal p ∧ (∀ v, v ∈ p.roles) ∧
      (∀ x y, T.Adj x y → (x,y) ∈ p.edges ∨ (y,x) ∈ p.edges) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨z, hz⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨b, hzb, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
  let S : Set V := {z}ᶜ
  have bmem : b ∈ S := hzb.ne'
  rcases subsingleton_or_nontrivial S with hs | hn
  · have eqb (v : V) (hv : v ≠ z) : v = b :=
      congrArg Subtype.val (@Subsingleton.elim S hs ⟨v, hv⟩ ⟨b, bmem⟩)
    refine ⟨seed b z, .seed _ _ hzb.ne', ?_, ?_⟩
    · intro v
      by_cases hv : v = z
      · simp [hv]
      · simp [eqb v hv]
    · intro x y hxy
      by_cases hx : x = z
      · subst x; right; simp [huniq y hxy]
      · have hy : y = z := by
          by_contra h
          exact hxy.ne ((eqb x hx).trans (eqb y h).symm)
        left; simp [eqb x hx, hy]
  · have hS : (T.induce S).IsTree :=
      ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hz, ht.isAcyclic.induce S⟩
    obtain ⟨p, hp, hall, hedges⟩ := exists_of_tree (T.induce S) hS
    let q := transport ((↑) : S → V) p
    have hq : Legal q := legalTransport _ Subtype.val_injective hp
    have hmem (v : V) (hv : v ≠ z) : v ∈ q.roles := by
      rw [show q.roles = _ from transport_roles _ p]
      exact List.mem_map_of_mem (f := Subtype.val) (hall ⟨v, hv⟩)
    have hnew : z ∉ q.roles := by
      rw [show q.roles = _ from transport_roles _ p]
      intro hm
      obtain ⟨u, _, e⟩ := List.mem_map.mp hm
      exact u.property e
    refine ⟨q.add b z, hq.add b z (hmem b hzb.ne') hnew, ?_, ?_⟩
    · intro v
      by_cases hv : v = z
      · simp [hv]
      · simp [hmem v hv]
    · intro x y hxy
      by_cases hx : x = z
      · subst x; right; simp [huniq y hxy]
      by_cases hy : y = z
      · subst y; left; simp [huniq x hxy.symm]
      let x' : S := ⟨x, hx⟩
      let y' : S := ⟨y, hy⟩
      rcases hedges x' y' hxy with he | he
      · exact .inl <| add_edges _ _ _ ▸ List.mem_append_left _ (transport_edge Subtype.val he)
      · exact .inr <| add_edges _ _ _ ▸ List.mem_append_left _ (transport_edge Subtype.val he)
termination_by Nat.card V
decreasing_by exact Finite.card_subtype_lt (p := (· ∈ S)) (x := z) (by simp [S])

end SkipTree.Plan
