import Submission.RoutingLoads
import Submission.LiftContraction

/-! # Pairing crossing edges and bounding their conflicts

At each vertex outside the cluster, enumerate its neighbors in `A` and pair consecutive
positions. The two slots of a pair index its two original crossing edges. -/

namespace Erdos184.CrossBatch

open SimpleGraph

universe u
variable {V : Type u} {F : SimpleGraph V} {S A W : Finset V}

/-- An oriented pairing of the `A`-crossing edges. `endpoint (i, false)` is the start
and `endpoint (i, true)` is the finish of the two-edge path with center `center i`. -/
structure Pairing (F : SimpleGraph V) (A W : Finset V) where
  subset : A ⊆ W
  independent : ∀ ⦃a b⦄, a ∈ W → b ∈ W → ¬ F.Adj a b
  size : ℕ
  center : Fin size → V
  endpoint : Fin size × Bool → V
  center_outside : ∀ i, center i ∉ W
  endpoint_inside : ∀ s, endpoint s ∈ A
  adj : ∀ s, F.Adj (endpoint s) (center s.1)
  edge_injective : Function.Injective (fun s ↦ s(endpoint s, center s.1))
  leftover : ∀ ⦃z a b⦄, z ∉ W → a ∈ A → b ∈ A → F.Adj a z → F.Adj b z →
    (∀ t, s(endpoint t, center t.1) ≠ s(a, z)) →
    (∀ t, s(endpoint t, center t.1) ≠ s(b, z)) → a = b

private def evenSlot {n : ℕ} (s : Fin (n / 2) × Bool) : Fin n :=
  ⟨2 * s.1.val + s.2.toNat, by
    have h := s.1.isLt
    cases s.2 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

private theorem evenSlot_injective (n : ℕ) : Function.Injective (evenSlot (n := n)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hv : 2 * i.val + a.toNat = 2 * j.val + b.toNat := congrArg Fin.val h
  have hi : i = j := Fin.ext (by cases a <;> cases b <;> simp at hv <;> omega)
  have hb : a = b := by cases a <;> cases b <;> simp_all
  exact Prod.ext hi hb

private theorem exists_evenSlot {n : ℕ} (r : Fin n) (h : r.val < 2 * (n / 2)) :
    ∃ s, evenSlot s = r := by
  let i : Fin (n / 2) := ⟨r.val / 2, by omega⟩
  by_cases hr : r.val % 2 = 0
  · exact ⟨(i, false), Fin.ext (by change 2 * (r.val / 2) + 0 = r.val; omega)⟩
  · exact ⟨(i, true), Fin.ext (by change 2 * (r.val / 2) + 1 = r.val; omega)⟩

/-- Pair all but at most one edge to `A` at each outside vertex. No degree bound is
needed for this step. The ambient vertex type need not be finite. -/
theorem exists_pairing (hF : On F S) (hAW : A ⊆ W)
    (hind : ∀ ⦃a b⦄, a ∈ W → b ∈ W → ¬ F.Adj a b) : Nonempty (Pairing F A W) := by
  classical
  let Z := S \ W
  let N (z : ↥Z) := A.filter (F.Adj (z : V))
  let rank (z : ↥Z) : ↥(N z) ≃ Fin (N z).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let I := Σ z : ↥Z, Fin ((N z).card / 2)
  let E : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let a (t : I × Bool) : V := ((rank t.1.1).symm (evenSlot (t.1.2, t.2))).val
  have ha (t : I × Bool) : a t ∈ A ∧ F.Adj (t.1.1 : V) (a t) :=
    Finset.mem_filter.mp ((rank t.1.1).symm (evenSlot (t.1.2, t.2))).property
  have hz (z : ↥Z) : (z : V) ∉ W := (Finset.mem_sdiff.mp z.property).2
  have he : Function.Injective (fun t : I × Bool ↦ s(a t, (t.1.1 : V))) := by
    rintro ⟨⟨v, i⟩, t⟩ ⟨⟨w, j⟩, r⟩ he
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hvw : v = w := Subtype.ext h2
      subst w
      have hh : evenSlot (i, t) = evenSlot (j, r) :=
        (rank v).symm.injective (Subtype.ext h1)
      have htr := evenSlot_injective _ hh
      obtain rfl := congrArg Prod.fst htr
      obtain rfl := congrArg Prod.snd htr
      rfl
    · exact (hz w (h1 ▸ hAW (ha (⟨v, i⟩, t)).1)).elim
  refine ⟨{
    subset := hAW
    independent := hind
    size := Fintype.card I
    center := fun i ↦ (E i).1.val
    endpoint := fun t ↦ a (E t.1, t.2)
    center_outside := fun i ↦ hz (E i).1
    endpoint_inside := fun t ↦ (ha (E t.1, t.2)).1
    adj := fun t ↦ (ha (E t.1, t.2)).2.symm
    edge_injective := he.comp (Equiv.prodCongr E (Equiv.refl Bool)).injective
    leftover := ?_ }⟩
  intro z x y hzW hx hy hxz hyz hnx hny
  let v : ↥Z := ⟨z, Finset.mem_sdiff.mpr ⟨(hF hxz).2, hzW⟩⟩
  let r (q : V) (hq : q ∈ A) (hqz : F.Adj q z) : Fin (N v).card :=
    rank v ⟨q, Finset.mem_filter.mpr ⟨hq, hqz.symm⟩⟩
  have hlast (q : V) (hq : q ∈ A) (hqz : F.Adj q z)
      (hn : ∀ t : Fin (Fintype.card I) × Bool, s(a (E t.1, t.2), (E t.1).1.val) ≠ s(q, z)) :
      2 * ((N v).card / 2) ≤ (r q hq hqz).val := by
    by_contra! hlt
    obtain ⟨⟨j, t⟩, hj⟩ := exists_evenSlot _ hlt
    let i := E.symm ⟨v, j⟩
    apply hn (i, t)
    simp only [i, Equiv.apply_symm_apply]
    change s(↑((rank v).symm (evenSlot (j, t))), z) = s(q, z)
    rw [hj]
    simp [r]
  have hrx := hlast x hx hxz hnx
  have hry := hlast y hy hyz hny
  have hlx := (r x hx hxz).isLt
  have hly := (r y hy hyz).isLt
  have hr : r x hx hxz = r y hy hyz := Fin.ext (by omega)
  exact congrArg Subtype.val ((rank v).injective hr)

namespace Pairing

variable (p : Pairing F A W)

abbrev x (i : Fin p.size) : V := p.endpoint (i, false)
abbrev y (i : Fin p.size) : V := p.endpoint (i, true)
abbrev z (i : Fin p.size) : V := p.center i
abbrev edge (s : Fin p.size × Bool) : Sym2 V := s(p.endpoint s, p.z s.1)

theorem center_ne_endpoint (i : Fin p.size) (s : Fin p.size × Bool) : p.z i ≠ p.endpoint s :=
  fun h ↦ p.center_outside i (show p.z i ∈ W by rw [h]; exact p.subset (p.endpoint_inside s))

theorem x_ne_y (i : Fin p.size) : p.x i ≠ p.y i := by
  intro h
  have he : p.edge (i, false) = p.edge (i, true) := by
    change s(p.x i, p.z i) = s(p.y i, p.z i)
    rw [h]
  exact Bool.false_ne_true (congrArg Prod.snd (p.edge_injective he))

/-- The original oriented path, before adding its connector. -/
def walk (i : Fin p.size) : F.Walk (p.x i) (p.y i) :=
  .cons (p.adj (i, false)) (.cons (p.adj (i, true)).symm .nil)

@[simp] theorem length_walk (i : Fin p.size) : (p.walk i).length = 2 := rfl

@[simp] theorem support_walk (i : Fin p.size) : (p.walk i).support = [p.x i, p.z i, p.y i] := rfl

theorem endpoint_mem_support (t : Fin p.size × Bool) : p.endpoint t ∈ (p.walk t.1).support := by
  obtain ⟨i, b⟩ := t
  cases b <;> simp [x, y]

theorem center_mem_support (i : Fin p.size) : p.z i ∈ (p.walk i).support := by simp

theorem walk_isPath (i : Fin p.size) : (p.walk i).IsPath := by
  rw [Walk.isPath_def, support_walk]
  simp [(p.center_ne_endpoint i (i, false)).symm, p.center_ne_endpoint i (i, true), p.x_ne_y i]

theorem mem_edgeSet_walk {i : Fin p.size} {e : Sym2 V} :
    e ∈ (p.walk i).edgeSet ↔ ∃ t : Bool, p.edge (i, t) = e := by
  change e ∈ (p.walk i).edges ↔ _
  change e ∈ [s(p.x i, p.z i), s(p.z i, p.y i)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.exists_bool]
  rw [show s(p.z i, p.y i) = p.edge (i, true) from Sym2.eq_swap]
  exact or_congr eq_comm eq_comm

/-- The base paths are edge-disjoint even between different batches. -/
theorem walks_edge_disjoint : Pairwise fun i j ↦ Disjoint (p.walk i).edgeSet (p.walk j).edgeSet := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e hi hj
  obtain ⟨s, hs⟩ := p.mem_edgeSet_walk.mp hi
  obtain ⟨t, ht⟩ := p.mem_edgeSet_walk.mp hj
  exact hij (congrArg Prod.fst (p.edge_injective (hs.trans ht.symm)))

/-- Exactly the original edges that were paired. -/
noncomputable def paired : SimpleGraph V := Routing.usedGraph Finset.univ p.walk

@[simp] theorem mem_edgeSet_paired {e : Sym2 V} : e ∈ p.paired.edgeSet ↔ ∃ t, p.edge t = e := by
  simp only [paired, Routing.mem_edgeSet_usedGraph, Finset.mem_univ, true_and, p.mem_edgeSet_walk]
  exact ⟨fun ⟨i,t,h⟩ ↦ ⟨(i,t),h⟩, fun ⟨⟨i,t⟩,h⟩ ↦ ⟨i,t,h⟩⟩

theorem paired_le_crossGraph : p.paired ≤ Lift.crossGraph F A := by
  rw [← edgeSet_subset_edgeSet]
  intro e he
  obtain ⟨t, rfl⟩ := p.mem_edgeSet_paired.mp he
  exact ⟨p.adj t, Or.inl ⟨p.endpoint_inside t, fun h ↦ p.center_outside t.1 (p.subset h)⟩⟩

theorem paired_le : p.paired ≤ F := p.paired_le_crossGraph.trans (Lift.crossGraph_le F A)

/-- Work remaining after deleting all paired edges, including every non-crossing edge. -/
noncomputable def residual : SimpleGraph V := F \ p.paired

theorem residual_le : p.residual ≤ F := sdiff_le

theorem residual_on (hF : On F S) : On p.residual S := fun _ _ h ↦ hF (p.residual_le h)

theorem residual_independent {v w : V} (hv : v ∈ W) (hw : w ∈ W) :
    ¬ p.residual.Adj v w := fun h ↦ p.independent hv hw (p.residual_le h)

theorem paired_sup_residual : p.paired ⊔ p.residual = F := by
  rw [sup_comm, residual, sdiff_sup_cancel p.paired_le]

theorem paired_residual_disjoint : Disjoint p.paired.edgeSet p.residual.edgeSet := by
  rw [residual, edgeSet_sdiff]
  exact Set.disjoint_left.mpr fun _ h h' ↦ h'.2 h

/-- Removing the paired edges splits the original degree budget, on any finite set. -/
theorem degreeIn_paired_add_residual (T : Finset V) (v : V) :
    CutDense.degreeIn p.paired T v + CutDense.degreeIn p.residual T v = CutDense.degreeIn F T v := by
  classical
  unfold CutDense.degreeIn
  have hd : Disjoint (T.filter (p.paired.Adj v)) (T.filter (p.residual.Adj v)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hres
    exact ((sdiff_adj F p.paired v w).mp (Finset.mem_filter.mp hres).2).2
      (Finset.mem_filter.mp hw).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext w
  constructor
  · intro hw
    rcases Finset.mem_union.mp hw with hp | hr
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, p.paired_le (Finset.mem_filter.mp hp).2⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, p.residual_le (Finset.mem_filter.mp hr).2⟩
  · intro hw
    obtain ⟨ht, ha⟩ := Finset.mem_filter.mp hw
    by_cases hp : p.paired.Adj v w
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, (sdiff_adj _ _ _ _).mpr ⟨ha, hp⟩⟩)

theorem noncross_adj_residual {v w : V} (h : F.Adj v w)
    (hn : ¬ (Lift.crossGraph F A).Adj v w) : p.residual.Adj v w :=
  (sdiff_adj _ _ _ _).mpr ⟨h, fun hp ↦ hn (p.paired_le_crossGraph hp)⟩

/-- At most one residual crossing edge at each outside vertex. In fact this holds
for all vertices: those in `W` have no neighbors in `A` at all. -/
theorem residual_unique {z a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (haz : p.residual.Adj a z) (hbz : p.residual.Adj b z) : a = b := by
  have h₁ := (sdiff_adj F p.paired a z).mp haz
  have h₂ := (sdiff_adj F p.paired b z).mp hbz
  apply p.leftover (fun hz ↦ p.independent (p.subset ha) hz h₁.1) ha hb h₁.1 h₂.1
  · exact fun t ht ↦ h₁.2 (p.mem_edgeSet_paired.mpr ⟨t, ht⟩)
  · exact fun t ht ↦ h₂.2 (p.mem_edgeSet_paired.mpr ⟨t, ht⟩)

theorem residual_degreeIn_le_one (v : V) : CutDense.degreeIn p.residual A v ≤ 1 := by
  classical
  unfold CutDense.degreeIn
  apply Finset.card_le_one_iff.mpr
  intro a d ha hd
  obtain ⟨haA, ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hdA, hd'⟩ := Finset.mem_filter.mp hd
  exact p.residual_unique haA hdA ha'.symm hd'.symm

/-- Edge slots index exactly the paired edges. -/
noncomputable def edgeEquiv : (Fin p.size × Bool) ≃ ↥p.paired.edgeSet :=
  Equiv.ofBijective (fun t ↦ ⟨p.edge t, p.mem_edgeSet_paired.mpr ⟨t, rfl⟩⟩)
    ⟨fun _ _ h ↦ p.edge_injective (congrArg Subtype.val h),
      fun e ↦ by obtain ⟨t, ht⟩ := p.mem_edgeSet_paired.mp e.property; exact ⟨t, Subtype.ext ht⟩⟩

theorem edgeCount_paired : edgeCount p.paired = 2 * p.size := by
  rw [edgeCount, ← Nat.card_coe_set_eq, ← Nat.card_congr p.edgeEquiv]
  simp [Nat.card_eq_fintype_card, mul_comm]

private theorem finite_edgeSet_of_on (hF : On F S) : F.edgeSet.Finite := by
  classical
  apply (Finset.finite_toSet ((S.product S).image (fun t ↦ s(t.1, t.2)))).subset
  intro e
  induction e using Sym2.inductionOn with
  | _ v w =>
    intro h
    obtain ⟨hv, hw⟩ := hF (F.mem_edgeSet.mp h)
    exact Finset.mem_image.mpr ⟨(v,w), Finset.mem_product.mpr ⟨hv,hw⟩, rfl⟩

theorem two_mul_size_le_crossGraph (hF : On F S) :
    2 * p.size ≤ edgeCount (Lift.crossGraph F A) := by
  rw [← p.edgeCount_paired]
  exact Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr p.paired_le_crossGraph)
    ((finite_edgeSet_of_on hF).subset (edgeSet_subset_edgeSet.mpr (Lift.crossGraph_le F A)))

theorem two_mul_size_le_cluster (hF : On F S) :
    2 * p.size ≤ edgeCount (Lift.crossGraph F W) := by
  rw [← p.edgeCount_paired]
  refine Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr (p.paired_le_crossGraph.trans ?_))
    ((finite_edgeSet_of_on hF).subset (edgeSet_subset_edgeSet.mpr (Lift.crossGraph_le F W)))
  exact Lift.crossGraph_le_of_subset p.subset p.independent

open Classical in
/-- At a fixed good vertex, endpoint slots are assigned different paired neighbors. -/
noncomputable def endpointSlotEmbedding (hF : On F S) (v : V) :
    {t : Fin p.size × Bool // p.endpoint t = v} ↪ ↥(S.filter (p.paired.Adj v)) := by
  classical
  refine ⟨(fun t ↦ ⟨p.z t.val.1, Finset.mem_filter.mpr ⟨(hF (p.adj t.val)).2, by
    apply (congrArg (fun x ↦ p.paired.Adj x (p.z t.val.1)) t.property).mp
    exact p.paired.mem_edgeSet.mp (p.mem_edgeSet_paired.mpr ⟨t.val, rfl⟩)⟩⟩), ?_⟩
  intro a b h
  apply Subtype.ext
  apply p.edge_injective
  change s(p.endpoint a.val, p.z a.val.1) = s(p.endpoint b.val, p.z b.val.1)
  have hz : p.z a.val.1 = p.z b.val.1 :=
    congrArg (fun j : ↥(S.filter (p.paired.Adj v)) ↦ j.val) h
  rw [a.property, b.property, hz]

open Classical in
private noncomputable def centerClass (v : V) : Finset (Fin p.size) :=
  Finset.univ.filter fun i ↦ p.z i = v

open Classical in
private noncomputable def endpointClass (v : V) : Finset (Fin p.size) :=
  Finset.univ.filter fun i ↦ p.x i = v ∨ p.y i = v

private theorem card_centerClass (v : V) : (p.centerClass v).card ≤ W.card / 2 := by
  classical
  let f (t : ↥(p.centerClass v) × Bool) : ↥A :=
    ⟨p.endpoint (t.1.val, t.2), p.endpoint_inside (t.1.val, t.2)⟩
  have hmem (i : ↥(p.centerClass v)) : p.z i.val = v := (Finset.mem_filter.mp i.property).2
  have hf : Function.Injective f := by
    intro a b h
    have he : p.edge (a.1.val, a.2) = p.edge (b.1.val, b.2) := by
      change s(p.endpoint (a.1.val, a.2), p.z a.1.val) =
        s(p.endpoint (b.1.val, b.2), p.z b.1.val)
      rw [hmem a.1, hmem b.1, show p.endpoint (a.1.val, a.2) = p.endpoint (b.1.val, b.2) from
        congrArg Subtype.val h]
    have ht := p.edge_injective he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst ht))
      (congrArg (fun t : Fin p.size × Bool ↦ t.2) ht)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hc
  have hAW := Finset.card_le_card p.subset
  omega

private theorem card_endpointClass (hF : On F S) (v : V) :
    (p.endpointClass v).card ≤ CutDense.degreeIn F S v := by
  classical
  let t (i : ↥(p.endpointClass v)) := (i.val, if p.x i.val = v then false else true)
  have ht (i : ↥(p.endpointClass v)) : p.endpoint (t i) = v := by
    have hi := (Finset.mem_filter.mp i.property).2
    by_cases h : p.x i.val = v
    · simp [t, h]
    · simpa only [t, if_neg h] using hi.resolve_left h
  let f (i : ↥(p.endpointClass v)) := p.endpointSlotEmbedding hF v ⟨t i, ht i⟩
  have hf : Function.Injective f := by
    intro a b h
    have hab := (p.endpointSlotEmbedding hF v).injective h
    exact Subtype.ext (congrArg (fun j : {s : Fin p.size × Bool // p.endpoint s = v} ↦ j.val.1) hab)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hc
  refine hc.trans (Finset.card_le_card ?_)
  intro w hw
  obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hs, p.paired_le ha⟩

/-- Two distinct base paths conflict exactly when they share a vertex. -/
def conflict : SimpleGraph (Fin p.size) where
  Adj i j := i ≠ j ∧ ∃ v, v ∈ (p.walk i).support ∧ v ∈ (p.walk j).support
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp fun _ h ↦ h.symm⟩
  loopless.irrefl _ h := h.1 rfl

@[simp] theorem conflict_adj {i j : Fin p.size} : p.conflict.Adj i j ↔
    i ≠ j ∧ ∃ v, v ∈ (p.walk i).support ∧ v ∈ (p.walk j).support := Iff.rfl

private theorem conflict_neighborFinset (i : Fin p.size) :
    letI := Classical.decRel p.conflict.Adj
    (Finset.univ.filter (p.conflict.Adj i)) =
      ((p.centerClass (p.z i) ∪ p.endpointClass (p.x i) ∪ p.endpointClass (p.y i)).erase i) := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, conflict_adj, Finset.mem_erase,
    Finset.mem_union, centerClass, endpointClass, ne_comm (a := i)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v, hi, hj⟩
    simp only [support_walk, List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with h | h | h
    · exact Or.inl (Or.inr (Or.inl h.symm))
    · exact (p.center_ne_endpoint j (i, false) h.symm).elim
    · exact Or.inl (Or.inr (Or.inr h.symm))
    · exact (p.center_ne_endpoint i (j, false) h).elim
    · exact Or.inl (Or.inl h.symm)
    · exact (p.center_ne_endpoint i (j, true) h).elim
    · exact Or.inr (Or.inl h.symm)
    · exact (p.center_ne_endpoint j (i, true) h.symm).elim
    · exact Or.inr (Or.inr h.symm)
  · rintro ((h | h | h) | h | h)
    · exact ⟨p.z i, by simp, by simp [h]⟩
    · exact ⟨p.x i, by simp, by simp [h]⟩
    · exact ⟨p.x i, by simp, by simp [h]⟩
    · exact ⟨p.y i, by simp, by simp [h]⟩
    · exact ⟨p.y i, by simp, by simp [h]⟩

/-- At most `⌊|W|/2⌋ - 1` other paths share the center and at most `D - 1`
other paths share each good endpoint. -/
theorem conflict_degree_le (hF : On F S) {D : ℕ}
    (hdeg : ∀ v ∈ A, CutDense.degreeIn F S v ≤ D) (i : Fin p.size) :
    CutDense.degreeIn p.conflict Finset.univ i ≤ W.card / 2 + 2 * D - 3 := by
  classical
  let C := p.centerClass (p.z i)
  let X := p.endpointClass (p.x i)
  let Y := p.endpointClass (p.y i)
  have hc : i ∈ C := by simp [C, centerClass]
  have hx : i ∈ X := by simp [X, endpointClass]
  have hy : i ∈ Y := by simp [Y, endpointClass]
  have hC := p.card_centerClass (p.z i)
  have hX := (p.card_endpointClass hF (p.x i)).trans (hdeg _ (p.endpoint_inside (i, false)))
  have hY := (p.card_endpointClass hF (p.y i)).trans (hdeg _ (p.endpoint_inside (i, true)))
  have hsplit : (C ∪ X ∪ Y).erase i = C.erase i ∪ X.erase i ∪ Y.erase i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_union]
    tauto
  unfold CutDense.degreeIn
  rw [p.conflict_neighborFinset, show _ = (C ∪ X ∪ Y).erase i from rfl, hsplit]
  calc
    _ ≤ (C.erase i).card + (X.erase i).card + (Y.erase i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := by
      rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hy]
      have hc' := Finset.card_pos.mpr ⟨i, hc⟩
      have hx' := Finset.card_pos.mpr ⟨i, hx⟩
      have hy' := Finset.card_pos.mpr ⟨i, hy⟩
      change C.card ≤ W.card / 2 at hC
      change X.card ≤ D at hX
      change Y.card ≤ D at hY
      omega

open Classical in
/-- The same conflict bound stated using `SimpleGraph.maxDegree`. -/
theorem conflict_maxDegree_le (hF : On F S) {D : ℕ}
    (hdeg : ∀ v ∈ A, CutDense.degreeIn F S v ≤ D) :
    p.conflict.maxDegree ≤ W.card / 2 + 2 * D - 3 := by
  apply p.conflict.maxDegree_le_of_forall_degree_le
  intro i
  simpa only [CutDense.degreeIn_univ] using p.conflict_degree_le hF hdeg i

end Pairing
end Erdos184.CrossBatch
