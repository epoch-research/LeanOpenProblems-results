import Mathlib

/-!
# A weighted Pósa lemma

We use lists in which the **first** vertex is the moving endpoint. Rotating at a
later vertex `x` reverses the nonempty prefix strictly before `x`.
-/

namespace SimpleGraph

variable {V : Type*}

/-- Vertices outside `R` adjacent in `G` to a vertex in `R`. -/
noncomputable def externalNeighborhood [Fintype V] (G : SimpleGraph V) (R : Finset V) : Finset V :=
  open scoped Classical in Finset.univ.filter fun x ↦ x ∉ R ∧ ∃ y ∈ R, G.Adj y x

@[simp] theorem mem_externalNeighborhood [Fintype V] {G : SimpleGraph V} {R : Finset V} {x : V} :
    x ∈ G.externalNeighborhood R ↔ x ∉ R ∧ ∃ y ∈ R, G.Adj y x := by
  classical
  simp [externalNeighborhood]

namespace WeightedPosa

/-- Paths obtainable by zero or more endpoint rotations. One may rotate even at
an immediate neighbor on the path: this just leaves the list unchanged. -/
inductive Rotates (G : SimpleGraph V) (P : List V) : List V → Prop where
  | base : Rotates G P P
  | step {e x : V} {s t : List V} (prev : Rotates G P ((e :: s) ++ x :: t))
      (edge : G.Adj e x) : Rotates G P ((e :: s).reverse ++ x :: t)

variable {G : SimpleGraph V} {P Q : List V}

theorem Rotates.perm (h : Rotates G P Q) : Q.Perm P := by
  induction h with
  | base => rfl
  | step prev edge ih => exact ((List.reverse_perm _).append_right _).trans ih

private theorem chain_rotate {r : V → V → Prop} (sym : ∀ {a b}, r a b → r b a)
    {e x : V} {s t : List V} (h : ((e :: s) ++ x :: t).IsChain r) (hex : r e x) :
    ((e :: s).reverse ++ x :: t).IsChain r := by
  refine List.IsChain.append ?_ h.right_of_append ?_
  · exact List.isChain_reverse.mpr (h.left_of_append.imp (fun _ _ hh ↦ sym hh))
  · simpa using hex

theorem Rotates.chain (h : Rotates G P Q) (hP : P.IsChain G.Adj) : Q.IsChain G.Adj := by
  induction h with
  | base => exact hP
  | step prev edge ih => exact chain_rotate (fun h ↦ h.symm) ih edge

/-- Extending the fixed end commutes with any sequence of rotations. -/
theorem Rotates.append (h : Rotates G P Q) (tail : List V) :
    Rotates G (P ++ tail) (Q ++ tail) := by
  induction h with
  | base => exact .base
  | @step e x s t prev edge ih =>
    have H : Rotates G (P ++ tail) ((e :: s) ++ x :: (t ++ tail)) := by
      simpa only [List.append_assoc, List.cons_append] using ih
    simpa only [List.append_assoc, List.cons_append] using H.step edge

/-- All endpoints reachable with `P`'s opposite end fixed. -/
noncomputable def endpoints [Fintype V] (G : SimpleGraph V) (P : List V) : Finset V :=
  open scoped Classical in Finset.univ.filter fun e ↦ ∃ t, Rotates G P (e :: t)

private theorem mem_endpoints [Fintype V] {e : V} :
    e ∈ endpoints G P ↔ ∃ t, Rotates G P (e :: t) := by
  classical
  simp [endpoints]

private theorem Rotates.head_mem [Fintype V] (h : Rotates G P Q) (hne : Q ≠ []) :
    Q.head hne ∈ endpoints G P := by
  cases Q with
  | nil => contradiction
  | cons e t => exact mem_endpoints.mpr ⟨t, h⟩

/-- The vertex just before a pivot is itself a reachable endpoint. -/
private theorem before_pivot_mem [Fintype V] {e x : V} {s t : List V}
    (h : Rotates G P ((e :: s) ++ x :: t)) (hex : G.Adj e x) :
    (e :: s).getLast (by simp) ∈ endpoints G P := by
  have hr := (h.step hex).head_mem (by simp)
  rwa [List.head_append_of_ne_nil (by simp), List.head_reverse] at hr

/-- `shadows P R` consists of the successor and predecessor images of `R`; the
fallback at a missing successor or predecessor is the vertex itself. -/
private def shadows [DecidableEq V] (P : List V) (R : Finset V) : Finset V :=
  R.image (fun a ↦ P.nextOr a a) ∪ R.image (fun a ↦ P.reverse.nextOr a a)

private theorem card_shadows [DecidableEq V] (P : List V) (R : Finset V) :
    (shadows P R).card ≤ 2 * R.card := by
  calc
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ R.card + R.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := (two_mul _).symm

private theorem nextOr_at {a b : V} [DecidableEq V] (s t : List V)
    (h : (s ++ a :: b :: t).Nodup) : (s ++ a :: b :: t).nextOr a a = b := by
  induction s with
  | nil => simp
  | cons c s ih =>
    rw [List.cons_append] at h ⊢
    obtain ⟨hc, hs⟩ := List.nodup_cons.mp h
    have hac : a ≠ c := by rintro rfl; simp at hc
    rw [List.nextOr_cons_of_ne _ _ _ _ hac, ih hs]

private theorem chain_nextOr [DecidableEq V] (P : List V) (hn : P.Nodup) :
    P.IsChain (fun a b ↦ P.nextOr a a = b) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  rintro a b s t rfl
  exact nextOr_at s t hn

/-- The edge invariant: if either end of a path edge is in `R`, the other end
is in `B`. This formulation treats reversed edges without tracking orientations. -/
private def Respects (R B : Finset V) (a b : V) : Prop :=
  (a ∈ R → b ∈ B) ∧ (b ∈ R → a ∈ B)

private theorem chain_shadows [DecidableEq V] (P : List V) (hn : P.Nodup) (R : Finset V) :
    P.IsChain (Respects R (R ∪ shadows P R)) := by
  have hf := List.isChain_iff_forall_rel_of_append_cons_cons.mp (chain_nextOr P hn)
  have hb := List.isChain_iff_forall_rel_of_append_cons_cons.mp
    (List.isChain_reverse.mp (chain_nextOr P.reverse (by simpa using hn)))
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b s t heq
  constructor
  · intro ha
    apply Finset.mem_union_right
    exact Finset.mem_union_left _ (hf heq ▸ Finset.mem_image_of_mem (fun v ↦ P.nextOr v v) ha)
  · intro hbR
    apply Finset.mem_union_right
    exact Finset.mem_union_right _ (hb heq ▸ Finset.mem_image_of_mem (fun v ↦ P.reverse.nextOr v v) hbR)

/-- In a rotation the only new edge joins the old endpoint to the pivot. The
deleted edge joined the pivot to the *new* endpoint, so the invariant already
puts the pivot in `B`. -/
private theorem Rotates.respects [Fintype V] {B : Finset V} (h : Rotates G P Q)
    (hRB : endpoints G P ⊆ B) (hP : P.IsChain (Respects (endpoints G P) B)) :
    Q.IsChain (Respects (endpoints G P) B) := by
  induction h with
  | base => exact hP
  | @step e x s t prev edge ih =>
    have he : e ∈ endpoints G P := mem_endpoints.mpr ⟨_, prev⟩
    have hx : x ∈ B :=
      (ih.rel_getLast_head_of_append (by simp) (by simp)).1 (before_pivot_mem prev edge)
    exact chain_rotate (fun h ↦ ⟨h.2, h.1⟩) ih ⟨fun _ ↦ hx, fun _ ↦ hRB he⟩

private theorem pivot_in_shadows [Fintype V] [DecidableEq V] (hn : P.Nodup)
    {e x : V} {t : List V} (h : Rotates G P (e :: t)) (hex : G.Adj e x) (hx : x ∈ t) :
    x ∈ endpoints G P ∪ shadows P (endpoints G P) := by
  obtain ⟨s, u, rfl, -⟩ := List.eq_append_cons_of_mem hx
  have h' : Rotates G P ((e :: s) ++ x :: u) := h
  have hc := h'.respects Finset.subset_union_left (chain_shadows P hn _)
  exact (hc.rel_getLast_head_of_append (by simp) (by simp)).1 (before_pivot_mem h' hex)

/-- The unweighted counting part. If no neighbor of a reachable endpoint is
off its path, the two original path shadows cover the external neighborhood. -/
theorem endpoints_neighborhood [Fintype V] [DecidableEq V] (hn : P.Nodup)
    (hconf : ∀ {e x : V} {t : List V}, Rotates G P (e :: t) → G.Adj e x → x ∈ t) :
    (G.externalNeighborhood (endpoints G P)).card ≤ 2 * (endpoints G P).card ∧
      endpoints G P ∪ G.externalNeighborhood (endpoints G P) ⊆ P.toFinset := by
  have hN {x : V} (hx : x ∈ G.externalNeighborhood (endpoints G P)) :
      x ∈ shadows P (endpoints G P) ∧ x ∈ P.toFinset := by
    obtain ⟨hxR, e, he, hex⟩ := mem_externalNeighborhood.mp hx
    obtain ⟨t, hr⟩ := mem_endpoints.mp he
    have hxt := hconf hr hex
    exact ⟨(Finset.mem_union.mp (pivot_in_shadows hn hr hex hxt)).resolve_left hxR,
      List.mem_toFinset.mpr (hr.perm.mem_iff.mp (.tail _ hxt))⟩
  refine ⟨(Finset.card_le_card fun _ hx ↦ (hN hx).1).trans (card_shadows _ _), ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨t, hr⟩ := mem_endpoints.mp h
    exact List.mem_toFinset.mpr (hr.perm.mem_iff.mp (.head _))
  · exact (hN h).2

/-! ### Longest paths and weighted confinement -/

private structure Longest (G : SimpleGraph V) (P : List V) : Prop where
  ne_nil : P ≠ []
  nodup : P.Nodup
  chain : P.IsChain G.Adj
  max_length : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P.length

private theorem exists_longest [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ P, Longest G P := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨p.support, p.support_ne_nil, hp.support_nodup, p.isChain_adj_support, ?_⟩
  intro Q hn hc
  by_cases hQ : Q = []
  · simp [hQ]
  have h := hmax _ _ (Walk.ofSupport Q hQ hc) (Walk.IsPath.mk' (by simpa using hn))
  rw [Walk.length_ofSupport] at h
  rw [p.length_support]
  omega

private theorem Rotates.longest (hr : Rotates G P Q) (hP : Longest G P) : Longest G Q := by
  have heq := hr.perm.length_eq
  refine ⟨List.length_pos_iff_ne_nil.mp (heq ▸ List.length_pos_of_ne_nil hP.ne_nil),
    hr.perm.nodup_iff.mpr hP.nodup, hr.chain hP.chain, fun L hn hc ↦ ?_⟩
  rw [heq]
  exact hP.max_length L hn hc

private theorem Longest.mem_of_adj {e x : V} {t : List V} (h : Longest G (e :: t))
    (hex : G.Adj e x) : x ∈ t := by
  by_contra hx
  have hx' : x ∉ e :: t := by simpa [hex.ne.symm] using hx
  have hh := h.max_length (x :: e :: t) (List.nodup_cons.mpr ⟨hx', h.nodup⟩)
    (.cons_cons hex.symm h.chain)
  simp at hh

private abbrev mass [DecidableEq V] (μ : V → ℝ) (l : List V) : ℝ := ∑ x ∈ l.toFinset, μ x

private abbrev CyclesLight [DecidableEq V] (G : SimpleGraph V) (μ : V → ℝ) (η : ℝ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → mass μ p.support ≤ η

/-- A chord from the last to the first vertex of a simple chain with at least
three vertices closes an honest mathlib `Walk.IsCycle`, on the same vertex set. -/
private theorem mass_le_of_chord [DecidableEq V] {μ : V → ℝ} {η : ℝ}
    (hcycles : CyclesLight G μ η) {l : List V} (hne : l ≠ []) (hn : l.Nodup)
    (hc : l.IsChain G.Adj) (hlen : 3 ≤ l.length) (hedge : G.Adj (l.getLast hne) (l.head hne)) :
    mass μ l ≤ η := by
  let p := Walk.ofSupport l hne hc
  have hp : p.IsPath := Walk.IsPath.mk' (by simpa [p] using hn)
  have hcy : (Walk.cons hedge p).IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨by simpa using hp, ?_⟩
    simp only [Walk.length_cons, p, Walk.length_ofSupport]
    omega
  have h := hcycles _ _ hcy
  simpa [mass, p, Finset.insert_eq_of_mem, List.getLast_mem] using h

/-- From the moving endpoint, stop just after crossing `η`, or at the end if
there is no crossing. The overshoot is at most one vertex weight. -/
private theorem exists_light_prefix [DecidableEq V] (P : List V) (μ : V → ℝ) (η : ℝ)
    (hη : 0 ≤ η) (hatom : ∀ v, μ v ≤ η) :
    ∃ J T : List V, P = J ++ T ∧ mass μ J ≤ 2 * η ∧ (T = [] ∨ η < mass μ J) := by
  induction P using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simpa [mass] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη), Or.inl rfl⟩
  | append_singleton P a ih =>
    obtain ⟨J, T, rfl, hw, hstop⟩ := ih
    by_cases hlarge : η < mass μ J
    · exact ⟨J, T ++ [a], List.append_assoc _ _ _, hw, Or.inr hlarge⟩
    · obtain rfl := hstop.resolve_right hlarge
      refine ⟨J ++ [a], [], by simp, ?_, Or.inl rfl⟩
      have hset : (J ++ [a]).toFinset = insert a J.toFinset := by simp
      rw [mass, hset]
      by_cases ha : a ∈ J.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        exact hw
      · rw [Finset.sum_insert ha]
        exact (add_le_add (hatom a) (le_of_not_gt hlarge)).trans_eq (two_mul _).symm

/-- Only rotate the light prefix `J`. If there is a tail beyond `J`, its mass
threshold has been crossed. A neighbor in that tail would close a cycle
containing all of `J`; a neighbor off the whole path would extend it. -/
private theorem confined [DecidableEq V] {μ : V → ℝ} {η : ℝ}
    (hnonneg : ∀ v, 0 ≤ μ v) (hatom : ∀ v, μ v ≤ η) (hcycles : CyclesLight G μ η)
    {J T : List V} (hmax : Longest G (J ++ T)) (hstop : T = [] ∨ η < mass μ J)
    {e x : V} {t : List V} (hr : Rotates G J (e :: t)) (hex : G.Adj e x) : x ∈ t := by
  have hm := (hr.append T).longest hmax
  have hx : x ∈ t ++ T := hm.mem_of_adj hex
  by_contra hxt
  have hxT := (List.mem_append.mp hx).resolve_left hxt
  have hT : T ≠ [] := by rintro rfl; simp at hxT
  have hheavy : η < mass μ (e :: t) := by
    rw [mass, List.toFinset_eq_of_perm _ _ hr.perm]
    exact hstop.resolve_left hT
  have ht : t ≠ [] := by
    rintro rfl
    exact (not_lt_of_ge (hatom e)) (by simpa [mass] using hheavy)
  obtain ⟨s, u, hsplit, -⟩ := List.eq_append_cons_of_mem hxT
  let A := ((e :: t) ++ s) ++ [x]
  have hfull : Longest G (A ++ u) := by
    simpa only [hsplit, A, List.append_assoc, List.cons_append, List.nil_append] using hm
  have hlen : 3 ≤ A.length := by
    have hpos := List.length_pos_of_ne_nil ht
    simp only [A, List.length_append, List.length_cons, List.length_nil]
    omega
  have hne : A ≠ [] := by simp [A]
  have hadj : G.Adj (A.getLast hne) (A.head hne) := by simpa [A] using hex.symm
  have hlight := mass_le_of_chord hcycles hne hfull.nodup.of_append_left hfull.chain.left_of_append
    hlen hadj
  have hsub : (e :: t).toFinset ⊆ A.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_toFinset.mp ha)))
  exact (not_lt_of_ge ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ hnonneg v)).trans hlight)) hheavy

end WeightedPosa

open WeightedPosa in
/-- **Weighted Pósa lemma.** Suppose nonnegative vertex masses are at most `η`
individually and every simple cycle has total vertex mass at most `η`. There is
a nonempty set `R` with at most `2 * R.card` external neighbors, whose *closed*
neighborhood (and hence `R` itself) has total mass at most `2 * η`.

No connectedness or strict positivity is required. -/
theorem exists_weighted_posa_set [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (μ : V → ℝ) (η : ℝ) (hnonneg : ∀ v, 0 ≤ μ v)
    (hatom : ∀ v, μ v ≤ η)
    (hcycles : ∀ (v : V) (p : G.Walk v v), p.IsCycle → (∑ x ∈ p.support.toFinset, μ x) ≤ η) :
    ∃ R : Finset V, R.Nonempty ∧ (∑ x ∈ R, μ x) ≤ 2 * η ∧
      (G.externalNeighborhood R).card ≤ 2 * R.card ∧
      (∑ x ∈ R ∪ G.externalNeighborhood R, μ x) ≤ 2 * η := by
  have hη := (hnonneg (Classical.arbitrary V)).trans (hatom _)
  obtain ⟨P, hP⟩ := exists_longest G
  obtain ⟨J, T, rfl, hw, hstop⟩ := exists_light_prefix P μ η hη hatom
  have hJ : J ≠ [] := by
    rintro rfl
    rcases hstop with rfl | h
    · exact hP.ne_nil rfl
    · exact (not_lt_of_ge hη) (by simpa [mass] using h)
  let R := endpoints G J
  have hR : R.Nonempty := ⟨_, (Rotates.base (G := G) (P := J)).head_mem hJ⟩
  obtain ⟨hcard, hsub⟩ := endpoints_neighborhood hP.nodup.of_append_left
    (fun hr hex ↦ confined hnonneg hatom hcycles hP hstop hr hex)
  have htotal : (∑ x ∈ R ∪ G.externalNeighborhood R, μ x) ≤ 2 * η :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ hnonneg v)).trans hw
  exact ⟨R, hR, (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun v _ _ ↦ hnonneg v)).trans htotal, hcard, htotal⟩

end SimpleGraph
