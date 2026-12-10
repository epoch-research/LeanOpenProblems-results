import Submission.EG184.Jobs

/-!
# One cyclic job, one connector at a time

A live job remembers a small set covering the part of its support in the routing region.
We splice the first two segments into one, keeping the order of the rest. This retains
*all* earlier connector vertices in the live support. The last splice closes a cycle;
the lower bound on the main segment length is essential in this case.
-/

open SimpleGraph

namespace EG184.Bulk

variable {V : Type*}

abbrev ends (x y : V) : Multiset V := {x} + {y}

/-- The strict interior, whether or not the endpoints were in the forbidden set. -/
noncomputable def inner {G : SimpleGraph V} {x y : V} (p : G.Walk x y) : Finset V :=
  open Classical in p.support.toFinset \ {x, y}

@[simp] theorem mem_inner {G : SimpleGraph V} {x y v : V} {p : G.Walk x y} :
    v ∈ inner p ↔ v ∈ p.support ∧ v ≠ x ∧ v ≠ y := by
  classical
  simp [inner]

theorem inner_card_le {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    (inner p).card ≤ p.length := by
  classical
  have sub : inner p ⊆ p.support.tail.toFinset := by
    intro z hz
    obtain ⟨hm, hx, _⟩ := mem_inner.mp hz
    exact List.mem_toFinset.mpr ((p.mem_support_iff.mp hm).resolve_left hx)
  simpa only [List.length_tail, Walk.length_support, Nat.add_sub_cancel] using
    (Finset.card_le_card sub).trans p.support.tail.toFinset_card_le

@[simp] theorem inner_mapLe {G H : SimpleGraph V} {x y : V} (p : G.Walk x y) (h : G ≤ H) :
    inner (p.mapLe h) = inner p := by simp [inner]

private theorem classify {G : SimpleGraph V} {x y z : V} {p : G.Walk x y}
    (hz : z ∈ p.support) : z = x ∨ z = y ∨ z ∈ inner p := by
  by_cases hx : z = x
  · exact Or.inl hx
  by_cases hy : z = y
  · exact Or.inr (Or.inl hy)
  exact Or.inr (Or.inr (mem_inner.mpr ⟨hz,hx,hy⟩))

private theorem start_not_tail {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) : x ∉ p.support.tail :=
  (show (x :: p.support.tail).Nodup by simpa only [Walk.cons_tail_support] using hp.support_nodup).notMem

private theorem append_path {G : SimpleGraph V} {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath) (meet : ∀ v ∈ p.support, v ∈ q.support → v = y) :
    (p.append q).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, List.disjoint_left.mpr ?_⟩
  intro v h₁ h₂
  exact start_not_tail hq (meet v h₁ (List.mem_of_mem_tail h₂) ▸ h₂)

/-- Covers the live (possibly already spliced) segments inside `L`. Each splice may
spend up to `M` more vertices of the local forbidden-set budget. -/
def Live (j : Job V) (L : Finset V) (T M : ℕ) : Prop :=
  ∃ B : Finset V, B.card + j.segs.length * M ≤ 2*T + T*M ∧
    ∀ a ∈ j.segs, a.start ∈ L ∧ a.finish ∈ L ∧ ∀ v ∈ a.walk.support, v ∈ L → v ∈ B

theorem live_of_fits {j : Job V} {L : Finset V} {T M : ℕ}
    (hf : j.Fits L) (hlen : j.segs.length ≤ T) : Live j L T M := by
  classical
  let vs (r : List (Segment V)) := r.flatMap fun a ↦ [a.start,a.finish]
  have len (r : List (Segment V)) : (vs r).length = 2*r.length := by
    induction r with
    | nil => rfl
    | cons a r ih => simp only [vs, List.flatMap_cons, List.length_append, List.length_cons,
                                 List.length_nil] at *; omega
  refine ⟨(vs j.segs).toFinset, ?_, ?_⟩
  · have h := (vs j.segs).toFinset_card_le.trans_eq (len _)
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hlen)
  · intro a ha
    obtain ⟨hs, ht, h⟩ := hf a ha
    refine ⟨hs, ht, fun v hv hL ↦ List.mem_toFinset.mpr <| List.mem_flatMap.mpr ⟨a, ha, ?_⟩⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h v hv hL

@[simp] theorem jobEdges_nil : jobEdges ([] : List (Job V)) = 0 := rfl
@[simp] theorem jobEnds_nil : jobEnds ([] : List (Job V)) = 0 := rfl
@[simp] theorem jobSize_nil : jobSize ([] : List (Job V)) = 0 := rfl
@[simp] theorem jobEdges_cons (j : Job V) (js : List (Job V)) :
    jobEdges (j::js) = j.edges + jobEdges js := by
  simp only [jobEdges, ← Multiset.cons_coe, Multiset.cons_bind]
@[simp] theorem jobEnds_cons (j : Job V) (js : List (Job V)) :
    jobEnds (j::js) = j.ends + jobEnds js := by
  simp only [jobEnds, ← Multiset.cons_coe, Multiset.cons_bind]
@[simp] theorem jobSize_cons (j : Job V) (js : List (Job V)) :
    jobSize (j::js) = j.segs.length + jobSize js := rfl
@[simp] theorem jobEdges_append (i j : List (Job V)) : jobEdges (i++j) = jobEdges i + jobEdges j := by
  simp only [jobEdges, ← Multiset.coe_add, Multiset.add_bind]
@[simp] theorem jobEnds_append (i j : List (Job V)) : jobEnds (i++j) = jobEnds i + jobEnds j := by
  simp only [jobEnds, ← Multiset.coe_add, Multiset.add_bind]
@[simp] theorem jobSize_append (i j : List (Job V)) : jobSize (i++j) = jobSize i + jobSize j := by
  simp [jobSize]

/-- The reduction certificate pays nothing on a merge and pays exactly one cycle on
closure. It accounts for every edge and removes exactly the two requested ends. -/
def Reduction (j : Job V) (L : Finset V) (T M : ℕ) {x y : V} (p : (⊤ : SimpleGraph V).Walk x y) : Prop :=
  ∃ (r : List (Job V)) (b : Multiset (Sym2 V)), (∀ i ∈ r, Live i L T M) ∧
    jobSize r + 1 = j.segs.length ∧ jobEnds r + ends x y = j.ends ∧
    j.edges + p.edges = b + jobEdges r ∧ cost b + r.length ≤ 1

private theorem close {a : Segment V} {j : Job V} (hs : j.segs = [a]) {L : Finset V} {T M : ℕ}
    {p : (⊤ : SimpleGraph V).Walk a.finish a.start} (hp : p.IsPath)
    (avoid : ∀ v ∈ inner p, v ∉ a.walk.support) : Reduction j L T M p := by
  have hd : a.walk.support.tail.Disjoint p.support.tail := by
    apply List.disjoint_left.mpr
    intro v ha hv
    have h₁ : v ≠ a.start := fun e ↦ start_not_tail a.simple (e ▸ ha)
    have h₂ : v ≠ a.finish := fun e ↦ start_not_tail hp (e ▸ hv)
    exact avoid v (mem_inner.mpr ⟨List.mem_of_mem_tail hv, h₂, h₁⟩) (List.mem_of_mem_tail ha)
  have hlong := j.long a (by simp [hs])
  have hcycle := a.simple.isCycle_append hp hd (Or.inl hlong)
  refine ⟨[], (a.walk.append p).edges, by simp, by simp [hs], ?_, ?_, ?_⟩
  · simp [Job.ends, hs, ends, add_comm]
  · simp [Job.edges, hs, Research184.PathPartition.Piece.edges, Walk.edges_append, Multiset.coe_add]
  · simpa using cost_cycle_le_one hcycle

private theorem merge {a b : Segment V} {r : List (Segment V)} {j : Job V} (hs : j.segs = a::b::r)
    {L B : Finset V} {T M : ℕ} (hB : B.card + j.segs.length*M ≤ 2*T + T*M)
    (hc : ∀ t ∈ j.segs, t.start ∈ L ∧ t.finish ∈ L ∧ ∀ v ∈ t.walk.support, v ∈ L → v ∈ B)
    {p : (⊤ : SimpleGraph V).Walk a.finish b.start} (hp : p.IsPath) (hl : p.length ≤ M)
    (hi : ∀ v ∈ inner p, v ∈ L ∧ v ∉ B) : Reduction j L T M p := by
  classical
  let tail := r.flatMap fun t ↦ t.walk.support
  have hsimple := j.simple
  rw [hs] at hsimple
  change (a.walk.support ++ (b.walk.support ++ tail)).Nodup at hsimple
  obtain ⟨_, ⟨_, hr, hbr⟩, hab, har⟩ := (by
    simpa only [List.nodup_append', List.disjoint_append_right] using hsimple :
    a.walk.support.Nodup ∧ (b.walk.support.Nodup ∧ tail.Nodup ∧ b.walk.support.Disjoint tail) ∧
      a.walk.support.Disjoint b.walk.support ∧ a.walk.support.Disjoint tail)
  have ha : a ∈ j.segs := by simp [hs]
  have hb : b ∈ j.segs := by simp [hs]
  have ht {t} (h : t ∈ r) : t ∈ j.segs := by simp [hs, h]
  have avoid (v : V) (hv : v ∈ inner p) (t : Segment V) (hm : t ∈ j.segs) : v ∉ t.walk.support :=
    fun h ↦ (hi v hv).2 ((hc t hm).2.2 v h (hi v hv).1)
  have hleft : (a.walk.append p).IsPath := by
    apply append_path a.simple hp
    intro v hv hvp
    rcases classify hvp with h | rfl | h
    · exact h
    · exact (List.disjoint_left.mp hab hv b.walk.start_mem_support).elim
    · exact (avoid v h a ha hv).elim
  let w := (a.walk.append p).append b.walk
  have hw : w.IsPath := by
    apply append_path hleft b.simple
    intro v hv hvb
    rcases (Walk.mem_support_append_iff ..).mp hv with h | h
    · exact (List.disjoint_left.mp hab h hvb).elim
    rcases classify h with rfl | h | h
    · exact (List.disjoint_left.mp hab a.walk.end_mem_support hvb).elim
    · exact h
    · exact (avoid v h b hb hvb).elim
  let c : Segment V := ⟨a.start,b.finish,w,hw⟩
  have wmem (v : V) : v ∈ c.walk.support ↔ (v ∈ a.walk.support ∨ v ∈ p.support) ∨ v ∈ b.walk.support := by
    simp only [c, w, Walk.mem_support_append_iff]
  have longc : 2 ≤ c.walk.length := by
    have := j.long a ha
    simp only [c, w, Walk.length_append]; omega
  let j' : Job V := {
    segs := c :: r
    ne := by simp
    long := by
      intro t h
      rcases List.mem_cons.mp h with rfl | h
      · exact longc
      · exact j.long t (ht h)
    simple := by
      apply List.nodup_append'.mpr
      refine ⟨hw.support_nodup, hr, List.disjoint_left.mpr ?_⟩
      intro v hvc hvr
      rcases (wmem v).mp hvc with (h|h)|h
      · exact List.disjoint_left.mp har h hvr
      · rcases classify h with rfl | rfl | h
        · exact List.disjoint_left.mp har a.walk.end_mem_support hvr
        · exact List.disjoint_left.mp hbr b.walk.start_mem_support hvr
        · obtain ⟨t, htr, hvt⟩ := List.mem_flatMap.mp hvr
          exact avoid v h t (ht htr) hvt
      · exact List.disjoint_left.mp hbr h hvr }
  have live : Live j' L T M := by
    refine ⟨B ∪ inner p, ?_, ?_⟩
    · have h₁ := Finset.card_union_le B (inner p)
      have h₂ := (inner_card_le p).trans hl
      simp only [hs, List.length_cons, Nat.succ_mul] at hB
      change _ + (r.length+1)*M ≤ _
      rw [Nat.succ_mul]; omega
    · intro t h
      rcases List.mem_cons.mp h with rfl | h
      · refine ⟨(hc a ha).1, (hc b hb).2.1, fun v hv hL ↦ ?_⟩
        rcases (wmem v).mp hv with (h|h)|h
        · exact Finset.mem_union_left _ ((hc a ha).2.2 v h hL)
        · rcases classify h with rfl | rfl | h
          · exact Finset.mem_union_left _ ((hc a ha).2.2 _ a.walk.end_mem_support hL)
          · exact Finset.mem_union_left _ ((hc b hb).2.2 _ b.walk.start_mem_support hL)
          · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ ((hc b hb).2.2 v h hL)
      · obtain ⟨h₁,h₂,h₃⟩ := hc t (ht h)
        exact ⟨h₁,h₂,fun v hv hL ↦ Finset.mem_union_left _ (h₃ v hv hL)⟩
  refine ⟨[j'], 0, by simpa using live, by simp [j', hs], ?_, ?_, ?_⟩
  · simp only [jobEnds_cons, jobEnds_nil, add_zero, Job.ends, j', c, hs, ends,
               ← Multiset.cons_coe, Multiset.cons_bind]; ac_rfl
  · simp only [jobEdges_cons, jobEdges_nil, add_zero, zero_add, Job.edges, j', c, w, hs,
               ← Multiset.cons_coe, Multiset.cons_bind, Research184.PathPartition.Piece.edges,
               Walk.edges_append, ← Multiset.coe_add]; ac_rfl
  · have := cost_le_card (0 : Multiset (Sym2 V)); simp_all only [Multiset.card_zero, Nat.le_zero,
      List.length_singleton, zero_add, le_refl]

/-- Present one request. The router only needs to avoid `B` in the strict interior;
both ends may already belong to `B`. -/
theorem job_step {j : Job V} {L : Finset V} {T M : ℕ} (h : Live j L T M) :
    ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ ∃ B : Finset V, B.card ≤ 2*T + T*M ∧
      ∀ p : (⊤ : SimpleGraph V).Walk x y, p.IsPath → p.length ≤ M →
        (∀ v ∈ inner p, v ∈ L ∧ v ∉ B) → Reduction j L T M p := by
  obtain ⟨B, hB, hc⟩ := h
  have hcard : B.card ≤ 2*T + T*M := by omega
  cases hs : j.segs with
  | nil => exact (j.ne hs).elim
  | cons a r =>
    have ha : a ∈ j.segs := by simp [hs]
    cases r with
    | nil =>
      have hne : a.finish ≠ a.start := by
        intro e
        have h₁ := Walk.length_eq_zero_iff.mpr (a.simple.nil_iff_eq.mpr e.symm)
        have h₂ := j.long a ha; omega
      refine ⟨a.finish, (hc a ha).2.1, a.start, (hc a ha).1, hne, B, hcard, fun p hp _ hi ↦ close hs hp ?_⟩
      intro v hv hmem
      exact (hi v hv).2 ((hc a ha).2.2 v hmem (hi v hv).1)
    | cons b r =>
      have hb : b ∈ j.segs := by simp [hs]
      have hd := j.simple
      simp only [hs, List.flatMap_cons, List.nodup_append', List.disjoint_append_right] at hd
      have hne : a.finish ≠ b.start := fun e ↦
        List.disjoint_left.mp hd.2.2.1 a.walk.end_mem_support (by rw [e]; exact b.walk.start_mem_support)
      exact ⟨a.finish, (hc a ha).2.1, b.start, (hc b hb).1, hne, B, hcard, fun _ ↦ merge hs hB hc⟩

end EG184.Bulk
