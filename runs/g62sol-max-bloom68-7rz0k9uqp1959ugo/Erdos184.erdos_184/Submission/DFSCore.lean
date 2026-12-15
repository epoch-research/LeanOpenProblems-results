import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# The ancestor path in DFS bunch removal

Only one branch of a DFS forest is needed to find a bunch. From the current
root, descend into a large component after deleting the root, choosing a new
root adjacent to the old one. The retained path is stored in reverse order,
from the current root to the original root. All outside neighbors are on this
path, and a neighbor high on the path would close a long simple cycle.
-/

namespace Erdos184.DFS

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V} {s c b : Finset V}

/-- Keep precisely the edges whose two endpoints are in `s`, without changing
    the ambient vertex type. -/
def restrict (G : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ s ∧ y ∈ s
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

@[simp] theorem restrict_adj {x y : V} :
    (restrict G s).Adj x y ↔ G.Adj x y ∧ x ∈ s ∧ y ∈ s := Iff.rfl

theorem restrict_mono {s' : Finset V} (h : s ⊆ s') : restrict G s ≤ restrict G s' :=
  fun _ _ ha ↦ ⟨ha.1, h ha.2.1, h ha.2.2⟩

private theorem restrict_le : restrict G s ≤ G := fun _ _ h ↦ h.1

private def ConnectedOn (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ s → y ∈ s → (restrict G s).Reachable x y

private noncomputable def component (G : SimpleGraph V) (s : Finset V) (x : V) : Finset V :=
  open scoped Classical in s.filter ((restrict G s).Reachable x)

private theorem mem_component {x y : V} :
    y ∈ component G s x ↔ y ∈ s ∧ (restrict G s).Reachable x y := by
  classical
  simp [component]

private theorem component_subset {x : V} : component G s x ⊆ s :=
  fun _ hy ↦ (mem_component.mp hy).1

private theorem mem_component_self {x : V} (hx : x ∈ s) : x ∈ component G s x :=
  mem_component.mpr ⟨hx, .rfl⟩

private theorem component_closed {x u v : V} (hu : u ∈ component G s x) (hv : v ∈ s)
    (huv : G.Adj u v) : v ∈ component G s x := by
  obtain ⟨hus, hxu⟩ := mem_component.mp hu
  have h' : (restrict G s).Adj u v := ⟨huv, hus, hv⟩
  exact mem_component.mpr ⟨hv, hxu.trans h'.reachable⟩

private theorem support_in_restrict {x y : V} (p : (restrict G s).Walk x y) (hx : x ∈ s) :
    ∀ ⦃z : V⦄, z ∈ p.support → z ∈ s := by
  induction p with
  | nil => simpa using hx
  | cons h p ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih h.2.2 hz

private theorem reachable_restrict_of_walk {H : SimpleGraph V} (hle : H ≤ G)
    {x y : V} (p : H.Walk x y) (hp : ∀ ⦃z : V⦄, z ∈ p.support → z ∈ s) :
    (restrict G s).Reachable x y := by
  refine (p.transfer (restrict G s) ?_).reachable
  intro e he
  obtain ⟨a, d⟩ := e
  apply (restrict G s).mem_edgeSet.mpr
  exact ⟨hle (H.mem_edgeSet.mp (p.edges_subset_edgeSet he)),
    hp (p.fst_mem_support_of_mem_edges he), hp (p.snd_mem_support_of_mem_edges he)⟩

private theorem connectedOn_component {x : V} : ConnectedOn G (component G s x) := by
  classical
  intro u v hu hv
  obtain ⟨hus, hxu⟩ := mem_component.mp hu
  obtain ⟨_, hxv⟩ := mem_component.mp hv
  obtain ⟨p⟩ := hxu.symm.trans hxv
  refine reachable_restrict_of_walk restrict_le p fun z hz ↦ ?_
  exact mem_component.mpr ⟨support_in_restrict p hus hz, hxu.trans (p.takeUntil z hz).reachable⟩

/-- A connected restricted graph supplies simple paths of the original graph
    staying inside its vertex set. -/
private theorem connectedOn_path {x y : V} (hc : ConnectedOn G c) (hx : x ∈ c) (hy : y ∈ c) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ ⦃z : V⦄, z ∈ p.support → z ∈ c := by
  obtain ⟨p, hp⟩ := (hc hx hy).exists_isPath
  refine ⟨p.mapLe restrict_le, ?_, ?_⟩
  · rwa [Walk.isPath_def, Walk.support_mapLe_eq_support, ← Walk.isPath_def]
  · intro z hz
    rw [Walk.support_mapLe_eq_support] at hz
    exact support_in_restrict p hx hz

variable [DecidableEq V]

/-- Each component after deleting the root contains a neighbor of the root. -/
private theorem child_root {r v : V} (hc : ConnectedOn G c) (hr : r ∈ c) (hv : v ∈ c.erase r) :
    ∃ x ∈ component G (c.erase r) v, G.Adj r x := by
  obtain ⟨p, hp, hin⟩ := connectedOn_path hc hr (Finset.mem_of_mem_erase hv)
  cases p with
  | nil => exact (Finset.notMem_erase _ _ hv).elim
  | @cons _ x _ hrx q =>
    have havoid : r ∉ q.support := (Walk.cons_isPath_iff hrx q).mp hp |>.2
    have hq : ∀ ⦃z : V⦄, z ∈ q.support → z ∈ c.erase r := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨?_, hin (List.mem_cons_of_mem _ hz)⟩
      exact fun h ↦ havoid (h ▸ hz)
    have hreach := reachable_restrict_of_walk (G := G) le_rfl q hq
    exact ⟨x, mem_component.mpr ⟨hq q.start_mem_support, hreach.symm⟩, hrx⟩

/-- Outside vertices in the current set that have an edge to the removed bunch. -/
noncomputable def boundary (G : SimpleGraph V) (s b : Finset V) : Finset V :=
  open scoped Classical in (s \ b).filter fun y ↦ ∃ x ∈ b, G.Adj x y

@[simp] theorem mem_boundary {y : V} :
    y ∈ boundary G s b ↔ y ∈ s ∧ y ∉ b ∧ ∃ x ∈ b, G.Adj x y := by
  classical
  simp only [boundary, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

omit [DecidableEq V] in
/-- Append two paths which meet only at their common endpoint. -/
private theorem append_isPath_of_inter {x r y : V} {q : G.Walk x r} {p : G.Walk r y}
    (hq : q.IsPath) (hp : p.IsPath)
    (h : ∀ ⦃z : V⦄, z ∈ q.support → z ∈ p.support → z = r) : (q.append p).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hq.support_nodup, hp.support_nodup.tail, ?_⟩
  intro z hqz hpz
  have hzr := h hqz ((p.mem_support_iff).mpr (Or.inr hpz))
  have hn := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hn
  exact hn.1 (hzr ▸ hpz)

/-- An adjacent outside vertex occurs in the first `L` vertices of the
    reversed ancestor path. Otherwise its edge to the bunch closes a long
    simple cycle, using a path inside the active component to reach its root. -/
private theorem boundary_card_le_of_chain {L : ℕ} (hL : 3 ≤ L)
    (hcycles : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L)
    {r a : V} (p : G.Walk r a) (hp : p.IsPath) (hr : r ∈ c) (hc : ConnectedOn G c)
    (hinter : ∀ ⦃z : V⦄, z ∈ p.support → z ∈ c → z = r) (hbc : b ⊆ c)
    (hout : ∀ ⦃y : V⦄, y ∈ boundary G s b → y ∈ p.support) :
    (boundary G s b).card ≤ L := by
  classical
  have hsub : boundary G s b ⊆ (p.take (L - 1)).support.toFinset := by
    intro y hy
    obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp (hout hy)
    rw [List.mem_toFinset]
    by_cases hnL : n < L
    · have hm := (p.take (L - 1)).getVert_mem_support n
      rwa [Walk.take_getVert, min_eq_right (by omega : n ≤ L - 1)] at hm
    · obtain ⟨_, _, x, hb, hxy⟩ := mem_boundary.mp hy
      obtain ⟨q, hq, hqin⟩ := connectedOn_path hc (hbc hb) hr
      have hqp : (q.append (p.take n)).IsPath :=
        append_isPath_of_inter hq (hp.take n) fun z hz ht ↦
          hinter (p.isSubwalk_take n |>.support_subset ht) (hqin hz)
      have hlen : L ≤ (Walk.cons hxy.symm (q.append (p.take n))).length := by
        rw [Walk.length_cons, Walk.length_append, Walk.take_length, min_eq_left hn]
        omega
      have hcyc : (Walk.cons hxy.symm (q.append (p.take n))).IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        exact ⟨by simpa using hqp, hL.trans hlen⟩
      exact (Nat.not_lt_of_ge hlen (hcycles _ _ hcyc)).elim
  calc
    (boundary G s b).card ≤ (p.take (L - 1)).support.toFinset.card := Finset.card_le_card hsub
    _ ≤ (p.take (L - 1)).support.length := List.toFinset_card_le _
    _ ≤ L := by
      rw [Walk.length_support, Walk.take_length]
      have h := min_le_left (L - 1) p.length
      omega

/-- If a union of small sets has at least `t` vertices, an initial subunion
    crossing `t` has fewer than `2 * t` vertices. -/
private theorem exists_biUnion_card_between {I : Type*} (f : I → Finset V) {t : ℕ}
    (ht : 0 < t) (i : Finset I) (hsmall : ∀ v ∈ i, (f v).card < t)
    (hbig : t ≤ (i.biUnion f).card) :
    ∃ j ⊆ i, t ≤ (j.biUnion f).card ∧ (j.biUnion f).card < 2 * t := by
  classical
  revert hsmall hbig
  induction i using Finset.induction_on with
  | empty => simp [ht.not_ge]
  | @insert v i _ ih =>
    intro hsmall hbig
    by_cases hb : t ≤ (i.biUnion f).card
    · obtain ⟨j, hji, hjt, hj⟩ := ih (fun w hw ↦ hsmall w (Finset.mem_insert_of_mem hw)) hb
      exact ⟨j, hji.trans (Finset.subset_insert _ _), hjt, hj⟩
    · refine ⟨insert v i, Finset.Subset.rfl, hbig, ?_⟩
      rw [Finset.biUnion_insert]
      have hcard := Finset.card_union_le (f v) (i.biUnion f)
      have hv := hsmall v (Finset.mem_insert_self _ _)
      omega

/-- DFS descent into a subtree with at least `t` vertices. The chain meets the
    active component only at its root, and contains every neighbor of the
    component in `s` outside that component. -/
private theorem descend {L t : ℕ} (hL : 3 ≤ L) (ht : 0 < t)
    (hcycles : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L)
    (s : Finset V) :
    ∀ c : Finset V, c ⊆ s → ∀ {r a : V} (p : G.Walk r a), r ∈ c → ConnectedOn G c →
      p.IsPath → (∀ ⦃z : V⦄, z ∈ p.support → z ∈ c → z = r) →
      (∀ ⦃x y : V⦄, x ∈ c → y ∈ s → y ∉ c → G.Adj x y → y ∈ p.support) →
      t ≤ c.card → ∃ b ⊆ c, t ≤ b.card ∧ b.card < 2 * t ∧ (boundary G s b).card ≤ L := by
  classical
  intro c
  induction c using Finset.strongInductionOn with
  | _ c ih =>
    intro hcs r a p hr hc hp hinter hout htc
    have finish (b : Finset V) (hbc : b ⊆ c) (htb : t ≤ b.card) (hbt : b.card < 2 * t)
        (hclosed : ∀ ⦃x y : V⦄, x ∈ b → y ∈ c.erase r → G.Adj x y → y ∈ b) :
        ∃ b ⊆ c, t ≤ b.card ∧ b.card < 2 * t ∧ (boundary G s b).card ≤ L := by
      refine ⟨b, hbc, htb, hbt, boundary_card_le_of_chain hL hcycles p hp hr hc hinter hbc ?_⟩
      intro y hy
      obtain ⟨hys, hyn, x, hx, hxy⟩ := mem_boundary.mp hy
      by_cases hyc : y ∈ c
      · by_cases hyr : y = r
        · subst y
          exact p.start_mem_support
        · exact (hyn (hclosed hx (Finset.mem_erase.mpr ⟨hyr, hyc⟩) hxy)).elim
      · exact hout (hbc hx) hys hyc hxy
    by_cases heq : c.card = t
    · exact finish c Finset.Subset.rfl htc (by omega) fun _ _ _ hy _ ↦ Finset.mem_of_mem_erase hy
    by_cases hchild : ∃ v ∈ c.erase r, t ≤ (component G (c.erase r) v).card
    · obtain ⟨v, hv, hbig⟩ := hchild
      let d := component G (c.erase r) v
      have hde : d ⊆ c.erase r := component_subset
      have hdc : d ⊆ c := hde.trans (Finset.erase_subset _ _)
      have hlt : d ⊂ c := Finset.ssubset_of_subset_of_ssubset hde (Finset.erase_ssubset hr)
      obtain ⟨r', hr', hrr'⟩ := child_root hc hr hv
      have hrnot : r ∉ d := fun h ↦ Finset.notMem_erase _ _ (hde h)
      have hp' : (p.cons hrr'.symm).IsPath := hp.cons fun h ↦ hrnot (hinter h (hdc hr') ▸ hr')
      have hinter' : ∀ ⦃z : V⦄, z ∈ (p.cons hrr'.symm).support → z ∈ d → z = r' := by
        intro z hz hzd
        rw [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim id (fun h ↦ (hrnot (hinter h (hdc hzd) ▸ hzd)).elim)
      have hout' : ∀ ⦃x y : V⦄, x ∈ d → y ∈ s → y ∉ d → G.Adj x y →
          y ∈ (p.cons hrr'.symm).support := by
        intro x y hx hys hyn hxy
        apply List.mem_cons_of_mem
        by_cases hyc : y ∈ c
        · by_cases hyr : y = r
          · subst y
            exact p.start_mem_support
          · exact (hyn (component_closed hx (Finset.mem_erase.mpr ⟨hyr, hyc⟩) hxy)).elim
        · exact hout (hdc hx) hys hyc hxy
      obtain ⟨b, hbd, htb, hbt, hbdy⟩ := ih d hlt (hdc.trans hcs) (p.cons hrr'.symm) hr'
        connectedOn_component hp' hinter' hout' hbig
      exact ⟨b, hbd.trans hdc, htb, hbt, hbdy⟩
    · let e := c.erase r
      have hebig : t ≤ e.card := by
        rw [Finset.card_erase_of_mem hr]
        omega
      have heall : e.biUnion (component G e) = e := by
        ext v
        constructor
        · intro hv
          obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hv
          exact component_subset hw
        · intro hv
          exact Finset.mem_biUnion.mpr ⟨v, hv, mem_component_self hv⟩
      have hesmall (v : V) (hv : v ∈ e) : (component G e v).card < t :=
        Nat.lt_of_not_ge (fun h ↦ hchild ⟨v, hv, h⟩)
      obtain ⟨j, _, htj, hjt⟩ :=
        exists_biUnion_card_between (component G e) ht e hesmall (heall.symm ▸ hebig)
      let b := j.biUnion (component G e)
      have hbe : b ⊆ e := by
        intro x hx
        obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
        exact component_subset hv
      refine finish b (hbe.trans (Finset.erase_subset _ _)) htj hjt ?_
      intro x y hx hy hxy
      obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨v, hv, component_closed hxv hy hxy⟩

/-- Find a nonempty bunch of fewer than `2 * t` vertices in the current set.
    The charge `k` is zero for a small whole component (no outside neighbors),
    and one for a bunch of at least `t` vertices with at most `L` outside neighbors. -/
theorem exists_bunch {L t : ℕ} (hL : 3 ≤ L) (ht : 0 < t)
    (hcycles : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L) (hs : s.Nonempty) :
    ∃ b ⊆ s, b.Nonempty ∧ b.card < 2 * t ∧
      ∃ k : ℕ, k ≤ 1 ∧ k * t ≤ b.card ∧ (boundary G s b).card ≤ L * k := by
  obtain ⟨r, hr⟩ := hs
  let c := component G s r
  have hrs : r ∈ c := mem_component_self hr
  have hcs : c ⊆ s := component_subset
  have hout : ∀ ⦃x y : V⦄, x ∈ c → y ∈ s → y ∉ c → G.Adj x y → False :=
    fun _ _ hx hy hnc hxy ↦ hnc (component_closed hx hy hxy)
  by_cases htc : t ≤ c.card
  · obtain ⟨b, hbc, htb, hbt, hbdy⟩ := descend hL ht hcycles s c hcs Walk.nil hrs
      connectedOn_component Walk.IsPath.nil (by simp) (fun _ _ hx hy hn hxy ↦ (hout hx hy hn hxy).elim)
      htc
    exact ⟨b, hbc.trans hcs, Finset.card_pos.mp (ht.trans_le htb), hbt, 1, le_rfl,
      by simpa using htb, by simpa using hbdy⟩
  · have hbdy : boundary G s c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hys, hyc, x, hx, hxy⟩ := mem_boundary.mp hy
      exact hout hx hys hyc hxy
    exact ⟨c, hcs, ⟨r, hrs⟩, by omega, 0, Nat.zero_le _, by simp, by simp [hbdy]⟩

end Erdos184.DFS
