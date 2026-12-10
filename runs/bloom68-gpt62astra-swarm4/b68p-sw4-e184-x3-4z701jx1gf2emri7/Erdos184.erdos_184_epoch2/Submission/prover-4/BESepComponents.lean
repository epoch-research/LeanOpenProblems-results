import FormalConjecturesUtil

/-! # Connected components after deleting one vertex

`ReachIn G D` records the supporting vertices of a walk explicitly. This keeps
all components in the original vertex type when the allowed domain decreases.
-/

namespace Erdos184.BackupExtraction.Sep
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {D C : Finset V} {x y z : V}

/-- Reachability in a specified vertex domain. -/
def ReachIn (G : SimpleGraph V) (D : Finset V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ u ∈ p.support, u ∈ D

private theorem stay (hx : x ∈ D) : ReachIn G D x x :=
  ⟨.nil, by simpa using hx⟩

private theorem oneStep (hx : x ∈ D) (hy : y ∈ D) (hxy : G.Adj x y) : ReachIn G D x y :=
  ⟨hxy.toWalk, by simpa [Adj.support_toWalk] using And.intro hx hy⟩

private theorem ReachIn.flip (h : ReachIn G D x y) : ReachIn G D y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun u hu => hp u (by simpa using hu)⟩

private theorem ReachIn.join (h : ReachIn G D x y) (h' : ReachIn G D y z) : ReachIn G D x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, fun u hu => ((p.mem_support_append_iff q).mp hu).elim (hp u) (hq u)⟩

theorem ReachIn.simple (h : ReachIn G D x y) :
    ∃ p : G.Walk x y, p.support.Nodup ∧ ∀ u ∈ p.support, u ∈ D := by
  classical
  obtain ⟨p, hp⟩ := h
  exact ⟨p.toPath, p.toPath.nodup_support, fun u hu => hp u (p.support_toPath_subset_support hu)⟩

/-- The component containing a chosen vertex, in the induced graph on `D`. -/
noncomputable def comp (G : SimpleGraph V) (D : Finset V) (x : V) : Finset V :=
  open scoped Classical in D.filter (ReachIn G D x)

private theorem mem_comp : y ∈ comp G D x ↔ y ∈ D ∧ ReachIn G D x y := by
  classical exact mem_filter

theorem comp_sub : comp G D x ⊆ D := fun _ hy => (mem_comp.mp hy).1

theorem root_mem_comp (hx : x ∈ D) : x ∈ comp G D x := mem_comp.mpr ⟨hx, stay hx⟩

/-- Closed under taking neighbors that lie in the allowed domain. -/
def ClosedIn (G : SimpleGraph V) (D A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ D, G.Adj u v → v ∈ A

theorem comp_closed : ClosedIn G D (comp G D x) := by
  intro u hu v hv huv
  obtain ⟨huD,hr⟩ := mem_comp.mp hu
  exact mem_comp.mpr ⟨hv, hr.join (oneStep huD hv huv)⟩

private theorem from_root {u : V} (hu : u ∈ comp G D x) : ReachIn G (comp G D x) x u := by
  classical
  obtain ⟨p, hp⟩ := (mem_comp.mp hu).2
  exact ⟨p, fun w hw => mem_comp.mpr ⟨hp w hw, p.takeUntil w hw,
    fun v hv => hp v (p.support_takeUntil_subset_support hw hv)⟩⟩

/-- All vertices of a component are connected by walks *inside the component*. -/
def Conn (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ReachIn G C u v

theorem comp_conn : Conn G (comp G D x) :=
  fun _ hu _ hv => (from_root hu).flip.join (from_root hv)

/-- Every child component left by erasing `x` from a connected set has an entry edge from `x`. -/
theorem child_entry [DecidableEq V] (hc : Conn G C) (hx : x ∈ C) (hz : z ∈ C.erase x) :
    ∃ w ∈ comp G (C.erase x) z, G.Adj x w := by
  obtain ⟨hzx,hzC⟩ := mem_erase.mp hz
  obtain ⟨p, hn, hp⟩ := (hc x hx z hzC).simple
  obtain ⟨w, hxw, q, rfl⟩ := Walk.exists_eq_cons_of_ne (Ne.symm hzx) p
  have hnot := (List.nodup_cons.mp hn).1
  have hq : ∀ u ∈ q.support, u ∈ C.erase x := by
    intro u hu
    exact mem_erase.mpr ⟨fun he => hnot (he ▸ hu), hp u (List.mem_cons_of_mem _ hu)⟩
  exact ⟨w, mem_comp.mpr ⟨hq w q.start_mem_support, ReachIn.flip ⟨q, hq⟩⟩, hxw⟩

/-- Either take one component of size at least `k`, or greedily combine smaller components.
Maximizing among closed sets of size at most `2*k` expresses the greedy stopping point. -/
theorem closed_chunk {k : ℕ} (hD : k ≤ D.card) (hb : ∀ z ∈ D, (comp G D z).card ≤ 2*k) :
    ∃ A ⊆ D, ClosedIn G D A ∧ k ≤ A.card ∧ A.card ≤ 2*k := by
  classical
  by_cases h : ∃ z ∈ D, k ≤ (comp G D z).card
  · obtain ⟨z,hz,hc⟩ := h
    exact ⟨_, comp_sub, comp_closed, hc, hb z hz⟩
  let fam := D.powerset.filter fun A => ClosedIn G D A ∧ A.card ≤ 2*k
  have he : ∅ ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [ClosedIn], by simp⟩
  obtain ⟨A, hA, hmax⟩ := fam.exists_max_image card ⟨_,he⟩
  obtain ⟨hAD,hcl,hsize⟩ := mem_filter.mp hA
  have hsub : A ⊆ D := mem_powerset.mp hAD
  refine ⟨A, hsub, hcl, ?_, hsize⟩
  by_contra! hs
  have hmiss : ¬ D ⊆ A := fun had => (Nat.not_le_of_lt hs) (hD.trans (card_le_card had))
  obtain ⟨z, hz, hn⟩ := not_subset.mp hmiss
  let B := comp G D z
  have hB : B.card < k := Nat.lt_of_not_ge (fun hc => h ⟨z,hz,hc⟩)
  have hAB : A ∪ B ∈ fam := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hsub comp_sub), ?_, ?_⟩
    · intro u hu v hv huv
      rcases mem_union.mp hu with hu | hu
      · exact mem_union_left _ (hcl u hu v hv huv)
      · exact mem_union_right _ (comp_closed u hu v hv huv)
    · have := card_union_le A B
      omega
  have hlt : A ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq =>
    hn (heq ▸ mem_union_right A (root_mem_comp hz : z ∈ B))⟩
  exact (Nat.not_le_of_lt (card_lt_card hlt)) (hmax _ hAB)

end Erdos184.BackupExtraction.Sep
