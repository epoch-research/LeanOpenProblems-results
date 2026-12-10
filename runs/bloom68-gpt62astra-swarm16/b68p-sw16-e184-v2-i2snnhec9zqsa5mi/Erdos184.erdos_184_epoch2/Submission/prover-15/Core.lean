import FormalConjecturesUtil

/-! Peeling finite graphs, with all vertex sets kept in one ambient type. -/

open SimpleGraph Finset
open scoped Classical
namespace EGCore
variable {V : Type*}

/-- Degree into a designated set, defined also for vertices outside that set. -/
noncomputable def degreeOn (G : SimpleGraph V) (s : Finset V) (v : V) : ℕ :=
  (s.filter (G.Adj v)).card

theorem degreeOn_mono (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) (v : V) :
    degreeOn G s v ≤ degreeOn G t v := Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem degreeOn_le_card (G : SimpleGraph V) (s : Finset V) (v : V) :
    degreeOn G s v ≤ s.card := Finset.card_filter_le _ _

theorem degreeOn_sdiff_add (G : SimpleGraph V) (s z : Finset V) (v : V) :
    degreeOn G s v ≤ degreeOn G (s \ z) v + z.card := by
  classical
  have h : s.filter (G.Adj v) ⊆ ((s \ z).filter (G.Adj v)) ∪ z := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  exact (Finset.card_le_card h).trans (Finset.card_union_le ..)

theorem degree_induce_eq (G : SimpleGraph V) (s : Finset V) (v : s) :
    (G.induce (s : Set V)).degree v = degreeOn G s v := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, degreeOn, ← Fintype.card_coe]
  apply Fintype.card_congr
  refine
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Minimum induced degree condition; the empty set is always feasible. -/
def HasFloor (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ∀ v ∈ s, k ≤ degreeOn G s v

/-- The largest vertex set with induced minimum degree at least `k` in `s`. -/
noncomputable def core (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Finset V :=
  ((s.powerset).filter (fun t ↦ HasFloor G t k)).biUnion id

theorem mem_core {G : SimpleGraph V} {s : Finset V} {k : ℕ} {v : V} :
    v ∈ core G s k ↔ ∃ t ⊆ s, HasFloor G t k ∧ v ∈ t := by
  classical
  simp [core, and_assoc]

theorem core_subset (G : SimpleGraph V) (s : Finset V) (k : ℕ) : core G s k ⊆ s := by
  intro v hv
  obtain ⟨t, ht, _, hvt⟩ := mem_core.mp hv
  exact ht hvt

theorem subset_core {G : SimpleGraph V} {s t : Finset V} {k : ℕ}
    (hst : t ⊆ s) (hk : HasFloor G t k) : t ⊆ core G s k :=
  fun _ hx ↦ mem_core.mpr ⟨t, hst, hk, hx⟩

theorem core_hasFloor (G : SimpleGraph V) (s : Finset V) (k : ℕ) :
    HasFloor G (core G s k) k := by
  intro v hv
  obtain ⟨t, hts, ht, hv⟩ := mem_core.mp hv
  exact (ht v hv).trans (degreeOn_mono G (subset_core hts ht) v)

theorem core_antitone (G : SimpleGraph V) (s : Finset V) : Antitone (core G s) := by
  intro i j hij v hv
  obtain ⟨t, ht, h, htv⟩ := mem_core.mp hv
  exact mem_core.mpr ⟨t, ht, fun u hu ↦ hij.trans (h u hu), htv⟩

theorem core_mono (G : SimpleGraph V) (k : ℕ) {s t : Finset V} (hst : s ⊆ t) :
    core G s k ⊆ core G t k := subset_core ((core_subset ..).trans hst) (core_hasFloor G s k)

theorem le_card_core {G : SimpleGraph V} {s : Finset V} {k : ℕ}
    (hne : (core G s k).Nonempty) : k ≤ (core G s k).card := by
  obtain ⟨v, hv⟩ := hne
  exact ((core_hasFloor G s k) v hv).trans (degreeOn_le_card ..)

theorem degreeOn_core_lt {G : SimpleGraph V} {s : Finset V} {k : ℕ} {v : V}
    (hv : v ∈ s) (hn : v ∉ core G s k) : degreeOn G (core G s k) v < k := by
  classical
  by_contra! h
  have hFloor : HasFloor G (insert v (core G s k)) k := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact h.trans (degreeOn_mono _ (Finset.subset_insert ..) _)
    · exact ((core_hasFloor G s k) w hw).trans (degreeOn_mono _ (Finset.subset_insert ..) _)
  exact hn (subset_core (Finset.insert_subset hv (core_subset ..)) hFloor (Finset.mem_insert_self ..))

theorem core_sdiff_trivial (G : SimpleGraph V) (s : Finset V) {k k' : ℕ} (h : k ≤ k') :
    core G (s \ core G s k) k' = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hmem
  have hv := core_subset G _ _ hmem
  exact (Finset.mem_sdiff.mp hv).2 <|
    core_antitone G s h (core_mono G k' Finset.sdiff_subset hmem)

/-- Sum of the degrees on one side of an arbitrary rectangle counts its ordered edges. -/
theorem degreeOn_swap (G : SimpleGraph V) (s t : Finset V) :
    ∑ v ∈ s, degreeOn G t v = ∑ w ∈ t, degreeOn G s w := by
  classical
  simp only [degreeOn, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun w _ ↦ Finset.sum_congr rfl (fun v _ ↦ by rw [G.adj_comm]))

theorem degreeOn_erase_sum {G : SimpleGraph V} {s : Finset V} {v : V} (hv : v ∈ s) :
    ∑ u ∈ s, degreeOn G s u = ∑ u ∈ s.erase v, degreeOn G (s.erase v) u + 2 * degreeOn G s v := by
  classical
  have h (u : V) : degreeOn G s u = degreeOn G (s.erase v) u + (if G.Adj u v then 1 else 0) := by
    conv_lhs => rw [← Finset.insert_erase hv]
    by_cases h : G.Adj u v <;> simp [degreeOn, Finset.filter_insert, h]
  have hv' : degreeOn G (s.erase v) v = degreeOn G s v := by simpa using (h v).symm
  rw [← Finset.add_sum_erase s _ hv]
  have et : ∑ u ∈ s.erase v, (if G.Adj u v then 1 else 0) = degreeOn G s v := by
    rw [← hv', degreeOn, Finset.card_filter]
    exact Finset.sum_congr rfl (fun w _ ↦ by rw [G.adj_comm])
  have hc := Finset.sum_congr (s₁ := s.erase v) rfl (fun u _ ↦ h u)
  rw [Finset.sum_add_distrib, et] at hc
  change ∑ u ∈ s.erase v, degreeOn G s u = _ at hc
  rw [hc]
  omega

theorem sum_degrees_bound_of_core_empty (G : SimpleGraph V) (s : Finset V) (k : ℕ)
    (he : core G s k = ∅) : ∑ u ∈ s, degreeOn G s u ≤ 2 * k * s.card := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hn : ¬ HasFloor G s k := by
      intro h
      have hsub := subset_core (s := s) (Finset.Subset.refl s) h
      simpa [he] using hs.mono hsub
    obtain ⟨v, hv, hd⟩ : ∃ v ∈ s, degreeOn G s v < k := by simpa [HasFloor] using hn
    have hle := core_mono G k (Finset.erase_subset v s)
    have hi := ih (s.erase v) (Finset.erase_ssubset hv)
      (Finset.subset_empty.mp (he ▸ hle))
    rw [degreeOn_erase_sum hv]
    have := Finset.card_erase_add_one hv
    nlinarith


theorem induced_edge_count_of_core_empty (G : SimpleGraph V) (s : Finset V) (k : ℕ)
    (he : core G s k = ∅) : (G.induce (s : Set V)).edgeFinset.card ≤ k * s.card := by
  classical
  have deg := (G.induce (s : Set V)).sum_degrees_eq_twice_card_edges
  simp only [degree_induce_eq] at deg
  change ∑ x : s, degreeOn G s x.val = _ at deg
  rw [Finset.sum_coe_sort] at deg
  have cnt := sum_degrees_bound_of_core_empty G s k he
  rw [deg, Nat.mul_assoc] at cnt
  omega

theorem degree_to_exterior_sum {G : SimpleGraph V} {s h : Finset V} {j : ℕ}
    (hsub : h ⊆ core G s j) :
    ∑ v ∈ h, degreeOn G (s \ core G s j) v ≤ (s \ core G s j).card * j := by
  classical
  rw [degreeOn_swap, ← Finset.sum_const_nat (f := fun _ ↦ j) (by simp)]
  apply Finset.sum_le_sum
  intro w hw
  obtain ⟨hws, hnot⟩ := Finset.mem_sdiff.mp hw
  exact (degreeOn_mono _ hsub _).trans (degreeOn_core_lt hws hnot).le

/-- Vertices whose degree into a designated exterior exceeds a cap. -/
noncomputable def hubs (G : SimpleGraph V) (h ext : Finset V) (D : ℕ) : Finset V :=
  h.filter (fun v ↦ D < degreeOn G ext v)

theorem hubs_subset (G : SimpleGraph V) (h ext : Finset V) (D : ℕ) : hubs G h ext D ⊆ h :=
  Finset.filter_subset _ _

theorem degreeOn_le_of_sdiff_hubs {G : SimpleGraph V} {h ext : Finset V} {D : ℕ} {v : V}
    (hv : v ∈ h \ hubs G h ext D) : degreeOn G ext v ≤ D := by
  simpa [hubs, (Finset.mem_sdiff.mp hv).1] using (Finset.mem_sdiff.mp hv).2

theorem hubs_pressure (G : SimpleGraph V) (h ext : Finset V) (D : ℕ) :
    (hubs G h ext D).card * (D+1) ≤ ∑ v ∈ h, degreeOn G ext v := by
  classical
  rw [← Finset.sum_const_nat (f := fun _ ↦ D+1) (by simp)]
  exact (Finset.sum_le_sum (s := hubs G h ext D) (g := degreeOn G ext)
    (fun v hv ↦ (Finset.mem_filter.mp hv).2)).trans
    (Finset.sum_le_sum_of_subset (hubs_subset ..))

theorem core_sdiff_hubs_floor {G : SimpleGraph V} (s ext : Finset V) (k D : ℕ) :
    let H := core G s k
    let Z := hubs G H ext D
    HasFloor G (H \ Z) (k - Z.card) := by
  intro H Z v hv
  have hd : k ≤ degreeOn G H v := core_hasFloor G s k v (Finset.mem_sdiff.mp hv).1
  have := degreeOn_sdiff_add G H Z v
  omega

end EGCore
