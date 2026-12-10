import Submission.HN.ResearchDense4.CrossingHigh
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected


namespace HN4.Chart
open Set Metric Filter
open scoped Topology


def ExactDoubleGerm (C : Chart) (p : Plane) (i j : Label) : Prop :=
  i ≠ j ∧ ∃ᶠ z in 𝓝 p, C.L z = {i,j}

theorem ExactDoubleGerm.symm {C : Chart} {p : Plane} {i j : Label}
    (h : C.ExactDoubleGerm p i j) : C.ExactDoubleGerm p j i :=
  ⟨h.1.symm, h.2.mono fun _ hz => hz.trans (Finset.pair_comm ..)⟩

theorem ExactDoubleGerm.names {C : Chart} {p : Plane} {i j : Label} (h : C.ExactDoubleGerm p i j) :
    i ∈ C.L p ∧ j ∈ C.L p := by
  constructor <;> apply C.mem_L.mpr <;> apply isClosed_iff_frequently.mp isClosed_closure p
  · exact h.2.mono fun z hz => C.mem_L.mp (by simp [hz])
  · exact h.2.mono fun z hz => C.mem_L.mp (by simp [hz])

private theorem list_nonempty (C : Chart) (z : Plane) : (C.L z).Nonempty := by
  have h := C.dense z
  rw [closure_iUnion_of_finite, mem_iUnion] at h
  obtain ⟨i,hi⟩ := h; exact ⟨i, C.mem_L.mpr hi⟩

private theorem core_list (C : Chart) {i : Label} {z : Plane} (hz : z ∈ C.U i) : C.L z = {i} := by
  ext j
  rw [Finset.mem_singleton, C.mem_L]
  exact ⟨fun hj => by
    by_contra hji
    exact disjoint_left.mp ((C.disj i j (Ne.symm hji)).closure_right (C.opened i)) hz hj,
    fun h => h ▸ subset_closure hz⟩


theorem exists_exactDoubleGerm_across_cut (C : Chart) (p : Plane) (S : Set Label)
    (h₀ : ∃ i ∈ C.L p, i ∈ S) (h₁ : ∃ j ∈ C.L p, j ∉ S) :
    ∃ i ∈ C.L p, ∃ j ∈ C.L p, i ∈ S ∧ j ∉ S ∧ C.ExactDoubleGerm p i j := by
  classical
  let A := ⋃ i : S, C.F i
  let B := ⋃ j : ↥(Sᶜ), C.F j
  have hA : IsClosed A := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hB : IsClosed B := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have cover (z : Plane) : z ∈ A ∪ B := by
    obtain ⟨i,hi⟩ := list_nonempty C z
    by_cases hs : i ∈ S
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,hs⟩, C.mem_L.mp hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hs⟩, C.mem_L.mp hi⟩)
  have germs : ∃ᶠ z in 𝓝 p, ∃ (i : S) (j : ↥(Sᶜ)), C.L z = {i.val,j.val} := by
    apply Metric.nhds_basis_ball.frequently_iff.mpr
    intro r hr
    let W := ball p r \ C.highSet
    have hW : IsConnected W := (C.isPathConnected_sdiff_highSet isOpen_ball (isConnected_ball hr)).isConnected
    have near (i : Label) (hi : i ∈ C.L p) : (W ∩ C.F i).Nonempty := by
      obtain ⟨z,hz,hzi⟩ := _root_.mem_closure_iff.mp (C.mem_L.mp hi) _ isOpen_ball (mem_ball_self hr)
      refine ⟨z, ⟨hz,?_⟩, subset_closure hzi⟩
      change ¬ 3 ≤ (C.L z).card
      simp [core_list C hzi]
    obtain ⟨i,hi,hiS⟩ := h₀
    obtain ⟨j,hj,hjS⟩ := h₁
    obtain ⟨a,ha,hai⟩ := near i hi
    obtain ⟨b,hb,hbj⟩ := near j hj
    obtain ⟨z,hz,hzA,hzB⟩ := isPreconnected_closed_iff.mp hW.isPreconnected A B hA hB
      (fun z _ => cover z) ⟨a,ha,mem_iUnion.mpr ⟨⟨i,hiS⟩, hai⟩⟩
      ⟨b,hb,mem_iUnion.mpr ⟨⟨j,hjS⟩, hbj⟩⟩
    obtain ⟨i', hi'⟩ := mem_iUnion.mp hzA
    obtain ⟨j', hj'⟩ := mem_iUnion.mp hzB
    have hij : i'.val ≠ j'.val := fun he => j'.property (he ▸ i'.property)
    refine ⟨z,hz.1,i',j',(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · simp [Finset.insert_subset_iff, C.mem_L.mpr hi', C.mem_L.mpr hj']
    · rw [Finset.card_pair hij]
      exact Nat.lt_succ_iff.mp (lt_of_not_ge hz.2)
  obtain ⟨i, hh⟩ := frequently_exists.mp germs
  obtain ⟨j, hh'⟩ := frequently_exists.mp hh
  have h : C.ExactDoubleGerm p i j := ⟨fun he => j.property (he ▸ i.property), hh'⟩
  exact ⟨i, h.names.1, j, h.names.2, i.property, j.property, h⟩


def exactDoubleGraph (C : Chart) (p : Plane) : SimpleGraph ↥(C.L p) where
  Adj i j := C.ExactDoubleGerm p i.val j.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩


theorem exactDoubleGraph_connected (C : Chart) (p : Plane) : (C.exactDoubleGraph p).Connected := by
  obtain ⟨i, hi⟩ := list_nonempty C p
  let : Nonempty ↥(C.L p) := ⟨⟨i, hi⟩⟩
  refine ⟨?_⟩
  intro a b
  by_contra hab
  let G := C.exactDoubleGraph p
  let S : Set Label := {i | ∃ hi : i ∈ C.L p, G.Reachable a ⟨i,hi⟩}
  obtain ⟨u,hu,v,hv,huS,hvS,hedge⟩ := C.exists_exactDoubleGerm_across_cut p S
    ⟨a.val,a.property,a.property,SimpleGraph.Reachable.rfl⟩
    ⟨b.val,b.property,fun ⟨_, hh⟩ => hab hh⟩
  obtain ⟨_, hreach⟩ := huS
  exact hvS ⟨hv, hreach.trans (show G.Adj ⟨u,hu⟩ ⟨v,hv⟩ from hedge).reachable⟩


theorem not_exactDoubleGerm_of_rim_patch (C : Chart) {p u : Plane} {a b : Label}
    (hu : ‖u‖ = 1) (hl : C.L (p + u) ⊆ {a,b}) : ¬ C.ExactDoubleGerm p a b :=
  fun h => h.2 (C.eventually_ne_pair_of_rim_patch hu h.1 hl)

end HN4.Chart
