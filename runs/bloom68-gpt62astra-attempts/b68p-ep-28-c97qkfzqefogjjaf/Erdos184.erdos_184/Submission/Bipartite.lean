import Submission.BatchesPaths
import Submission.Tours
import Submission.Split
import Submission.PotentialAuxGraph

/-! # A linear partition bound for bipartite graphs

Choose a largest even subset of the edges. If its complement had more edges
than there are vertices, two distinct subsets of the complement would have the
same degree parities. Their symmetric difference could enlarge the even subset.
-/

namespace EG

open scoped symmDiff

variable {V : Type*} [DecidableEq V]

private theorem deg_union_of_disjoint {A B : ES V} (hd : Disjoint A B) (v : V) :
    deg (A ∪ B) v = deg A v + deg B v := by
  unfold deg
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))

/-- The common incidences cancel when degree parities are compared. -/
private theorem even_deg_symmDiff (A B : ES V) (v : V)
    (h : Even (deg A v) ↔ Even (deg B v)) : Even (deg (A ∆ B) v) := by
  have split (X Y : ES V) : deg (X \ Y) v + deg (X ∩ Y) v = deg X v := by
    rw [← deg_union_of_disjoint (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
  rw [← split A B, ← split B A, Finset.inter_comm B A] at h
  simp only [Nat.even_add] at h
  rw [Finset.symmDiff_def,
    deg_union_of_disjoint (Finset.sdiff_disjoint.mono_right Finset.sdiff_subset), Nat.even_add]
  tauto

/-- More edges than vertices force a nonempty even edge subset by pigeonhole. -/
private theorem exists_nonempty_even {U : Finset V} {E : ES V} (hG : Good U E)
    (hlt : U.card < E.card) : ∃ T ⊆ E, T.Nonempty ∧ ∀ v, Even (deg T v) := by
  let signature (A : ES V) := U.filter fun v => Even (deg A v)
  have hc : U.powerset.card < E.powerset.card := by
    simpa only [Finset.card_powerset] using Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
  obtain ⟨A, hA, B, hB, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := signature) (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset ..))
  have hT : A ∆ B ⊆ E := Finset.symmDiff_subset_union.trans
    (Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
  refine ⟨_, hT, Finset.symmDiff_nonempty.mpr hne, fun v => ?_⟩
  by_cases hv : v ∈ U
  · have hm : v ∈ signature A ↔ v ∈ signature B := heq ▸ Iff.rfl
    apply even_deg_symmDiff
    simpa [signature, hv] using hm
  · have hzero : deg (A ∆ B) v = 0 := by
      rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hvE
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvE
      exact hv (hG _ _ (hT he)).2.1
    simp [hzero]

/-- At most `U.card` edges lie outside a maximum even subset. -/
private theorem exists_even_core {U : Finset V} {E : ES V} (hG : Good U E) :
    ∃ F ⊆ E, (∀ v, Even (deg F v)) ∧ (E \ F).card ≤ U.card := by
  classical
  let cores := E.powerset.filter fun F => ∀ v, Even (deg F v)
  have hempty : ∅ ∈ cores := Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset _, fun _ => by simp [deg]⟩
  obtain ⟨F, hF, hmax⟩ := cores.exists_max_image Finset.card ⟨_, hempty⟩
  obtain ⟨hpow, heven⟩ := Finset.mem_filter.mp hF
  have hsub := Finset.mem_powerset.mp hpow
  refine ⟨F, hsub, heven, ?_⟩
  by_contra! hlt
  obtain ⟨T, hT, hne, heT⟩ := exists_nonempty_even (Potential.good_sdiff hG F) hlt
  have hd : Disjoint F T := Finset.disjoint_sdiff.mono_right hT
  have hFT : F ∪ T ∈ cores := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.union_subset hsub (hT.trans Finset.sdiff_subset)),
      fun v => by rw [deg_union_of_disjoint hd]; exact (heven v).add (heT v)⟩
  have hle := hmax _ hFT
  rw [Finset.card_union_of_disjoint hd] at hle
  have := Finset.card_pos.mpr hne
  omega

/-- A bipartite graph on `U` partitions into at most `2 * U.card` cycles and edges. -/
theorem bipartiteSolver {V : Type*} [d : DecidableEq V] : Batches.BipartiteSolver V := by
  let ord : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  obtain rfl : d = ord.toDecidableEq := Subsingleton.elim ..
  intro U E hG ⟨S, hSU, hcut⟩
  obtain ⟨F, hF, hev, hc⟩ := exists_even_core hG
  have hGF := Potential.good_subset hG hF
  have cutF : cuts U F := ⟨S, hSU, fun a b h => hcut a b (hF h)⟩
  obtain ⟨W, hp, hw, hd⟩ := low_desc_tours U F hGF hev
  have pF := part_of_low_desc U F hGF cutF W hp hw hd
  have pS := Potential.part_singles (Potential.good_sdiff hG F)
  exact (Potential.part_glue hF pF pS).weaken (by omega)

end EG
