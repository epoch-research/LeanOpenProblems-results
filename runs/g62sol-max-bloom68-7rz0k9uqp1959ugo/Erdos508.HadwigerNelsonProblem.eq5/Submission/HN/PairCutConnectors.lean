import Submission.HN.PairCutConnected
import Submission.HN.Collar

/-! # Pair connectors at the root

The three edges of a label triangle cannot all have a nontrivial pair
continuum through the same point. Thus at least one edge of each surviving
triangle is removable on an isolated meridian by compact-component
separation, even if that edge is not a rim-menu cut.
-/

open Set

namespace HN.Rim

/-- A genuine pair continuum through the root, with at least one other point. -/
def HasPairConnector (P : Paint) (p : ℂ) (i j : Label) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ p ∈ K ∧ K ⊆ P.F i ∩ P.F j ∧ ∃ q ∈ K, q ≠ p

theorem no_triangle_pairConnectors (P : Paint) {p : ℂ} {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (Kij : HasPairConnector P p i j) (Kik : HasPairConnector P p i k)
    (Kjk : HasPairConnector P p j k) : False := by
  obtain ⟨A,_,hAc,hAp,hAs,a,ha,ha'⟩ := Kij
  obtain ⟨B,_,hBc,hBp,hBs,b,hb,hb'⟩ := Kik
  obtain ⟨C,_,hCc,hCp,hCs,c,hc,hc'⟩ := Kjk
  exact P.no_contact_triangle hij hik hjk
    (IsPreconnected.union p hAp hBp hAc.isPreconnected hBc.isPreconnected)
    (IsPreconnected.union p hAp hCp hAc.isPreconnected hCc.isPreconnected)
    (IsPreconnected.union p hBp hCp hBc.isPreconnected hCc.isPreconnected)
    (union_subset (hAs.trans inter_subset_left) (hBs.trans inter_subset_left))
    (union_subset (hAs.trans inter_subset_right) (hCs.trans inter_subset_left))
    (union_subset (hBs.trans inter_subset_right) (hCs.trans inter_subset_right))
    (Or.inl hAp) (Or.inl hAp) (Or.inl hBp)
    ⟨a, ⟨Or.inl ha, Or.inl ha⟩, ha'⟩
    ⟨b, ⟨Or.inr hb, Or.inl hb⟩, hb'⟩
    ⟨c, ⟨Or.inr hc, Or.inr hc⟩, hc'⟩

theorem triangle_missing_pairConnector (P : Paint) {p : ℂ} {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ HasPairConnector P p i j ∨ ¬ HasPairConnector P p i k ∨ ¬ HasPairConnector P p j k := by
  by_contra! h
  exact no_triangle_pairConnectors P hij hik hjk h.1 h.2.1 h.2.2

/-- Without a connector the component at the root in any compact pair window is trivial. -/
theorem pairConnector_component_eq_singleton (P : Paint) {p : ℂ} {i j : Label} {D : Set ℂ}
    (hD : IsCompact D) (hp : p ∈ D ∩ (P.F i ∩ P.F j)) (hn : ¬ HasPairConnector P p i j) :
    connectedComponentIn (D ∩ (P.F i ∩ P.F j)) p = {p} := by
  let Z := D ∩ (P.F i ∩ P.F j)
  have hZ : IsCompact Z := hD.inter_right ((P.isClosed_F i).inter (P.isClosed_F j))
  apply Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponentIn hp,?_⟩
  intro q hq
  by_contra hne
  exact hn ⟨connectedComponentIn Z p, Planar.isCompact_connectedComponentIn hZ p,
    isConnected_connectedComponentIn_iff.mpr hp, mem_connectedComponentIn hp,
    (connectedComponentIn_subset Z p).trans inter_subset_right, q, hq, hne⟩

/-- The pair obstacle in a compact window can be separated at the root from a closed
set not containing the root, even after adjoining a compact totally disconnected set.
For a meridian, the latter set is the triple locus and `B` is the outside boundary. -/
theorem compact_partition_of_no_pairConnector (P : Paint) {p : ℂ} {i j : Label}
    {D T B : Set ℂ} (hD : IsCompact D) (hT : IsCompact T) (htd : IsTotallyDisconnected T)
    (hB : IsClosed B) (hpB : p ∉ B) (hp : p ∈ D ∩ (P.F i ∩ P.F j))
    (hn : ¬ HasPairConnector P p i j) :
    ∃ L R : Set ℂ, IsCompact L ∧ IsCompact R ∧ L ∪ R = (D ∩ (P.F i ∩ P.F j)) ∪ T ∧
      Disjoint L R ∧ p ∈ L ∧ Disjoint L B := by
  let A := D ∩ (P.F i ∩ P.F j)
  have hA : IsCompact A := hD.inter_right ((P.isClosed_F i).inter (P.isClosed_F j))
  have hU : IsCompact (A ∪ T) := hA.union hT
  have hcomp : connectedComponentIn (A ∪ T) p = {p} :=
    (Planar.connectedComponentIn_union_totallyDisconnected hp hA.isClosed htd hU).trans
      (pairConnector_component_eq_singleton P hD hp hn)
  obtain ⟨L,R,hL,hR,hcov,hLR,hLB,hRₚ⟩ := Planar.exists_compact_partition hU
    (A := {p}) isClosed_singleton hB (by
      rintro x ⟨_,hx⟩
      rw [mem_singleton_iff] at hx
      subst x
      rw [hcomp]
      exact disjoint_singleton_left.mpr hpB)
  have hpU : p ∈ L ∪ R := hcov.symm ▸ (show p ∈ A ∪ T from Or.inl hp)
  have hpL := hpU.resolve_right (fun h ↦ disjoint_left.mp hRₚ h (mem_singleton p))
  exact ⟨L,R,hL,hR,hcov,hLR,hpL,hLB⟩

end HN.Rim
