import Submission.UniversalSubdivisionRealization

/-!
# Strict balance of the endpoint-rooted path seed

Every nonempty set of path interiors has at least one more incident edge
than vertices.  This proves strict balance on every nonempty proper subset.
-/

open Finset SimpleGraph
open scoped Classical
open E571CanonicalGraph E571CanonicalTree E571UniversalOrbitSlack

namespace E571UniversalSubdivision

/-- Every nonempty set of core path vertices touches a marked leaf or starts
a noninitial run. -/
theorem path_core_extra_edge {a : ℕ} (ha : 0 < a) (S : Finset (Fin a))
    (hS : S.Nonempty) :
    1 ≤ (starts S).card + (markedHits (floorParent ha (by decide : 0 < 1)) S).card := by
  classical
  let i := S.min' hS
  have hi : i ∈ S := S.min'_mem hS
  by_cases h0 : i.val = 0
  · have hzero : (⟨0, ha⟩ : Fin a) ∈ S := by
      have he : i = ⟨0, ha⟩ := Fin.ext h0
      simpa only [he] using hi
    have hmark : (⟨0, by decide⟩ : Fin 1) ∈ markedHits (floorParent ha (by decide)) S := by
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [first_mark_at_zero]
      exact hzero
    have hcard : 0 < (markedHits (floorParent ha (by decide : 0 < 1)) S).card :=
      Finset.card_pos.mpr ⟨_,hmark⟩
    omega
  · have hipos : 0 < i.val := by omega
    have hn : previous i ∉ S := by
      intro hp
      have hmin : i ≤ previous i := S.min'_le (previous i) hp
      have hp' := previous_succ i hipos
      have hv : i.val ≤ (previous i).val := hmin
      omega
    have hstart : i ∈ starts S := by
      apply Finset.mem_filter.mpr
      exact ⟨mem_univ _, hi, hipos, hn⟩
    have hcard : 0 < (starts S).card := Finset.card_pos.mpr ⟨_,hstart⟩
    omega

/-- The seed has strictly more incident edges than selected interior vertices. -/
theorem path_interior_incident_extra (m : ℕ) (hm : 2 ≤ m)
    (S : Finset (E571ThetaFamily.PathVertex m))
    (hS : S ⊆ E571ThetaFamily.interior m) (hSn : S.Nonempty) :
    S.card + 1 ≤ (E571Greedy.incidentEdges (E571ThetaFamily.path m hm) S).card := by
  classical
  let A : Finset (Fin (m-1)) := univ.filter fun i => (Sum.inl i : E571ThetaFamily.PathVertex m) ∈ S
  have hAS : coreSet (k := 1) A = S := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro v hv
      have hv' := hS hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv'
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _,hv⟩, rfl⟩
  have hAn : A.Nonempty := by
    obtain ⟨v,hv⟩ := hSn
    have hv' : v ∈ coreSet (k := 1) A := hAS ▸ hv
    obtain ⟨i,hi,_⟩ := Finset.mem_image.mp hv'
    exact ⟨i,hi⟩
  have hac : A.card = S.card := by rw [←hAS, coreSet_card]
  have h := incident_lower_bound (floorParent (a := m-1) (k := 1) (by omega) (by decide)) A
  have hplus := path_core_extra_edge (a := m-1) (by omega) A hAn
  rw [hAS, hac] at h
  change S.card + (starts A).card + (markedHits (floorParent (a := m-1) (k := 1)
    (by omega) (by decide)) A).card ≤
    (E571Greedy.incidentEdges (E571ThetaFamily.path m hm) S).card at h
  omega

/-- The endpoint-rooted `m`-edge path is strictly balanced. -/
theorem path_strictBalanced (m : ℕ) (hm : 2 ≤ m) :
    StrictBalanced (E571ThetaFamily.path m hm) (E571ThetaFamily.interior m) := by
  intro S hS hSn hSp
  have hinc := path_interior_incident_extra m hm S hS hSn
  have hlt : S.card < (E571ThetaFamily.interior m).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS,hSp⟩)
  rw [E571ThetaFamily.path_edge_count, E571ThetaFamily.interior_card]
  rw [E571ThetaFamily.interior_card] at hlt
  have hm' : m-1+1 = m := by omega
  have hmull := Nat.mul_le_mul_left (m-1) hinc
  nlinarith


/-- All the actual graphs in the reciprocal-seed `Q` orbit can be chosen
strictly balanced, with their exact numerical counts. -/
theorem strictly_realize_counts (m : ℕ) (hm : 2 ≤ m) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k) :
    ∃ R : Realization (E571UniversalOrbitArithmetic.counts m ks).1
        (E571UniversalOrbitArithmetic.counts m ks).2, StrictBalanced R.F R.U := by
  induction ks with
  | nil =>
    refine ⟨seedRealization m hm, ?_⟩
    exact path_strictBalanced m hm
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (by simp)
    have hks' : ∀ j ∈ ks, 1 ≤ j := by
      intro j hj
      exact hks j (by simp [hj])
    obtain ⟨R,hR⟩ := ih hks'
    have ha : 0 < R.U.card := Finset.card_pos.mpr R.nonroot
    have hb : 0 < R.F.edgeFinset.card := by
      rw [R.edgeCount]
      have h := E571UniversalOrbitArithmetic.counts_bounds m hm ks hks'
      omega
    refine ⟨extendRealization R k hk, ?_⟩
    change StrictBalanced (Q R.F R.c R.U (k-1)) (QNonroots R.F R.c R.U (k-1))
    exact (Q_strictBalanced_iff R.F R.c R.U (k-1) R.proper R.rootCover ha hb).mpr hR

/-- Every rational surplus in `(0,1)` has a strictly balanced connected
bipartite rooted realization with its exact reduced counts. -/
theorem rational_strict_realization (x : ℚ) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ R : Realization (x.den - x.num.natAbs) x.den, StrictBalanced R.F R.U := by
  obtain ⟨m,ks,hm,hks,hcounts,_⟩ :=
    E571UniversalOrbitArithmetic.rational_exact_counts x hx0 hx1
  have h := strictly_realize_counts m hm ks hks
  rw [hcounts] at h
  exact h


/-- The very same strictly balanced realization has the ordinary disjoint
power lower bound `Ω(n^(1+x))` for every sufficiently large fixed power.
No upper bound is assumed or concluded. -/
theorem universal_rational_strict_power_lower (x : ℚ) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ R : Realization (x.den - x.num.natAbs) x.den,
      StrictBalanced R.F R.U ∧ ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
        (E571RootedPower.graph R.F R.U p).IsBipartite ∧
        (fun n : ℕ => (n : ℝ) ^ (1 + (x : ℝ))) =O[Filter.atTop]
          (fun n : ℕ => (SimpleGraph.extremalNumber n (E571RootedPower.graph R.F R.U p) : ℝ)) := by
  obtain ⟨m,ks,hm,hks,hcounts,heval⟩ :=
    E571UniversalOrbitArithmetic.rational_exact_counts x hx0 hx1
  have hbounds := E571UniversalOrbitArithmetic.counts_bounds m hm ks hks
  rw [hcounts] at hbounds
  have hab : x.den - x.num.natAbs < x.den := hbounds.2
  have hb : 0 < x.den := x.den_pos
  have hq : (1 : ℚ) - ((x.den - x.num.natAbs : ℕ) : ℚ)/(x.den : ℚ) = x := by
    have h := E571UniversalOrbitArithmetic.counts_eval m hm ks hks
    rw [hcounts] at h
    exact h.symm.trans heval
  have hr : (1 : ℝ) - ((x.den - x.num.natAbs : ℕ) : ℝ)/(x.den : ℝ) = (x : ℝ) := by
    have hh := congrArg (fun q : ℚ => (q : ℝ)) hq
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using hh
  obtain ⟨R,hstrict⟩ := rational_strict_realization x hx0 hx1
  have hsize : R.U.card < 2*x.den := by
    rw [R.nonrootCount]
    omega
  obtain ⟨P,hP,hbound⟩ := E571UniversalOrbitLowerBridge.rpow_lower_all_large R.F R.U x.den
    R.balanced R.edgeCount hb hsize R.nonroot R.no_isolated R.bipartite
  have hexp : (2 : ℝ) - (R.U.card : ℝ)/(x.den : ℝ) = 1 + (x : ℝ) := by
    rw [R.nonrootCount]
    linarith
  refine ⟨R,hstrict,P,hP,?_⟩
  intro p hp
  exact ⟨E571RootedPower.graph_bipartite R.F R.U p R.bipartite, by
    simpa only [hexp] using hbound p hp⟩

end E571UniversalSubdivision
