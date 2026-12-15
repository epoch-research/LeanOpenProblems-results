import Submission.UniversalSubdivisionStrict
import Submission.UniversalOrbitLowerBridge

/-!
# Realizing the arithmetic orbit by actual rooted graphs

Every rational surplus in `(0,1)` is realized by a connected balanced
bipartite rooted graph with independent roots and exact reduced counts.  The
only extremal consequence proved here is the existing general *lower* bound
for all sufficiently large fixed powers.  The proposed two-apex upper
transfer is neither assumed nor claimed.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical
open E571UniversalOrbitArithmetic

namespace E571UniversalSubdivision

set_option maxHeartbeats 1200000

/-- A finite rooted graph together with all structural data needed to iterate
`Q`; the parameters are the actual nonroot and edge counts. -/
structure Realization (a b : ℕ) where
  V : Type
  [finiteV : Fintype V]
  [decidableV : DecidableEq V]
  F : SimpleGraph V
  U : Finset V
  c : V → Bool
  proper : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y
  connected : F.Connected
  bipartite : F.IsBipartite
  rootCover : RootCover F U
  balanced : E571Greedy.BalancedDensity F U
  nonroot : U.Nonempty
  root : ∃ w, w ∉ U
  nonrootCount : U.card = a
  edgeCount : F.edgeFinset.card = b

attribute [instance] Realization.finiteV Realization.decidableV

/-- The endpoint-rooted path is the reciprocal seed. -/
noncomputable def seedRealization (m : ℕ) (hm : 2 ≤ m) : Realization (m-1) m := by
  classical
  let F := E571ThetaFamily.path m hm
  let U := E571ThetaFamily.interior m
  have hbal : E571Greedy.BalancedDensity F U := E571ThetaFamily.path_balanced m hm
  have hU : U.Nonempty := by
    apply Finset.card_pos.mp
    simp [U]
    omega
  let hcolor := E571Densification.exists_bool_coloring F (E571ThetaFamily.path_bipartite m hm)
  let c := Classical.choose hcolor
  have hc := Classical.choose_spec hcolor
  exact {
    V := E571ThetaFamily.PathVertex m
    F := F
    U := U
    c := c
    proper := hc
    connected := (E571ThetaFamily.path_isTree m hm).connected
    bipartite := E571ThetaFamily.path_bipartite m hm
    rootCover := E571UniversalOrbitLowerBridge.root_cover_of_balanced F U hbal hU
    balanced := hbal
    nonroot := hU
    root := ⟨E571ThetaFamily.left m, E571ThetaFamily.left_not_mem_interior m⟩
    nonrootCount := E571ThetaFamily.interior_card m
    edgeCount := E571ThetaFamily.path_edge_count m hm }

/-- Iterate the actual operation, not merely its numerical recurrence. -/
noncomputable def extendRealization {a b : ℕ} (R : Realization a b) (k : ℕ) (hk : 1 ≤ k) :
    Realization (a+(k-1)*b) (a+k*b) := by
  classical
  let d := k-1
  have hd : d+1 = k := Nat.sub_add_cancel hk
  let V' := QVertex R.F R.c R.U d
  let U' := QNonroots R.F R.c R.U d
  let F' := Q R.F R.c R.U d
  let c' : V' → Bool := side Subtype.val
  have hc' : ∀ ⦃x y⦄, F'.Adj x y → c' x ≠ c' y := by
    intro x y hxy
    exact side_ne_of_adj (F := R.F) (c := R.c) (d := d)
      (occupiedApex R.c R.U) Subtype.val (by intro u; rfl) hxy
  have hn : U'.Nonempty := by
    obtain ⟨w,hw⟩ := R.nonroot
    exact ⟨old w, (old_mem_nonroots R.F R.c R.U d _ w).mpr hw⟩
  have hr : ∃ w, w ∉ U' := by
    obtain ⟨w,hw⟩ := R.root
    refine ⟨old w, ?_⟩
    intro h
    exact hw ((old_mem_nonroots R.F R.c R.U d (Occupied R.c R.U) w).mp h)
  have hcounts := Q_counts R.F R.c R.U d R.proper
  refine {
    V := V'
    F := F'
    U := U'
    c := c'
    proper := hc'
    connected := Q_connected R.F R.c R.U d R.proper R.connected
    bipartite := Q_bipartite R.F R.c R.U d
    rootCover := Q_rootCover R.F R.c R.U d R.rootCover
    balanced := Q_balanced R.F R.c R.U d R.proper R.balanced
    nonroot := hn
    root := hr
    nonrootCount := ?_
    edgeCount := ?_ }
  · simpa only [U', hcounts.1, R.nonrootCount, R.edgeCount, d]
  · simpa only [F', hcounts.2, R.nonrootCount, R.edgeCount, hd]

/-- The claimed count recurrence is realized by a fixed graph at every step. -/
theorem realize_counts (m : ℕ) (hm : 2 ≤ m) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k) :
    Nonempty (Realization (counts m ks).1 (counts m ks).2) := by
  induction ks with
  | nil => exact ⟨seedRealization m hm⟩
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (by simp)
    have hks' : ∀ j ∈ ks, 1 ≤ j := by
      intro j hj
      exact hks j (by simp [hj])
    obtain ⟨R⟩ := ih hks'
    exact ⟨extendRealization R k hk⟩

/-- Every rational in `(0,1)` has a connected balanced bipartite rooted
realization with the *exact reduced* nonroot and edge counts. -/
theorem rational_realization (x : ℚ) (hx0 : 0 < x) (hx1 : x < 1) :
    Nonempty (Realization (x.den - x.num.natAbs) x.den) := by
  obtain ⟨m,ks,hm,hks,hcounts,_⟩ := rational_exact_counts x hx0 hx1
  have h := realize_counts m hm ks hks
  rw [hcounts] at h
  exact h

/-- Connectedness and the distinct root/nonroot vertices rule out isolated
vertices, as needed by the general lower theorem. -/
theorem Realization.no_isolated {a b : ℕ} (R : Realization a b) :
    ∀ v, ∃ w, R.F.Adj v w := by
  obtain ⟨u,hu⟩ := R.nonroot
  obtain ⟨r,hr⟩ := R.root
  have hur : u ≠ r := by
    intro h
    subst r
    exact hr hu
  letI : Nontrivial R.V := ⟨⟨u,r,hur⟩⟩
  exact R.connected.preconnected.exists_adj_of_nontrivial


/-- For every rational surplus `x ∈ (0,1)`, the construction supplies one
fixed connected bipartite rooted graph with exact reduced counts, whose
ordinary disjoint powers have the lower exponent `1+x` for every sufficiently
large fixed power.  No upper bound is asserted. -/
theorem universal_rational_power_lower (x : ℚ) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ R : Realization (x.den - x.num.natAbs) x.den, ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
      (E571RootedPower.graph R.F R.U p).IsBipartite ∧
      (fun n : ℕ => (n : ℝ) ^ (1 + (x : ℝ))) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n (E571RootedPower.graph R.F R.U p) : ℝ)) := by
  obtain ⟨m,ks,hm,hks,hcounts,heval⟩ := rational_exact_counts x hx0 hx1
  have hbounds := counts_bounds m hm ks hks
  rw [hcounts] at hbounds
  have ha : 0 < x.den - x.num.natAbs := hbounds.1
  have hab : x.den - x.num.natAbs < x.den := hbounds.2
  have hb : 0 < x.den := x.den_pos
  have hq : (1 : ℚ) - ((x.den - x.num.natAbs : ℕ) : ℚ)/(x.den : ℚ) = x := by
    have h := counts_eval m hm ks hks
    rw [hcounts] at h
    exact h.symm.trans heval
  have hr : (1 : ℝ) - ((x.den - x.num.natAbs : ℕ) : ℝ)/(x.den : ℝ) = (x : ℝ) := by
    have hh := congrArg (fun q : ℚ => (q : ℝ)) hq
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using hh
  obtain ⟨R⟩ := rational_realization x hx0 hx1
  have hsize : R.U.card < 2*x.den := by
    rw [R.nonrootCount]
    omega
  obtain ⟨P,hP,hbound⟩ := E571UniversalOrbitLowerBridge.rpow_lower_all_large R.F R.U x.den
    R.balanced R.edgeCount hb hsize R.nonroot R.no_isolated R.bipartite
  have hexp : (2 : ℝ) - (R.U.card : ℝ)/(x.den : ℝ) = 1 + (x : ℝ) := by
    rw [R.nonrootCount]
    linarith
  refine ⟨R,P,hP,?_⟩
  intro p hp
  exact ⟨E571RootedPower.graph_bipartite R.F R.U p R.bipartite, by
    simpa only [hexp] using hbound p hp⟩

end E571UniversalSubdivision
