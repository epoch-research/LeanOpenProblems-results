import Submission.EG.ReservoirDescent
import Submission.EG.RouteStep

/-! # Greedy linkage in a thin reservoir

We reuse the *accounting* of `Route.State` (`card_hot`, `install`), but not its
expansion-based path finder. The only path-finding hypothesis on `U` is that
it hits the backward sets of the original graph. Requests are occurrences:
parallel requests and equal endpoints are allowed.
-/
namespace EG.Reservoir
open Route
noncomputable section

/-- Occurrences with at least one end at `v`. A trivial request counts once. -/
def endLoad {m : ℕ} (x y : Fin m → ℕ) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun i => v = x i ∨ v = y i).card

/-- Output on one color. All vertices and hence all edges of every returned
word are in the indicated reservoir, including for trivial requests. -/
structure Linkage {m : ℕ} (E : Edges) (U : VSet) (x y : Fin m → ℕ) (len : ℝ) where
  paths : Fin m → List ℕ
  path : ∀ i, Path E U (x i) (y i) (paths i)
  length : ∀ i, ((line (paths i)).length : ℝ) ≤ len
  edge_disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (pathEdges (paths i)) (pathEdges (paths j))

theorem Linkage.used_inside {m : ℕ} {E U} {x y : Fin m → ℕ} {len} (q : Linkage E U x y len) :
    usedEdges Finset.univ q.paths ⊆ inside E U :=
  Finset.biUnion_subset.mpr fun i _ => (q.path i).edges_inside

/-- Routing from the deterministic layer/hit interface. The extra bans are
private to each request and apply to internal vertices only. The first term
of `hroom` counts hot vertices; the last term counts spent neighbors of the
two vertices involved in descent. -/
theorem route_of_hits {E : Edges} {S U : VSet} {a b T D B len : ℝ} {L m : ℕ}
    (hU : U ⊆ S) (hcov : ∀ r ∈ U, ∀ o ∈ U, layer E S r o a L = S)
    (hits : BackHits E S U a b L) (hT : 0 < T) (hlen : (L+1 : ℕ) ≤ len)
    (hroom : 2*(m : ℝ)*(L+1)/T + B + 2*(T+2+D) < b)
    (x y : Fin m → ℕ) (hend : ∀ i, x i ∈ U ∧ y i ∈ U)
    (hload : ∀ v ∈ U, (endLoad x y v : ℝ) ≤ D)
    (extra : Fin m → VSet) (hextra : ∀ i, ((extra i).card : ℝ) ≤ B) :
    ∃ q : Linkage E U x y len, ∀ i, (q.paths i).toFinset ⊆ U \ (extra i \ {x i, y i}) := by
  classical
  let q (i : Fin m) : Request := ⟨x i, y i, i.val, extra i⟩
  have inj {i j : Fin m} (h : (q i).packet = (q j).packet) : i = j := Fin.ext h
  have select (I : Finset (Fin m)) : ∃ p, State q E U (8*T) (L+1) I p := by
    induction I using Finset.induction_on with
    | empty => exact ⟨_, State.empty (by positivity) (fun _ => [])⟩
    | @insert i I hi ih =>
      obtain ⟨p, st⟩ := ih
      let F := usedEdges I p
      let H := hot F U T
      let ban := (H ∪ extra i) \ (q i).ends
      have hF (v) (hv : v ∈ U) : ((nbr F v U).card : ℝ) ≤ T+2+D := by
        have hsub := Finset.card_le_card (Finset.filter_subset_filter (fun j => v ∈ (q j).ends) (Finset.subset_univ I))
        have hh : load q I v ≤ endLoad x y v := by simpa only [load, endLoad, q, Request.ends, Finset.mem_insert, Finset.mem_singleton] using hsub
        have hh' : (load q I v : ℝ) ≤ endLoad x y v := by exact_mod_cast hh
        linarith only [st.degree v hv, hh', hload v hv]
      have hH := st.card_hot (m := m) (by positivity) (by simp)
      have hH' : (H.card : ℝ) ≤ 2*(m : ℝ)*(L+1)/T := by
        simpa only [show 8*T/8 = T by ring, Nat.cast_add, Nat.cast_one, H, F] using hH
      have hban : ban.card ≤ H.card + (extra i).card := (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_union_le ..)
      have hban' : (ban.card : ℝ) ≤ H.card + ((extra i).card : ℝ) := by exact_mod_cast hban
      have hx : x i ∈ U \ ban := Finset.mem_sdiff.mpr ⟨(hend i).1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [q, Request.ends])⟩
      have hy : y i ∈ U \ ban := Finset.mem_sdiff.mpr ⟨(hend i).2, fun h => (Finset.mem_sdiff.mp h).2 (by simp [q, Request.ends])⟩
      obtain ⟨l, hl, hcap⟩ := descend hU (hcov _ (hend i).2 _ (hend i).1) hits hF
        (by linarith only [hban', hH', hextra i, hroom]) hx hy
      have sub : U \ ban ⊆ (q i).allowed U := by
        intro v hv
        obtain ⟨hvu,hvb⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_sdiff.mpr ⟨hvu, fun h => hvb (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩)⟩
      apply Exists.intro _ (st.install hi (l := l) ?_)
      refine ⟨⟨hl.mono (Finset.Subset.refl _) sub, hcap, fun _ hn he => (hn (inj he)).elim⟩,
        fun j hj he => (hi (inj he ▸ hj)).elim, ?_⟩
      intro v hv hn
      rw [show 8*T/8 = T by ring]
      apply lt_of_not_ge
      intro hhot
      obtain ⟨hvu,hvb⟩ := Finset.mem_sdiff.mp (hl.vertices hv)
      exact hvb (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (mem_hot.mpr ⟨hvu,hhot⟩), hn⟩)
  obtain ⟨p, st⟩ := select Finset.univ
  have fits (i) := st.fits i (Finset.mem_univ i)
  exact ⟨⟨p, fun i => (fits i).path.mono (Finset.Subset.refl _) Finset.sdiff_subset,
    fun i => (Nat.cast_le.mpr (fits i).length).trans hlen,
    fun {i j} hn => (st.pairs i (Finset.mem_univ _) j (Finset.mem_univ _) hn).edges⟩,
    fun i => (fits i).path.vertices⟩

end
end EG.Reservoir
