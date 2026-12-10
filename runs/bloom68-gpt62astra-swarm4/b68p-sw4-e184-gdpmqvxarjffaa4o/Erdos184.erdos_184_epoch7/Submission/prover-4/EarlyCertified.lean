import Submission.Prepared
import Submission.LowFromColors
import Submission.HighRunStar
import Submission.LateInputs
import Submission.HighOracle

/-!
# The early rounds on a prepared graph

Start with the low packing from the *same* sample used in both high rounds.
Delete its edges from each touched star. Where the star paths are closed, keep
the auxiliary blacklist distinct from the actual packing; book future ports
against just the auxiliary router state.
-/

namespace EG.Prepared

open SimpleGraph Finset High Elim Erdos184.Core

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {F : Finset V} {r : ℕ}

private theorem low_start (p : Prepared G F r) :
    ∃ lo, IsPacking G lo ∧ lo.card ≤ 15*Fintype.card V ∧
      LowCovered G p.S p.setup.label p.setup.parts lo ∧
      ∀ e ∈ packed lo, ∀ z ∈ e, z ∉ p.R false ∧ z ∉ p.R true := by
  obtain ⟨lo, hLo, hCount, hCover, hFoot⟩ := p.setup.exists_low_packing p.cert p.hmin p.hmax p.hr
  refine ⟨lo,hLo,hCount,?_,?_⟩
  · intro x hx y hxy hlabel
    exact hCover (Low.mem_lowEdges.mpr ⟨y,(p.setup.mem_low_iff y).mpr hlabel,x,hx,hxy.symm,rfl⟩)
  · intro e he z hz
    suffices ∀ j, z ∉ p.R j from ⟨this false,this true⟩
    intro j hR
    rcases hFoot e he with h | ⟨a,ha,b,hb,rfl⟩
    · obtain ⟨b,hb,a,ha,_,rfl⟩ := Low.mem_lowEdges.mp h
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact disjoint_left.mp (p.cert.sel_high j) ha hR
      · exact disjoint_left.mp (p.cert.high j).disjoint_low hR hb
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact disjoint_left.mp (p.cert.star_high j) ha hR
      · exact (mem_union.mp hb).elim (fun hs ↦ disjoint_left.mp (p.cert.sel_high j) hs hR)
          (fun hs ↦ disjoint_left.mp (p.cert.star_high j) hs hR)

open scoped Classical in
/-- Witnesses for the early phase contracts of `High.finishStages`. -/
theorem earlyCertified (p : Prepared G F r) :
    ∃ lo star, Nonempty (EarlySpend G p.setup.label p.S (p.R false) (p.R true) r (RouterState r) lo star) ∧
      IsPacking G lo ∧ IsPacking (G.deleteEdges (packed lo)) star ∧
      lo.card ≤ 15 * Fintype.card V ∧ star.card ≤ 4 * Fintype.card V ∧
      LowCovered G p.S p.setup.label p.setup.parts lo ∧ StarCovered p.d p.S lo star := by
  classical
  obtain ⟨lo,hlo,hcount,hlow,havoid⟩ := low_start p
  let H (q : Finset V) : SimpleGraph V :=
    fromEdgeSet {e | e ∈ p.d.star q ∧ e ∈ incEdges G p.S ∧ e ∉ packed lo}
  have edge {q : Finset V} {e : Sym2 V} :
      e ∈ (H q).edgeSet ↔ e ∈ p.d.star q ∧ e ∈ incEdges G p.S ∧ e ∉ packed lo := by
    dsimp only [H]
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff]
    exact ⟨And.left, fun h ↦ ⟨h,G.not_isDiag_of_mem_edgeSet (p.d.star_subset_edgeSet q h.1)⟩⟩
  have endpoints (q : Finset V) (e : Sym2 V) (he : e ∈ (H q).edgeSet) :=
    (p.d.star_ends q e (edge.mp he).1).2
  have hcross (q : Finset V) (_hq : q ∈ p.setup.parts) (e : Sym2 V) (he : e ∈ (H q).edgeSet) :
      ¬(Sym2.map p.setup.label e).IsDiag := by
    obtain ⟨c,_,y,_,hne,hy,_,rfl⟩ := endpoints _ _ he
    simpa only [Sym2.map_mk,Sym2.mk_isDiag_iff, hy] using hne
  let paths := starPathsOfEdges p.setup.label p.setup.parts p.d.center H
    (fun q _ c hc ↦ (p.d.centers_out q c hc).2) (by
      intro q _ e he; obtain ⟨c,hc,y,_,_,hy,_,ee⟩ := endpoints _ _ he
      exact ⟨c,hc,y,hy,ee⟩) (by
      intro q _ q' _ hne; apply Set.disjoint_left.mpr
      intro e h1 h2; exact disjoint_left.mp (p.d.star_disj hne) (edge.mp h1).1 (edge.mp h2).1)
  let goal := G.deleteEdges (packed lo)
  have mem_goal {e} : e ∈ goal.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ packed lo := by
    simp [goal,edgeSet_deleteEdges]
  obtain ⟨a⟩ := runStar G goal p.setup.label p.setup.parts (p.R false) p.d.center H paths
    r 0 ∅ (RouterState r) p.hr p.hmin p.hmax p.d.count (p.setup.batchOracle (p.cert.high false) p.hr p.hmax)
    (by decide) (RouterState.empty r) (by
      intro q _; apply edgeSet_subset_edgeSet.mp
      intro e he; exact mem_goal.mpr ⟨p.d.star_subset_edgeSet q (edge.mp he).1, (edge.mp he).2.2⟩) hcross
    (by intro e he _ loc; obtain ⟨z,hz,hR⟩ := loc.2.1; exact mem_goal.mpr ⟨he,fun h ↦ (havoid e h z hz).1 hR⟩)
  have hU (v : V) : (univ.filter (fun y ↦ s(v,y) ∈ a.used)).card ≤ r^710 := by
    simpa only [Nat.zero_add, Nat.one_mul, usedNeighbors_eq_filter] using a.state.load_le v
  have hown (x : V) (hx : x ∈ p.S) :
      r^978 ≤ ((p.R false).filter (fun y ↦ G.Adj x y ∧ p.setup.label x = p.setup.label y)).card := by
    obtain ⟨hxQ,hQ⟩ := p.selected_core hx
    have hd := (p.cert.high false).core (p.setup.label x) hQ x hxQ
    rw [degreeIn_eq_card_filter] at hd
    refine hd.trans (card_le_card ?_)
    intro y hy; obtain ⟨hy,hadj⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_inter.mp hy).2,hadj,(p.setup.label_of_mem hQ (mem_inter.mp hy).1).symm⟩
  let ports := makePorts G p.setup.label p.S (p.R false) a.used r p.hr p.hmax (p.cert.sel_high false) hown hU
  have booked : RouterState r 1 ports.reserved :=
    RouterState.of_ports_of_load p.hr p.hmax ports.card_reserved_le_ambient (fun v ↦ by
      rw [usedNeighbors_eq_filter]
      exact (ports.card_reserved_neighbors_le_pow p.hr univ v).trans
        (Nat.pow_le_pow_right (p.hr.trans_lt' (by decide : 0 < 64)) (by decide : 100 ≤ 110)))
  have spend : EarlySpend G p.setup.label p.S (p.R false) (p.R true) r (RouterState r) lo a.P := {
    used := a.used
    ports := ports
    booked := a.state.union booked
    low_avoid := havoid
    star_owner := by
      intro e he; rcases a.locates e he with ⟨q,hq,he⟩ | ⟨h1,h2⟩
      · obtain ⟨z,hz,hze⟩ := (mem_incEdges.mp (edge.mp he).2.1).2
        exact .inl ⟨⟨z,hze,hz⟩,hcross q hq e he⟩
      · exact .inr ⟨(mem_sdiff.mp h1).1,h2.1⟩ }
  refine ⟨lo, a.P, ⟨spend⟩, hlo, a.packing, hcount, a.count, hlow, ?_⟩
  exact fun q hq e hinc hstar huniq ↦ a.covers q hq e (edge.mpr ⟨hstar,hinc,huniq⟩)

/-- The same sampled reservoirs and pretrimmed pools satisfy both main-phase contracts. -/
theorem latePalette (p : Prepared G F r) : LatePalette G p.setup.label p.setup.parts r p.d
    p.S (p.S ∪ p.Z ∪ p.R false) (p.R false) (p.R true) (RouterState r) := by
  refine ⟨p.hr,p.hmax,p.setup.parts_card,p.cert.sel_high false,p.cert.sel_high true,
    p.cert.high_disjoint,?_,p.primary_mass,?_,p.setup.batchOracle (p.cert.high false) p.hr p.hmax,
    p.setup.batchOracle (p.cert.high true) p.hr p.hmax⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨p.cert.sel_high true,p.cert.star_high true⟩,p.cert.high_disjoint⟩
  · intro R hR t ht
    rcases mem_insert.mp hR with rfl | h
    · exact p.reserve_mass t ht false
    · rw [mem_singleton] at h; subst R; exact p.reserve_mass t ht true

end EG.Prepared
