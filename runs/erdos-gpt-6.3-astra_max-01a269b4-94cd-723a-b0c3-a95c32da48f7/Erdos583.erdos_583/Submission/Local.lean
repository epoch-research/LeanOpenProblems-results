import Submission.Equivalence

/-! ## Localizing the obstruction at an edge of a putative counterexample -/

namespace Erdos583
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {x y : V}
  {F : Multiset (Sym2 V)} {r : Multiset V}

/-- `W` need only contain the ends of the original gap and be closed under
steps to *unoccupied* even vertices. The two original vertices need not
belong to the core, but each has two distinct neighbors in it. -/
theorem Gap.localCore (g : Gap F r x y) (hd : Simple F)
    (fail : ∀ v, ¬Pack F (v ::ₘ v ::ₘ r)) (W : Set V) (hx : x ∈ W) (hy : y ∈ W)
    (closed : ∀ a ∈ W, ∀ b, s(a,b) ∈ F → b ∉ r → deg F b % 2 = 0 → b ∈ W) :
    ∃ U : Finset V, U.Nonempty ∧ (∀ z ∈ U, z ∈ W ∧ z ∉ r ∧ deg F z % 2 = 0) ∧
      ∀ v ∈ insert x (insert y U), ∃ a ∈ U, ∃ b ∈ U,
        a ≠ b ∧ s(v,a) ∈ F ∧ s(v,b) ∈ F ∧ Gap F r a v ∧ Gap F r b v := by
  classical
  let U := Finset.univ.filter fun z => z ∈ W ∧ z ∉ r ∧ ∃ a, Gap F r a z
  have next (u v : V) (hv : v ∈ W) (d : Gap F r u v) :
      ∃ w ∈ U, w ≠ u ∧ s(v,w) ∈ F ∧ Gap F r w v := by
    obtain ⟨w,hne,hn,gw⟩ := (d.shift hd).resolve_left (fail v)
    obtain ⟨he,hev⟩ := gw.site hd hn
    have hw := closed v hv w he hn hev
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hn,v,gw.flip⟩,hne,he,gw⟩
  obtain ⟨w,hw,_⟩ := next x y hy g
  refine ⟨U,⟨w,hw⟩,?_,?_⟩
  · intro z hz
    obtain ⟨_,hz,hn,a,ga⟩ := Finset.mem_filter.mp hz
    exact ⟨hz,hn,(ga.flip.site hd hn).2⟩
  · intro v hv
    have aux : v ∈ W ∧ ∃ a, Gap F r a v := by
      simp only [Finset.mem_insert] at hv
      rcases hv with h|h|h
      · subst v; exact ⟨hx,y,g.flip⟩
      · subst v; exact ⟨hy,x,g⟩
      · obtain ⟨_,h1,_,h2⟩ := Finset.mem_filter.mp h
        exact ⟨h1,h2⟩
    obtain ⟨hv',u,gu⟩ := aux
    obtain ⟨a,ha,_,ea,ga⟩ := next u v hv' gu
    obtain ⟨b,hb,hn,eb,gb⟩ := next a v hv' ga
    exact ⟨a,ha,b,hb,hn.symm,ea,eb,ga,gb⟩

/-- The target conclusion, with its path predicate unfolded. -/
def HasBound (G : SimpleGraph V) : Prop :=
  ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph) ∧
      IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊

/-- If adding an edge between vertices that become even destroys the bound,
there must be a core in every closed region of even vertices containing the
edge. The core is disjoint from all the remaining endpoints in the packing. -/
theorem obstruction_of_edge (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (he : G.edgeFinset.val = s(y,x) ::ₘ H.edgeFinset.val)
    (hx : G.degree x % 2 = 0) (hy : G.degree y % 2 = 0)
    (hh : HasBound H) (hg : ¬HasBound G)
    (W : Set V) (wx : x ∈ W) (wy : y ∈ W)
    (hc : ∀ a ∈ W, ∀ b, G.Adj a b → G.degree b % 2 = 0 → b ∈ W) :
    ∃ (r : Multiset V) (U : Finset V),
      Pack H.edgeFinset.val (x ::ₘ y ::ₘ r) ∧ r.card + 2 ≤ Fintype.card V + 1 ∧
      U.Nonempty ∧ (∀ z ∈ U, z ∈ W ∧ z ∉ r ∧ G.degree z % 2 = 0) ∧
      ∀ v ∈ insert x (insert y U), ∃ a ∈ U, ∃ b ∈ U,
        a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ Gap G.edgeFinset.val r a v ∧ Gap G.edgeFinset.val r b v := by
  obtain ⟨t,d,h⟩ := (pack_iff H).mp hh
  have pos (v : V) (hv : v ∈ s(y,x)) (hev : G.degree v % 2 = 0) : v ∈ t := by
    by_contra hn
    have hp := d.even hn
    rw [← countP_edges G,he,Multiset.countP_cons,if_pos hv] at hev
    unfold deg at hp
    omega
  have hne : y ≠ x := by
    intro hxy
    subst x
    exact (simple_edges G).2 y (by rw [he]; simp)
  have my := pos y (by simp) hy
  obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem (pos x (by simp) hx)
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp my).resolve_left hne)
  simp only [Multiset.card_cons] at h
  have g : Gap G.edgeFinset.val r x y := ⟨_,he,d⟩
  have fail (v : V) (d' : Pack G.edgeFinset.val (v ::ₘ v ::ₘ r)) : False :=
    hg (d'.solution G (by simp only [Multiset.card_cons]; omega))
  obtain ⟨U,hu,hz,hn⟩ := g.localCore (simple_edges G) fail W wx wy
    (fun a ha b hab _ hb => hc a ha b (by simpa using hab) (by simpa [deg,countP_edges] using hb))
  refine ⟨r,U,d,by omega,hu,?_,?_⟩
  · simpa only [deg,countP_edges] using hz
  · simpa only [Finset.mem_val,mem_edgeFinset,mem_edgeSet] using hn

end Erdos583

namespace Erdos583
open SimpleGraph

/-- One endpoint with at most one even neighbor suffices. No assumptions
are made about the even-degree subgraph away from this endpoint. -/
theorem extend_at_leaf {V : Type*} [Fintype V] [DecidableEq V] {x y : V}
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (he : G.edgeFinset.val = s(y,x) ::ₘ H.edgeFinset.val)
    (hx : G.degree x % 2 = 0) (hy : G.degree y % 2 = 0)
    (hl : ∀ z, G.Adj x z → G.degree z % 2 = 0 → z = y)
    (hh : HasBound H) : HasBound G := by
  by_contra hg
  obtain ⟨_,U,_,_,_,hu,hn⟩ := obstruction_of_edge G H he hx hy hh hg Set.univ
    (Set.mem_univ _) (Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _)
  obtain ⟨a,ha,b,hb,hab,hxa,hxb,_⟩ := hn x (Finset.mem_insert_self _ _)
  exact hab ((hl a hxa (hu a ha).2.2).trans (hl b hxb (hu b hb).2.2).symm)

end Erdos583

namespace Erdos583
open SimpleGraph

/-- An entire tree component of the even-degree subgraph can be handled
locally, independently of what happens in other components. The set `W`
can, for example, consist of the even vertices reachable from `x` through
even vertices. The leaf condition is required only inside `W`. -/
theorem extend_in_forest_region {V : Type*} [Fintype V] [DecidableEq V] {x y : V}
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (he : G.edgeFinset.val = s(y,x) ::ₘ H.edgeFinset.val)
    (hx : G.degree x % 2 = 0) (hy : G.degree y % 2 = 0)
    (W : Set V) (wx : x ∈ W) (wy : y ∈ W)
    (hc : ∀ a ∈ W, ∀ b, G.Adj a b → G.degree b % 2 = 0 → b ∈ W)
    (hf : ∀ T : Finset V, T.Nonempty → (∀ v ∈ T, v ∈ W ∧ G.degree v % 2 = 0) →
      ∃ v ∈ T, ∀ a ∈ T, ∀ b ∈ T, G.Adj v a → G.Adj v b → a = b)
    (hh : HasBound H) : HasBound G := by
  by_contra hg
  obtain ⟨_,U,_,_,hne,hu,hn⟩ := obstruction_of_edge G H he hx hy hh hg W wx wy hc
  obtain ⟨v,hv,hl⟩ := hf U hne (fun u h => ⟨(hu u h).1,(hu u h).2.2⟩)
  obtain ⟨a,ha,b,hb,hab,hva,hvb,_⟩ := hn v (by simp [hv])
  exact hab (hl a ha b hb hva hvb)

end Erdos583

namespace Erdos583
open SimpleGraph

/-- Two unoccupied even vertices cannot obstruct restoration. -/
theorem Gap.fill_small {V : Type*} [Fintype V] [DecidableEq V]
    {F : Multiset (Sym2 V)} {r : Multiset V} {x y : V}
    (g : Gap F r x y) (hd : Simple F) (B : Finset V)
    (hb : ∀ z, z ∉ r → deg F z % 2 = 0 → z ∈ B)
    (hs : B.card ≤ 2) : ∃ v, Pack F (v ::ₘ v ::ₘ r) := by
  apply g.fill hd
  intro U hu hz
  have hsub : U ⊆ B := fun z h => hb z (hz z h).1 (hz z h).2
  obtain ⟨v,hv⟩ := hu
  have hle : (U.erase v).card ≤ 1 := by
    have := Finset.card_le_card hsub
    have := Finset.card_erase_add_one hv
    omega
  refine ⟨v,hv,?_⟩
  intro a ha b hb' h1 h2
  exact Finset.card_le_one.mp hle a (Finset.mem_erase.mpr ⟨fun he => hd.2 v (he ▸ h1),ha⟩)
    b (Finset.mem_erase.mpr ⟨fun he => hd.2 v (he ▸ h2),hb'⟩)

end Erdos583
