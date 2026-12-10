import Submission.Construction.Definitions

/-!
# Subdivision–rooted-power compatibility

The maps here are injective ordinary subgraph copies. Root independence is used exactly
where different copies of an old edge must remain distinct; no tree or acyclicity
assumption is made.
-/

open SimpleGraph

namespace Erdos571Proof

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 2)}
    {R : Finset V} {m p : ℕ}

/-- Send one copy of `Am` into `Bm` of the old rooted power: old vertices and old edges
remember the copy index, while each retained anchor goes to its old-colour anchor. -/
noncomputable def AmCopyToBmPower (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m : ℕ) (i : Fin p) :
    AmVertex G c R m → BmVertex (rootedPower G R p) (rootedPowerColoring c R p) m
  | Sum.inl v => oldVertex (powerCopy R i v)
  | Sum.inr (Sum.inl (e, j)) => innerVertex (powerOrientedEdge G c R i e) j
  | Sum.inr (Sum.inr a) => anchorVertex a.val

/-- Lifting old-edge labels commutes with every vertex along a replacement path. -/
@[simp] theorem AmCopyToBmPower_path (i : Fin p) (e : OrientedEdge G c)
    (j : Fin ((m - 1) + 2)) :
    AmCopyToBmPower G c R m i (pathVertex e j) =
      pathVertex (powerOrientedEdge G c R i e) j := by
  unfold pathVertex
  split_ifs <;> rfl

/-- The lifted copy maps agree on all old and new roots. -/
theorem AmCopyToBmPower_roots (i j : Fin p) (v : AmVertex G c R m)
    (hv : v ∈ AmRoots G c R m) :
    AmCopyToBmPower G c R m i v = AmCopyToBmPower G c R m j v := by
  rcases v with v | (⟨e, s⟩ | a)
  · exact congrArg oldVertex (powerCopy_root_eq i j ((oldVertex_mem_AmRoots v).mp hv))
  · exact False.elim (innerVertex_not_mem_AmRoots e s hv)
  · rfl

/-- Distinct copy images meet only in common roots. -/
theorem AmCopyToBmPower_separate (hR : G.IsIndepSet (R : Set V))
    (i j : Fin p) (v w : AmVertex G c R m)
    (h : AmCopyToBmPower G c R m i v = AmCopyToBmPower G c R m j w) :
    v = w ∧ (i = j ∨ v ∈ AmRoots G c R m) := by
  rcases v with v | (⟨e, s⟩ | a)
  <;> rcases w with w | (⟨f, t⟩ | b)
  <;> simp only [AmCopyToBmPower, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq] at h
  · obtain ⟨rfl, hij | hv⟩ := (powerCopy_eq_iff i j v w).mp h
    · exact ⟨rfl, Or.inl hij⟩
    · exact ⟨rfl, Or.inr ((oldVertex_mem_AmRoots v).mpr hv)⟩
  · have hh : (i, e) = (j, f) := powerOrientedEdge_injective (c := c) hR p h.1
    have hij := congrArg Prod.fst hh
    have hef := congrArg Prod.snd hh
    obtain rfl : i = j := hij
    obtain rfl : e = f := hef
    obtain rfl : s = t := h.2
    exact ⟨rfl, Or.inl rfl⟩
  · obtain rfl : a = b := Subtype.ext h
    exact ⟨rfl, Or.inr (anchorVertex_mem_AmRoots a)⟩

/-- Each lifted `Am` copy preserves adjacency. -/
noncomputable def AmCopyToBmPowerHom (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m : ℕ) (i : Fin p) :
    Am G c R m →g Bm (rootedPower G R p) (rootedPowerColoring c R p) m where
  toFun := AmCopyToBmPower G c R m i
  map_rel' := by
    intro v w h
    obtain ⟨e, he⟩ := (presentedGraph_adj_iff _ _
      (anchored_endpoints_ne (oldNonroots R) (nonrootAnchor c R)) v w).mp h
    have hedges : ∀ e : AnchoredEdge G c (m - 1) (oldNonroots R),
        (Bm (rootedPower G R p) (rootedPowerColoring c R p) m).Adj
          (AmCopyToBmPower G c R m i (anchoredLeft (oldNonroots R) e))
          (AmCopyToBmPower G c R m i (anchoredRight (oldNonroots R) (nonrootAnchor c R) e)) := by
      rintro (⟨e, j⟩ | v)
      · simp only [anchoredLeft, anchoredRight, AmCopyToBmPower_path]
        exact anchoredGraph_path_adj _ _ (powerOrientedEdge G c R i e) j
      · have hsp := anchoredGraph_spoke_adj (G := rootedPower G R p)
          (c := rootedPowerColoring c R p) (k := m - 1)
          Finset.univ (fun v => rootedPowerColoring c R p v)
          ⟨powerCopy R i v, Finset.mem_univ _⟩
        simpa [Bm, anchoredLeft, anchoredRight, AmCopyToBmPower, nonrootAnchor,
          rootedPowerColoring, powerProjectionHom] using hsp
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hedges e
    · exact (hedges e).symm

/-- The explicit injective copy `Am(F,R)^p → Bm(F^p)` for positive powers. -/
noncomputable def Am_power_copy (hR : G.IsIndepSet (R : Set V)) (hp : 0 < p) (m : ℕ) :
    SimpleGraph.Copy (rootedPower (Am G c R m) (AmRoots G c R m) p)
      (Bm (rootedPower G R p) (rootedPowerColoring c R p) m) :=
  rootedPowerCopyOfFamily ⟨0, hp⟩ (AmCopyToBmPowerHom G c R m)
    (AmCopyToBmPower_roots) (AmCopyToBmPower_separate hR)

/-- Ordinary, not induced, rooted-power containment. The extra anchor-to-old-root edges
in `Bm` are harmless. The statement applies to arbitrary bipartite graphs with independent roots. -/
theorem Am_power_isContained (hR : G.IsIndepSet (R : Set V)) (hp : 0 < p) (m : ℕ) :
    rootedPower (Am G c R m) (AmRoots G c R m) p ⊑
      Bm (rootedPower G R p) (rootedPowerColoring c R p) m :=
  ⟨Am_power_copy hR hp m⟩

/-- Powers of the rooted construction are bipartite. -/
theorem Am_power_isBipartite (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m p : ℕ) :
    (rootedPower (Am G c R m) (AmRoots G c R m) p).IsBipartite :=
  rootedPower_isBipartite (Am_isBipartite G c R m) _ _

/-- Positive powers of a connected rooted construction remain connected. -/
theorem Am_power_connected (hG : G.Connected) (hR : R.Nonempty) (hp : 0 < p) (m : ℕ) :
    (rootedPower (Am G c R m) (AmRoots G c R m) p).Connected :=
  rootedPower_connected (Am_connected hG R m) (Am_roots_nonempty hR m) hp

/-- Every oriented edge of a rooted power comes from one of the original copies. -/
theorem powerOrientedEdge_surjective (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (p : ℕ) :
    Function.Surjective (fun ie : Fin p × OrientedEdge G c =>
      powerOrientedEdge G c R ie.1 ie.2) := by
  intro e
  obtain ⟨i, x, y, hx, hy, h⟩ := e.2.1
  have hx' : c x = 0 := by
    have hh := e.2.2.1
    rw [← hx] at hh
    simpa [rootedPowerColoring, powerProjectionHom] using hh
  have hy' : c y = 1 := by
    have hh := e.2.2.2
    rw [← hy] at hh
    simpa [rootedPowerColoring, powerProjectionHom] using hh
  exact ⟨(i, ⟨(x, y), h, hx', hy'⟩), Subtype.ext (Prod.ext hx hy)⟩

/-- Independent roots ensure that ordinary rooted powers have exactly `p` times as many edges. -/
theorem rootedPower_edgeCount (c : G.Coloring (Fin 2))
    (hR : G.IsIndepSet (R : Set V)) (p : ℕ) :
    (rootedPower G R p).edgeSet.ncard = p * G.edgeSet.ncard := by
  rw [← card_orientedEdge _ (rootedPowerColoring c R p)]
  have h := Fintype.card_congr (Equiv.ofBijective
    (fun ie : Fin p × OrientedEdge G c => powerOrientedEdge G c R ie.1 ie.2)
    ⟨powerOrientedEdge_injective hR p, powerOrientedEdge_surjective G c R p⟩)
  simpa [card_orientedEdge] using h.symm

end Erdos571Proof
