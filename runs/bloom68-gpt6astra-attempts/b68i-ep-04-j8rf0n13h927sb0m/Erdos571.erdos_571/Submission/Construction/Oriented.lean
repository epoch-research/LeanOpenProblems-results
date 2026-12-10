import Submission.Construction.EdgePresentation
import Submission.Construction.Power

/-! # Oriented edges of properly two-coloured ordinary graphs -/

open SimpleGraph

namespace Erdos571Proof

open Classical

/-- Each old edge is oriented from colour `0` to colour `1`. -/
abbrev OrientedEdge {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) :=
  {e : V × V // G.Adj e.1 e.2 ∧ c e.1 = 0 ∧ c e.2 = 1}

noncomputable instance {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.Coloring (Fin 2)) : Fintype (OrientedEdge G c) := by
  infer_instance

variable {V : Type*} {G : SimpleGraph V} {c : G.Coloring (Fin 2)} {R : Finset V}

/-- The two possible orientations of an edge in a proper two-colouring. -/
theorem edge_color_orientation {v w : V} (h : G.Adj v w) :
    (c v = 0 ∧ c w = 1) ∨ (c v = 1 ∧ c w = 0) := by
  have hc := c.valid h
  generalize hcv : c v = cv at *
  generalize hcw : c w = cw at *
  fin_cases cv <;> fin_cases cw <;> simp_all

/-- Forgetting the orientation gives a distinct ordinary edge. -/
theorem orientedEdge_injective :
    Function.Injective (fun e : OrientedEdge G c => s(e.1.1, e.1.2)) := by
  intro e f h
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext (Prod.ext h₁ h₂)
  · have : (0 : Fin 2) = 1 := e.2.2.1.symm.trans ((congrArg c h₁).trans f.2.2.2)
    exact False.elim (Fin.zero_ne_one this)

/-- Every ordinary edge has exactly one orientation from `0` to `1`. -/
theorem orientedEdge_range (G : SimpleGraph V) (c : G.Coloring (Fin 2)) :
    Set.range (fun e : OrientedEdge G c => s(e.1.1, e.1.2)) = G.edgeSet := by
  ext z
  induction z using Sym2.ind with
  | _ v w =>
    constructor
    · rintro ⟨e, he⟩
      have hmem : s(e.1.1, e.1.2) ∈ G.edgeSet := e.2.1
      exact he ▸ hmem
    · intro h
      rcases edge_color_orientation (c := c) h with hc | hc
      · exact ⟨⟨(v, w), h, hc⟩, rfl⟩
      · exact ⟨⟨(w, v), h.symm, hc.2, hc.1⟩, Sym2.eq_swap⟩

/-- Oriented-edge cardinality equals the ordinary unoriented edge count. -/
theorem card_orientedEdge [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 2)) :
    Fintype.card (OrientedEdge G c) = G.edgeSet.ncard := by
  rw [← orientedEdge_range G c, Set.ncard_range_of_injective orientedEdge_injective,
    Nat.card_eq_fintype_card]

/-- An oriented edge in a specified copy of an ordinary rooted power. -/
noncomputable def powerOrientedEdge (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) {p : ℕ} (i : Fin p) (e : OrientedEdge G c) :
    OrientedEdge (rootedPower G R p) (rootedPowerColoring c R p) :=
  ⟨(powerCopy R i e.1.1, powerCopy R i e.1.2),
    (powerCopyHom G R i).map_rel e.2.1,
    by simpa [rootedPowerColoring, powerProjectionHom] using e.2.2.1,
    by simpa [rootedPowerColoring, powerProjectionHom] using e.2.2.2⟩

/-- With independent roots, the old-edge copies are pairwise distinct. -/
theorem powerOrientedEdge_injective (hR : G.IsIndepSet (R : Set V)) (p : ℕ) :
    Function.Injective (fun ie : Fin p × OrientedEdge G c =>
      powerOrientedEdge G c R ie.1 ie.2) := by
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  have h₁ := congrArg (fun t => t.1.1) h
  have h₂ := congrArg (fun t => t.1.2) h
  change powerCopy R i e.1.1 = powerCopy R j f.1.1 at h₁
  change powerCopy R i e.1.2 = powerCopy R j f.1.2 at h₂
  obtain ⟨he₁, hij | hr₁⟩ := (powerCopy_eq_iff i j _ _).mp h₁
  · have he₂ := (powerCopy_eq_iff i j _ _).mp h₂ |>.1
    exact Prod.ext hij (Subtype.ext (Prod.ext he₁ he₂))
  · obtain ⟨he₂, hij | hr₂⟩ := (powerCopy_eq_iff i j _ _).mp h₂
    · exact Prod.ext hij (Subtype.ext (Prod.ext he₁ he₂))
    · exact False.elim (hR hr₁ hr₂ e.2.1.ne e.2.1)

end Erdos571Proof
