import Submission.Frame
import Submission.PowerLower

/-! # Relabeling finite frames and transporting the rooted-power lower bound -/

namespace Erdos571.Frame
open SimpleGraph Function Fintype Asymptotics Filter

variable {R U E : Type} {P : Frame R U E}

/-- A proper coloring on the frame colors every power, even the empty power. -/
theorem Good.power_isBipartite (hP : P.Good) (I : Type) : (P.power I).IsBipartite := by
  suffices h : Nonempty ((P.power I).Coloring Bool) by
    simpa only [card_bool] using h.some.colorable
  refine ⟨Coloring.mk (fun v ↦ P.side (forget v)) ?_⟩
  intro x y hxy
  obtain ⟨⟨⟨i, e⟩, he⟩, _⟩ := (fromEdgeSet_adj ..).mp hxy
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [forget_lift] using hP.proper e
  · simpa only [forget_lift] using (hP.proper e).symm

section Finite

/-- Label the roots and nonroots independently, preserving the two summands. -/
noncomputable def indexVertex (R U : Type) [Fintype R] [Fintype U] :
    R ⊕ U ≃ Fin (card R) ⊕ Fin (card U) :=
  (equivFin R).sumCongr (equivFin U)

/-- The induced labeling on a power leaves the branch index unchanged. -/
noncomputable def indexSites (R U I : Type) [Fintype R] [Fintype U] :
    Sites R U I ≃ Pattern.Site (card R) (card U) I :=
  (equivFin R).sumCongr ((Equiv.refl I).prodCongr (equivFin U))

variable [Fintype R] [Fintype U] [Fintype E]

@[simp] theorem indexSites_lift {I : Type} (i : I) (x : R ⊕ U) :
    indexSites R U I (lift i x) = Pattern.branch i (indexVertex R U x) := by
  cases x <;> rfl

/-- The indexed pattern of a good finite frame. Edge labels retain their orientations. -/
noncomputable def toPattern (P : Frame R U E) (hP : P.Good) : Pattern (card R) (card U) (card E) where
  src j := indexVertex R U (P.src ((equivFin E).symm j))
  dst j := indexVertex R U (P.dst ((equivFin E).symm j))
  loopless j := (indexVertex R U).injective.ne (hP.loopless _)
  simple := (Sym2.map.injective (indexVertex R U).injective).comp
    (hP.simple.comp (equivFin E).symm.injective)
  nonroot_edge j := by
    have hr (x : R ⊕ U) : (indexVertex R U x).isRight = x.isRight := by cases x <;> rfl
    simpa only [hr] using hP.nonroot_edge ((equivFin E).symm j)

theorem toPattern_noiso (hP : P.Good) (v : Fin (card R) ⊕ Fin (card U)) :
    ∃ e, (P.toPattern hP).src e = v ∨ (P.toPattern hP).dst e = v := by
  obtain ⟨x, rfl⟩ := (indexVertex R U).surjective v
  obtain ⟨e, he⟩ := hP.noiso x
  refine ⟨equivFin E e, ?_⟩
  simpa only [toPattern, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] using he

/-- Power edges in the indexed pattern are precisely the relabeled frame edges. -/
theorem toPattern_edges (hP : P.Good) {I : Type} (i : I) (j : Fin (card E)) :
    (P.toPattern hP).edges (i, j) = Sym2.map (indexSites R U I)
      s(lift i (P.src ((equivFin E).symm j)), lift i (P.dst ((equivFin E).symm j))) := by
  simp only [Pattern.edges, toPattern, Sym2.map_mk, indexSites_lift]

/-- Relabeling commutes with taking a rooted power, up to graph isomorphism. -/
noncomputable def powerIsoToPattern (P : Frame R U E) (hP : P.Good) (I : Type) :
    P.power I ≃g (P.toPattern hP).power I where
  toEquiv := indexSites R U I
  map_rel_iff' {x y} := by
    constructor
    · intro h
      obtain ⟨⟨⟨i, j⟩, he⟩, hne⟩ := (fromEdgeSet_adj ..).mp h
      refine (fromEdgeSet_adj ..).mpr ⟨⟨(i, (equivFin E).symm j), ?_⟩,
        fun hxy ↦ hne (congrArg _ hxy)⟩
      exact Sym2.map.injective (indexSites R U I).injective ((toPattern_edges hP i j).symm.trans he)
    · intro h
      obtain ⟨⟨⟨i, e⟩, he⟩, hne⟩ := (fromEdgeSet_adj ..).mp h
      refine (fromEdgeSet_adj ..).mpr ⟨⟨(i, equivFin E e), ?_⟩, (indexSites R U I).injective.ne hne⟩
      rw [toPattern_edges, Equiv.symm_apply_apply]
      exact congrArg (Sym2.map (indexSites R U I)) he

/-- Some *positive* power attains the deterministic rooted-pattern lower exponent. -/
theorem Good.exists_power_lower (hP : P.Good) (ha : 0 < card U) (hab : card U ≤ card E) :
    ∃ t > 0, (fun n : ℕ ↦ (n : ℝ) ^ (2 - (card U : ℝ) / card E)) =O[atTop]
      (fun n ↦ (extremalNumber n (P.power (Fin t)) : ℝ)) := by
  let Q := P.toPattern hP
  obtain ⟨t, ht⟩ := PolyHost.exists_power_lower Q ha hab (toPattern_noiso hP)
  have inc : Q.power (Fin t) ⊑ Q.power (Fin (t + 1)) :=
    ⟨Q.includeCopy (Fin.castLEEmb (Nat.le_succ t))⟩
  refine ⟨t + 1, Nat.succ_pos _, ht.trans_le (fun n ↦ ?_)⟩
  simp only [Real.norm_natCast, extremalNumber_congr_right (P.powerIsoToPattern hP (Fin (t + 1)))]
  exact_mod_cast inc.extremalNumber_le (n := n)

end Finite
end Erdos571.Frame
