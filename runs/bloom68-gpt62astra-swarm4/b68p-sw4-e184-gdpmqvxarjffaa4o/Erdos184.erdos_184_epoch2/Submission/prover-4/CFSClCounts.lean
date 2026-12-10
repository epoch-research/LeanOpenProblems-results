import Submission.CFSTypes

/-! # Incidence counting for the robust path closure -/

namespace EG.CFS.ClosureProof

variable {V : Type*} [DecidableEq V]

/-- Saturation is measured in the graph of connector edges already used. -/
def heavy (S : Finset V) (F : Finset (Sym2 V)) (d : ℕ) := S.filter (d ≤ deg F ·)

theorem heavy_mono (S : Finset V) {F F' : Finset (Sym2 V)} (h : F ⊆ F') (d : ℕ) :
    heavy S F d ⊆ heavy S F' d := by
  intro z hz
  obtain ⟨hzS, hd⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hzS, hd.trans (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩

/-- Heavy vertices in any specified set are paid for by its total degree. -/
theorem heavy_le_sum (S : Finset V) (F : Finset (Sym2 V)) (d : ℕ) :
    (heavy S F d).card * d ≤ ∑ z ∈ S, deg F z := by
  have h := (heavy S F d).card_nsmul_le_sum (deg F) d (fun z hz ↦ (Finset.mem_filter.mp hz).2)
  exact h.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- Each used edge can pay at most two incidences. -/
theorem heavy_le_twice (S : Finset V) (F : Finset (Sym2 V)) (d : ℕ) :
    (heavy S F d).card * d ≤ F.card * 2 := by
  classical
  apply Finset.card_mul_le_card_mul (fun (z : V) (e : Sym2 V) ↦ z ∈ e)
  · exact fun z hz ↦ (Finset.mem_filter.mp hz).2
  · intro e _
    calc
      _ ≤ e.toFinset.card := Finset.card_le_card (fun _ hz ↦
        Sym2.mem_toFinset.mpr ((Finset.mem_bipartiteBelow _).mp hz).2)
      _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide

theorem ind_subset (E : Finset (Sym2 V)) (S : Finset V) : ind E S ⊆ E :=
  Finset.filter_subset _ _

theorem verts_ind_subset (E : Finset (Sym2 V)) (S : Finset V) : verts (ind E S) ⊆ S := by
  intro z hz
  obtain ⟨e, he, hz⟩ := Finset.mem_biUnion.mp hz
  exact (Finset.mem_filter.mp he).2 hz

theorem disjoint_ind_cover {A D E : Finset (Sym2 V)} {X B : Finset V}
    (ha : A ⊆ ind E (X \ B)) (hc : cover D B) : Disjoint A D := by
  apply Finset.disjoint_left.mpr
  intro e he hd
  obtain ⟨z, hz, hze⟩ := hc e hd
  exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (ha he)).2 (Sym2.mem_toFinset.mpr hze))).2 hz

/-- Bound a covered edge set by taking all pairs with first endpoint in its cover. -/
theorem card_le_cover_mul {A E : Finset (Sym2 V)} {S X : Finset V} (hA : A ⊆ E)
    (hX : verts E ⊆ X) (hc : cover A S) : A.card ≤ S.card * X.card := by
  classical
  let atVertex := fun z : V ↦ X.image (fun y ↦ s(z,y))
  have hs : A ⊆ S.biUnion atVertex := by
    intro e he
    obtain ⟨z,hz,hze⟩ := hc e he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hze
    have hy : y ∈ X := hX (Finset.mem_biUnion.mpr ⟨s(z,y), hA he,
      Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩)
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ ↦ Finset.card_image_le))

/-- The induced guest excludes exactly the edges incident with the reservoir. -/
theorem cover_outside_ind {E : Finset (Sym2 V)} {X : Finset V} (hX : verts E ⊆ X) (B : Finset V) :
    cover (E \ ind E (X \ B)) B := by
  classical
  intro e he
  obtain ⟨heE,he'⟩ := Finset.mem_sdiff.mp he
  by_contra! hm
  apply he' (Finset.mem_filter.mpr ⟨heE, ?_⟩)
  intro z hz
  exact Finset.mem_sdiff.mpr ⟨hX (Finset.mem_biUnion.mpr ⟨e, heE, hz⟩),
    fun h ↦ hm z h (Sym2.mem_toFinset.mp hz)⟩

end EG.CFS.ClosureProof
