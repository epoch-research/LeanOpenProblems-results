import Submission.Chain.TreeCountExplore

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A finite peeling estimate that keeps track of the surviving edge mass and
of the number of available starting vertices on either specified side. -/
namespace SC.TreeCount
open Finset
open scoped Classical
noncomputable section

/-- Edges with both ends in `T`, with the original host orientation. -/
def edgesIn (H : Host) (T : Finset ℕ) := H.edges.filter fun e ↦ e.1 ∈ T ∧ e.2 ∈ T

private def endAt : Bool → ℕ × ℕ → ℕ
  | false, e => e.1
  | true, e => e.2

private lemma ends {H : Host} {T : Finset ℕ} {e : ℕ × ℕ} (he : e ∈ edgesIn H T) (b : Bool) :
    endAt b e ∈ T ∧ H.side (endAt b e) = b ∧ endAt (!b) e ∈ H.nb (endAt b e) ∩ T := by
  obtain ⟨he, ha, hb⟩ := mem_filter.mp he
  obtain ⟨hv, hw, hs, hs'⟩ := H.valid _ he
  cases b
  · exact ⟨ha, hs, mem_inter.mpr ⟨mem_filter.mpr ⟨hw, Or.inl he⟩, hb⟩⟩
  · exact ⟨hb, hs', mem_inter.mpr ⟨mem_filter.mpr ⟨hv, Or.inr he⟩, ha⟩⟩

/-- With one endpoint fixed, the other endpoint identifies the stored edge. -/
private lemma end_fiber_le (H : Host) (T : Finset ℕ) (b : Bool) (x : ℕ) :
    ((edgesIn H T).filter fun e ↦ endAt b e = x).card ≤ (H.nb x ∩ T).card := by
  apply card_le_card_of_injOn (endAt (!b))
  · intro e he
    obtain ⟨he, hx⟩ := mem_filter.mp he
    exact hx ▸ (ends he b).2.2
  · intro e he a ha h
    have eq := (mem_filter.mp he).2.trans (mem_filter.mp ha).2.symm
    cases b
    · exact Prod.ext eq h
    · exact Prod.ext h eq

/-- Each retained edge has exactly one endpoint of the prescribed color. -/
lemma edges_le_side_mul (H : Host) (T : Finset ℕ) (b : Bool) {D : ℕ}
    (hD : ∀ x, (H.nb x).card ≤ D) :
    (edgesIn H T).card ≤ (T.filter fun x ↦ H.side x = b).card * D := by
  refine fiber_upper _ (endAt b) _ ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨(ends he b).1, (ends he b).2.1⟩
  · intro x _
    exact (end_fiber_le ..).trans ((card_le_card inter_subset_left).trans (hD x))

private lemma erase_loss (H : Host) (T : Finset ℕ) (x : ℕ) :
    (edgesIn H T).card ≤ (edgesIn H (T.erase x)).card + (H.nb x ∩ T).card := by
  have cover : edgesIn H T ⊆ edgesIn H (T.erase x) ∪
      (edgesIn H T).filter (fun e ↦ endAt (H.side x) e = x) := by
    intro e he
    obtain ⟨he', ha, hb⟩ := mem_filter.mp he
    obtain ⟨_, _, hsa, hsb⟩ := H.valid _ he'
    by_cases ea : e.1 = x
    · have hs : H.side x = false := ea ▸ hsa
      exact mem_union_right _ (mem_filter.mpr ⟨he, by simp [hs, endAt, ea]⟩)
    by_cases eb : e.2 = x
    · have hs : H.side x = true := eb ▸ hsb
      exact mem_union_right _ (mem_filter.mpr ⟨he, by simp [hs, endAt, eb]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨he', mem_erase.mpr ⟨ea, ha⟩, mem_erase.mpr ⟨eb, hb⟩⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (end_fiber_le ..) _))

/-- Maximize surviving edges plus `t` units of credit per removed vertex. Removing a
vertex of induced degree less than `t` would strictly improve the score. Comparing
with the full set bounds the total edge loss. -/
lemma exists_core (H : Host) (t : ℕ) : ∃ T ⊆ H.verts,
    (∀ x ∈ T, t ≤ (H.nb x ∩ T).card) ∧
    H.edges.card ≤ (edgesIn H T).card + t * (H.verts.card - T.card) := by
  let score (T : Finset ℕ) := (edgesIn H T).card + t * (H.verts.card - T.card)
  obtain ⟨T, hT, hmax⟩ := exists_max_image H.verts.powerset score
    ⟨H.verts, mem_powerset_self _⟩
  have hsub := mem_powerset.mp hT
  refine ⟨T, hsub, ?_, ?_⟩
  · intro x hx
    have he := hmax (T.erase x) (mem_powerset.mpr ((erase_subset x T).trans hsub))
    have hd : H.verts.card - (T.erase x).card = (H.verts.card - T.card) + 1 := by
      rw [card_erase_of_mem hx]
      have := card_le_card hsub
      have := card_pos.mpr (show T.Nonempty from ⟨x, hx⟩)
      omega
    dsimp only [score] at he
    rw [hd, Nat.mul_succ] at he
    have hl := erase_loss H T x
    omega
  · have he : edgesIn H H.verts = H.edges := filter_eq_self.mpr fun e h ↦
      ⟨(H.valid e h).1, (H.valid e h).2.1⟩
    simpa only [score, he, Nat.sub_self, Nat.mul_zero, Nat.add_zero] using
      hmax H.verts (mem_powerset_self _)

end
end SC.TreeCount
