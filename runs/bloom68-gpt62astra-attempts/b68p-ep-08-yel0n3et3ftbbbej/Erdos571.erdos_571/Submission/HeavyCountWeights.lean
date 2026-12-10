import Submission.HeavyCountPieces

/-! Multiplicities and deletion budgets for the last edges of admissible paths. -/

noncomputable section
open scoped Classical
open Finset
namespace Erdos571.HeavyCount
open Paths
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : ℕ → Finset (List V)}

/-- Count **all** admissible paths between the retained rich pairs, not just paths
with the previously fixed second vertex. At each last edge `z,y`, deleting the
last vertex injects this fiber into the selected prefixes ending at `z`. -/
theorem last_edge_matrix {i L T d D : ℕ} (hi : 0 < i) (hb : bounded S L (i+1))
    (hG : BetweenDegrees G d D) (a : V) (X Y : Finset V) :
    ∃ (m : V → V → ℕ) (row : V → ℕ),
      (∀ z y, m z y ≤ row z) ∧ (∀ z y, m z y ≤ L * X.card) ∧
      (∀ z y, 0 < m z y → G.Adj z y) ∧ (∑ z, row z) ≤ X.card * D^i ∧
      T * (∑ y ∈ Y, (partners (rich (adm G S (i+1)) T) X y).card) ≤ ∑ z, ∑ y ∈ Y, m z y := by
  let R := rich (adm G S (i+1)) T
  let F (y : V) := (adm G S (i+1)).filter (fun p => p.headD a ∈ partners R X y ∧ p.getLastD a = y)
  let m (z y : V) := ((F y).filter (fun p => p.dropLast.getLastD a = z)).card
  have hF (y : V) : T * (partners R X y).card ≤ (F y).card := by
    refine mul_card_image_le_card_of_maps_to (f := fun p : List V => p.headD a)
      (fun _ hp => (mem_filter.mp hp).2.1) T ?_
    intro x hx
    apply (mem_partners.mp hx).2.trans (card_le_card ?_)
    intro p hp
    obtain ⟨ha, hfirst, hlast⟩ := mem_filter.mp hp
    have hfirst' : p.headD a = x := by simp [hfirst]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, hfirst' ▸ hx, by simp [hlast]⟩, hfirst'⟩
  have hpartition (y : V) : (F y).card = ∑ z, m z y := card_eq_sum_card_fiberwise
    (f := fun p : List V => p.dropLast.getLastD a) (fun _ _ => mem_univ _)
  -- Every prefix counted by `row` starts in X. It is charged only at its unique last vertex.
  let starts := (paths G i).filter (fun p => ∃ x ∈ X, p.head? = some x)
  let P := starts.filter (fun p => p ∈ S i)
  let row (z : V) := (P.filter (fun p => p.getLastD a = z)).card
  have props {p} (hp : p ∈ P) : p ∈ paths G i ∧ p ∈ S i ∧ p.headD a ∈ X := by
    obtain ⟨hst, hs⟩ := mem_filter.mp hp
    obtain ⟨hpath, x, hx, he⟩ := mem_filter.mp hst
    exact ⟨hpath, hs, by simpa [he] using hx⟩
  have hrow (z : V) : row z ≤ L * X.card := by
    refine card_le_mul_card_image_of_maps_to (f := fun p : List V => p.headD a) ?_ L ?_
    · intro p hp
      exact (props (mem_filter.mp hp).1).2.2
    · intro x _
      apply (card_le_card (t := between (S i) x z) ?_).trans (hb i hi (by omega) x z)
      intro p hp
      obtain ⟨hz, hx⟩ := mem_filter.mp hp
      obtain ⟨hq, hz⟩ := mem_filter.mp hz
      obtain ⟨hpath, hs, _⟩ := props hq
      exact mem_filter.mpr ⟨hs, (head_spec a hpath).trans (congrArg some hx),
        (last_spec a hpath).trans (congrArg some hz)⟩
  have hcap (z y : V) : m z y ≤ row z := by
    apply card_le_card_of_injOn List.dropLast
    · intro p hp
      obtain ⟨hf, hz⟩ := mem_filter.mp hp
      obtain ⟨ha, hx, _⟩ := mem_filter.mp hf
      have h := (mem_filter.mp ha).1
      have hq := dropLast_mem_paths h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hq, p.headD a, (mem_partners.mp hx).1,
        (head_spec a hq).trans (congrArg some (prefix_head a h))⟩, prefix_piece hi ha⟩, hz⟩
    · intro p hp q hq he
      have last_eq {r} (hr : r ∈ F y) : r.getLast? = some y := by
        obtain ⟨ha, _, hy⟩ := mem_filter.mp hr
        exact (last_spec a (mem_filter.mp ha).1).trans (congrArg some hy)
      exact prefix_inj_at (last_eq (mem_filter.mp hp).1) (last_eq (mem_filter.mp hq).1) he
  refine ⟨m, row, hcap, fun z y => (hcap z y).trans (hrow z), ?_, ?_, ?_⟩
  · intro z y hpos
    obtain ⟨p, hp⟩ := card_pos.mp hpos
    obtain ⟨hf, hz⟩ := mem_filter.mp hp
    obtain ⟨ha, _, hy⟩ := mem_filter.mp hf
    simpa only [hz, hy] using back_adj a (mem_filter.mp ha).1
  · have he : P.card = ∑ z, row z := card_eq_sum_card_fiberwise
      (f := fun p : List V => p.getLastD a) (fun _ _ => mem_univ _)
    rw [← he]
    exact (card_le_card (filter_subset _ starts)).trans (card_paths_start hG X)
  · rw [sum_comm, mul_sum]
    exact sum_le_sum fun y _ => (hF y).trans_eq (hpartition y)

end Erdos571.HeavyCount
