import Submission.NearFarPartition

/-! # Transfer from ordinary summand positions to ordered medium counts -/

namespace Erdos66.World

open Finset Finset.HasAntidiagonal

open scoped Classical in
/-- Orienting the small side by the first summand gives exactly one ordered
pair for each retained integer position. `x ≤ n` is essential with truncated
natural subtraction unless zero is already excluded from `A`. -/
theorem leftMedium_card_eq_positions (A : Set ℕ) (n X Y : ℕ) :
    (leftMedium A n X Y).card =
      (((Ico X Y).filter (fun x ↦ x ≤ n)).filter (fun x ↦ x ∈ A ∧ n-x ∈ A)).card := by
  classical
  apply card_nbij' Prod.fst (fun x ↦ (x,n-x))
  · rintro ⟨x,y⟩ hz
    obtain ⟨hxy,hx,hy,hX,hY⟩ := mem_filter.mp hz
    have h : x+y=n := mem_antidiagonal.mp hxy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hX,hY⟩,by dsimp; omega⟩,hx,
      (show n-x = y by omega) ▸ hy⟩
  · intro x hx
    obtain ⟨hr,ha,hb⟩ := mem_filter.mp hx
    obtain ⟨h₁,hn⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by dsimp; omega),ha,hb,mem_Ico.mp h₁⟩
  · rintro ⟨x,y⟩ h
    have he : x+y=n := mem_antidiagonal.mp (mem_filter.mp h).1
    change (x, n-x) = (x, y)
    congr 1; omega
  · exact fun _ _ ↦ rfl

open scoped Classical in
/-- To bound the medium count, one may sum over any superset of the untrimmed,
positional candidate support; no membership-activation hypothesis remains in
the cover. This is the form for an edge graph built ignoring colors. -/
theorem leftMedium_card_le_candidate (G : World) (ω : G.Ω) {P : Finset ℕ} {n X Y : ℕ}
    (hP : ∀ x, X ≤ x → x < Y → 0 < x → x < n → G.passes (G.ctx x) x →
      G.passes (G.ctx (n-x)) (n-x) → x ∈ P) :
    (leftMedium (G.A ω) n X Y).card ≤
      (P.filter (fun x ↦ x ∈ G.A ω ∧ n-x ∈ G.A ω)).card := by
  rw [leftMedium_card_eq_positions]
  apply card_le_card
  intro x hx
  obtain ⟨hI,ha,hb⟩ := mem_filter.mp hx
  obtain ⟨hXY,-⟩ := mem_filter.mp hI
  obtain ⟨hX,hY⟩ := mem_Ico.mp hXY
  obtain ⟨hxpos,hpass,_⟩ := (G.mem_A ω x).mp ha
  obtain ⟨hypos,hpass',_⟩ := (G.mem_A ω (n-x)).mp hb
  exact mem_filter.mpr ⟨hP x hX hY hxpos (by omega) hpass hpass',ha,hb⟩

end Erdos66.World
