import Submission.HeavyCount
import Submission.HeavyRoute

/-! Choose the thresholds in increasing order of length, keeping the target
router length `k+1` fixed throughout the induction. -/

noncomputable section
open scoped Classical
open Finset
namespace Erdos571.Routing
open Paths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S S' : ℕ → Finset (List V)}

private theorem edge_bound (x y : V) : (between (paths G 1) x y).card ≤ 1 := by
  calc
    _ ≤ ({[x, y]} : Finset (List V)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hp, hx, hy⟩ := mem_filter.mp hp
      obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp (mem_paths.mp hp).1
      have hu : u = x := Option.some.inj hx
      have hv : v = y := Option.some.inj hy
      simp [hu, hv]
    _ = 1 := card_singleton _

/-- At rich ends the light fiber is empty; at all other ends even the
admissible fiber is small. -/
private theorem light_bound (j T : ℕ) (x y : V) :
    (between (adm G S j \ heavy G S j T) x y).card ≤ T := by
  by_cases h : T ≤ (between (adm G S j) x y).card
  · have hempty : between (adm G S j \ heavy G S j T) x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hx, hy⟩ := mem_filter.mp hp
      obtain ⟨ha, hn⟩ := mem_sdiff.mp hp
      exact hn (mem_filter.mpr ⟨ha, x, y, hx, hy, h⟩)
    simp [hempty]
  · apply (card_le_card ?_).trans (le_of_lt (lt_of_not_ge h))
    intro p hp
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hx, hy⟩

/-- Admissibility only looks at strictly shorter lengths. -/
private theorem adm_congr {j : ℕ} (h : ∀ i, i < j → S i = S' i) :
    adm G S j = adm G S' j := by
  apply filter_congr
  intro p _
  constructor
  · intro hs i h₁ h₂ z hz
    rw [← h i h₂]
    exact hs i h₁ h₂ z hz
  · intro hs i h₁ h₂ z hz
    rw [h i h₂]
    exact hs i h₁ h₂ z hz

/-- After the lengths up to `r+1` have been treated, either there is a full
router or the selected paths have bounded fibers and few omitted admissible
paths at every treated length. Both constants precede the choice of graph. -/
theorem hierarchy (k s K A : ℕ) (hK : 0 < K) (hA : 0 < A) (r : ℕ) (hr : r ≤ k) :
    ∃ L d₀ : ℕ, 0 < L ∧ ∀ {V : Type} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d → BetweenDegrees G d (K*d) →
      (∃ R : Router G k, FullRouter R s) ∨ ∃ S : ℕ → Finset (List V),
        bounded S L (r+2) ∧ ∀ j, 1 ≤ j → j ≤ r+1 →
          A * (adm G S j \ S j).card < Fintype.card V * d^j := by
  induction r with
  | zero =>
    refine ⟨1, 1, Nat.one_pos, ?_⟩
    intro V _ _ G _ d hd _
    refine Or.inr ⟨paths G, ?_, ?_⟩
    · intro j hj hj' x y
      obtain rfl : j = 1 := by omega
      exact edge_bound x y
    · intro j _ _
      have he : adm G (paths G) j \ paths G j = ∅ :=
        sdiff_eq_empty_iff_subset.mpr (filter_subset ..)
      rw [he, card_empty, mul_zero]
      exact Nat.mul_pos Fintype.card_pos (pow_pos hd _)
  | succ r ih =>
    obtain ⟨L, d₀, hL, prev⟩ := ih (by omega)
    obtain ⟨c, hc, res⟩ := heavy_reservoir (r+1) K A L (by omega) hK hA hL
    obtain ⟨B, M, route⟩ := reservoir_router (r+1) (k-(r+1)) c s hc
    obtain ⟨T, d₁, hLT, _, force⟩ := res B M
    refine ⟨T, max d₀ d₁, hL.trans_le hLT, ?_⟩
    intro V _ _ G _ d hd hG
    rcases prev G d ((le_max_left ..).trans hd) hG with h | ⟨S, hb, hfew⟩
    · exact Or.inl h
    let U := adm G S (r+2)
    let H := heavy G S (r+2) T
    by_cases hm : Fintype.card V * d^(r+2) ≤ A * H.card
    · obtain ⟨R⟩ := force G d ((le_max_right ..).trans hd) hG S hb hm
      have full := route R
      rw [show r+1+(k-(r+1)) = k by omega] at full
      exact Or.inl full
    · let S' := Function.update S (r+2) (U \ H)
      have same (i : ℕ) (hi : i < r+2) : S' i = S i := Function.update_of_ne hi.ne ..
      have newLen : S' (r+2) = U \ H := Function.update_self ..
      have sameAdm (i : ℕ) (hi : i ≤ r+2) : adm G S' i = adm G S i :=
        adm_congr fun t ht => same t (lt_of_lt_of_le ht hi)
      refine Or.inr ⟨S', ?_, ?_⟩
      · intro j hj hj' x y
        rcases lt_or_eq_of_le (show j ≤ r+2 by omega) with h | rfl
        · rw [same j h]
          exact (hb j hj h x y).trans hLT
        · rw [newLen]
          exact light_bound _ _ x y
      · intro j hj hj'
        rcases lt_or_eq_of_le hj' with h | rfl
        · rw [sameAdm j h.le, same j h]
          exact hfew j hj (by omega)
        · rw [sameAdm _ le_rfl, newLen]
          change A * (U \ (U \ H)).card < _
          rw [sdiff_sdiff_self_left]
          exact lt_of_le_of_lt (Nat.mul_le_mul_left A (card_le_card inter_subset_right))
            (lt_of_not_ge hm)

end Erdos571.Routing
