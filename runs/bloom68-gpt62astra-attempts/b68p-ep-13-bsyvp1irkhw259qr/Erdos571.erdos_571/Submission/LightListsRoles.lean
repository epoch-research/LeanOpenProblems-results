import Submission.RouteBase

/-! Role-color averaging and selection of an ordered endpoint fiber. -/
namespace T571.LightLists
open Finset
open scoped Classical

variable {X : Type} [Fintype X] {l : ℕ}

/-- Overwrite the colors on an injective path by the prescribed role colors.
The overwritten coloring and the old colors of these positions recover the original. -/
private theorem colors_per_path {p : Seq X l} (hp : Function.Injective p) :
    Fintype.card (X → Fin (l+1)) ≤
      (univ.filter (fun c : X → Fin (l+1) ↦ ∀ i, c (p i) = i)).card * (l+1)^(l+1) := by
  classical
  let fix (c : X → Fin (l+1)) (x : X) := if x ∈ Set.range p then Function.invFun p x else c x
  let enc (c : X → Fin (l+1)) := (fix c, c ∘ p)
  have hfix (c : X → Fin (l+1)) (i) : fix c (p i) = i := by
    simp [fix, Function.leftInverse_invFun hp i]
  have hi : Function.Injective enc := by
    intro c c' h
    funext x
    by_cases hx : x ∈ Set.range p
    · obtain ⟨i,rfl⟩ := hx
      exact congrFun (congrArg Prod.snd h) i
    · simpa only [enc, fix, if_neg hx] using congrFun (congrArg Prod.fst h) x
  have hb := card_le_card_of_injOn (s := univ) (t := (univ.filter (fun c : X → Fin (l+1) ↦ ∀ i, c (p i) = i)) ×ˢ (univ : Finset (Fin (l+1) → Fin (l+1))))
    enc (fun c _ ↦ mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hfix c⟩, mem_univ _⟩) hi.injOn
  simpa using hb

/-- Some role partition keeps a constant fraction of the paths. -/
theorem separate_roles (P : Finset (Seq X l)) (hinj : ∀ p ∈ P, Function.Injective p) :
    ∃ Q ⊆ P, P.card ≤ (l+1)^(l+1) * Q.card ∧
      ∀ p ∈ Q, ∀ q ∈ Q, ∀ i j, p i = q j → i = j := by
  classical
  let R (p : Seq X l) (c : X → Fin (l+1)) := ∀ i, c (p i) = i
  let U : Finset (X → Fin (l+1)) := univ
  let H := (l+1)^(l+1)
  obtain ⟨c,_,hc⟩ := U.exists_max_image (fun c ↦ (P.bipartiteBelow R c).card) univ_nonempty
  let Q := P.bipartiteBelow R c
  refine ⟨Q, filter_subset .., ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left (c := U.card) _ (card_pos.mpr univ_nonempty)
    calc
      U.card * P.card = ∑ _p ∈ P, U.card := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ P, (U.bipartiteAbove R p).card * H := sum_le_sum fun p hp ↦
        (card_univ.trans_le (colors_per_path (hinj p hp)))
      _ = (∑ c' ∈ U, (P.bipartiteBelow R c').card) * H := by
        rw [← sum_mul, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      _ ≤ (U.card * Q.card) * H := Nat.mul_le_mul_right _ (U.sum_le_card_nsmul _ _ hc)
      _ = U.card * (H * Q.card) := by ring
  · intro p hp q hq i j eq
    exact (((mem_bipartiteBelow ..).mp hp).2 i).symm.trans ((congrArg c eq).trans (((mem_bipartiteBelow ..).mp hq).2 j))

/-- Maximum over the `n²` ordered pairs of ends. -/
theorem best_ends [Nonempty X] (S : Finset (Seq X l)) :
    ∃ u v : X, S.card ≤ (Fintype.card X * Fintype.card X) * (Fiber S u v).card := by
  classical
  let e (p : Seq X l) := (p 0, p (Fin.last l))
  let w (b : X × X) := (S.filter (fun p ↦ e p = b)).card
  obtain ⟨⟨u,v⟩,_,hm⟩ := univ.exists_max_image w univ_nonempty
  refine ⟨u,v, ?_⟩
  calc
    S.card = ∑ b, w b := card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
    _ ≤ (univ : Finset (X × X)).card * w (u,v) := univ.sum_le_card_nsmul w _ hm
    _ = _ := by simp [w, e, Fiber, Prod.mk.injEq]

end T571.LightLists
