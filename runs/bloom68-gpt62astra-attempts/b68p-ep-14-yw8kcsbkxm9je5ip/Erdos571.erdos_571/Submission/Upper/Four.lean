import Submission.Upper.FourPrune
import Submission.Upper.FourForce

/-! # The length-three estimate for the all-four path of hubs

Five reciprocal-tolerance fees, at maximum-degree scale: improper lightness,
the one-ray filter, two pruning fees, and the surviving family. The sole
local input is the adjustable two-path estimate for the very same clean
power. The conclusion also works for zero sheets. -/

namespace Erdos571.Local
open Finset SimpleGraph Batch Hub Bounce Four

/-- For *any* path of hubs with any numbers of terminal arms, and every
sheet count, the length-two estimate implies the length-three estimate for
the original all-four template, without a minimum degree assumption. -/
theorem four_three_of_two {h t : ℕ} (a : Hubs h → ℕ) (two : Few (Alg.cleanPower (template a 4) t) 2) :
    Few (Alg.cleanPower (template a 4) t) 3 := by
  classical
  intro A
  let C := 5*(A+1)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨r,N,two⟩ := two (C*(3+1)^2)
  let cut := fun _ : ℕ ↦ r
  obtain ⟨L,bd⟩ := counts_exist cut 2
  obtain ⟨B,s₀,filtering⟩ := filter_before (t := t) a bd C
  let Q := liftSize a 4 t+1
  let g := width a t
  let S := B+1+gain C L B Q g
  let s := s₀+C*pairMin 3 L S+4*Q+2
  refine ⟨s,max N ((2*g+1)*C),?_⟩
  intro n D G inst hD deg free
  let R := rawRichPaths G 3 s
  let F := R.filter (LightTo cut 2)
  let scale := n*D^3
  have earlier := two n D G ((le_max_left ..).trans hD) deg free
  have loss₁ : C*(R.filter fun p ↦ ¬LightTo cut 2 p).card ≤ scale := by
    simpa only [Fintype.card_fin] using proper_loss hC deg R cut (by
      intro d hd hj; obtain rfl : d = 2 := by omega
      simpa only [support_same,cut,Fintype.card_fin] using earlier)
  have light {p : Four.Path G} (hp : p ∈ F) := (mem_filter.mp hp).2
  have raw {p : Four.Path G} (hp : p ∈ F) : RichEnds G 3 s (leaf p) (pivot p) := mem_raw.mp (mem_filter.mp hp).1
  obtain ⟨U,E,exc,cross,loss₂⟩ := filtering (by dsimp [s]; omega : s₀ ≤ s) deg free F (fun _ hp ↦ raw hp) (fun _ hp ↦ light hp)
  let Z := F.filter fun p ↦ leaf p ∈ U (ray p)
  have sub : Z ⊆ R := (filter_subset ..).trans (filter_subset ..)
  obtain ⟨P,inc,pay,pre,pack⟩ := prune_after (C := C) (S := S) bd deg hC ((le_max_right ..).trans hD)
    (show C*pairMin 3 L S ≤ s by dsimp [s]; omega) Z sub (fun _ hp ↦ light (mem_filter.mp hp).1)
  have cost := retained_bound a bd deg free U E exc cross P (fun _ hp ↦ (mem_filter.mp (inc hp)).2)
    (fun _ hp ↦ raw (mem_filter.mp (inc hp)).1) (fun _ hp ↦ light (mem_filter.mp (inc hp)).1)
    (show 4*Q+1 < s by dsimp [s]; omega) pre pack
  rw [Fintype.card_fin] at loss₂ pay cost
  let bad := F.filter (fun p ↦ leaf p ∉ U (ray p))
  have charge : C*bad.card ≤ scale := by
    apply le_trans _ loss₂
    apply Nat.mul_le_mul_left; apply card_le_card; intro p hp; simpa only [bad,mem_filter] using hp
  have eq₁ := congrArg (C*·) (card_filter_add_card_filter_not (s := R) (LightTo cut 2))
  have eq₂ := congrArg (C*·) (card_filter_add_card_filter_not (s := F) (fun p ↦ leaf p ∈ U (ray p)))
  change C*(F.card+_) = C*R.card at eq₁
  change C*(Z.card+bad.card) = C*F.card at eq₂
  rw [Nat.mul_add] at eq₁ eq₂
  change C*Z.card ≤ C*P.card+2*scale at pay
  change C*P.card ≤ scale at cost
  have total : C*R.card ≤ 5*scale := by omega
  change A*R.card ≤ scale
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5)
  calc 5*(A*R.card) = (5*A)*R.card := (Nat.mul_assoc ..).symm
       _ ≤ C*R.card := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
       _ ≤ _ := total

end Erdos571.Local
