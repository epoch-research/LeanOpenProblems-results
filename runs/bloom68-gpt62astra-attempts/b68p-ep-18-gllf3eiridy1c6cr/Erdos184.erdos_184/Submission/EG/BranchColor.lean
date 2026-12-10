import Submission.EG.BranchSelector
import Submission.EG.BranchBoundary
import Submission.EG.BranchBounds
import Submission.EG.PaletteSampler
import Submission.EG.SelectorRobust

/-! # Simultaneous selector degree and exterior collision tests

The minimum is only tested away from marks and initially poor vertices. The
maximum, which will pay for forbidden vertices in group routing, is tested
at *every* unmarked patch vertex. Both use the same draw as the collision
budget. -/
namespace EG.Branch
open Finset

structure Colored (V Q B : Vs) (H J : Ed) (n scale : ℕ) where
  E : Ed
  sub : E ⊆ J
  c : ℕ → Fin (colors scale)
  monoEdge : ∀ x y, s(x,y) ∈ E → c x = c y
  G : Vs
  good : G ⊆ Q \ B
  poor : ((Q \ B) \ G).card ≤ 2*cap n*B.card
  low : ∀ x ∈ G, 2*size n scale ≤ (nbr E (Q \ B) x).card
  high : ∀ x ∈ Q \ B, (nbr E (Q \ B) x).card ≤ width n scale * routeDen n
  budget : Color.hits (indices H (V \ Q) (Q \ B)) (fun i c' => c' i.2.1 = c' i.2.2) c ≤ Q.card
  load_le : scale^2 ≤ n

private theorem tail {P : Vs} {n a : ℕ} (hk : 40000 ≤ lg n) (hn : P.card ≤ n) (ha : 16*lg n ≤ a) :
    P.card * Real.exp (-(a : ℝ)/8) ≤ 1/8 := by
  apply Palette.small_budget (K := lg n) (by omega) (Palette.card_le_exp_lg hn)
  have : 16*(lg n : ℝ) ≤ a := by exact_mod_cast ha
  linarith

theorem color_patch {V Q B : Vs} {H J : Ed} {n scale : ℕ} (hk : 40000 ≤ lg n)
    (hn : V.card ≤ n) (hQ : Q ⊆ V) (hq : 2 ≤ Q.card) (hj : On Q J)
    (hr : Robust Q J (betaDen n) (scale^8/3)) (hw : initialWidth n ≤ scale)
    (hthin : H.card ≤ Q.card*scale*(lg n)^8) (hB : B ⊆ Q)
    (hcol : ∀ y ∈ V \ Q, (nbr H (Q \ B) y).card ≤ scale^2) : Nonempty (Colored V Q B H J n scale) := by
  classical
  let A := Q \ B
  let U := V \ B
  let O := V \ Q
  let κ := cap n
  let t := size n scale
  let M := colors scale
  let I := indices H O A
  have hAQ : A ⊆ Q := sdiff_subset
  have hAU : A ⊆ U := fun _ hx => mem_sdiff.mpr ⟨hQ (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hAn := (card_le_card (hAQ.trans hQ)).trans hn
  have hκ : 1 ≤ κ := by dsimp [κ,cap]; omega
  have hs : 0 < scale := (pow_pos (by omega : 0 < lg n) 2000).trans_le hw
  have hM : 0 < M := by dsimp [M,colors]; positivity
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have ht : 4*lg n ≤ t := tail_rate hk hw
  have htp : 0 < t := by omega
  have hhalf : 0 < 4*t*M := by positivity
  obtain ⟨F,hF,hon,deg⟩ := Selector.exists_robust_degree_subgraph hj hr hq (selector_rate n scale)
  change ∀ x ∈ Q, 2*(4*t*M) ≤ (nbr F Q x).card ∧ (nbr F Q x).card ≤ κ*(2*(4*t*M)) at deg
  -- Nontriviality of the patch makes the selected quota a genuine lower
  -- bound on its order, hence the desired load is below the ambient order.
  have hload : scale^2 ≤ n := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
    calc
      _ ≤ M := Nat.le_self_pow (by decide) _
      _ ≤ 4*t*M := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ (nbr F Q x).card := (show 4*t*M ≤ 2*(4*t*M) by omega).trans (deg x hx).1
      _ ≤ Q.card := card_le_card (filter_subset ..)
      _ ≤ _ := (card_le_card hQ).trans hn
  obtain ⟨G,hG,hpoor,hl⟩ := after_marks hhalf hB deg
  have hlow (v : ℕ) (hv : v ∈ G) : ((4*t : ℕ) : ℝ) ≤ (nbr (inside F A) U v).card / (M : ℝ) := by
    rw [nbr_inside_ground F hAU (hG hv),le_div_iff₀ hM']
    exact_mod_cast hl v hv
  have hhigh (v : ℕ) (hv : v ∈ A) : (nbr (inside F A) U v).card / (M : ℝ) ≤ ((8*κ*t : ℕ) : ℝ) := by
    rw [nbr_inside_ground F hAU hv,div_le_iff₀ hM']
    have h := (card_le_card (nbr_sub (E := F) Subset.rfl hAQ v)).trans (deg v (hAQ hv)).2
    rw [show κ*(2*(4*t*M)) = 8*κ*t*M by ring] at h
    exact_mod_cast h
  have hends (i : ℕ × ℕ × ℕ) (hi : i ∈ I) : i.2.1 ∈ U ∧ i.2.2 ∈ U ∧ i.2.1 ≠ i.2.2 := by
    obtain ⟨_,hx,hz,hne⟩ := mem_indices.mp hi
    exact ⟨hAU (mem_filter.mp hx).1,hAU (mem_filter.mp hz).1,hne⟩
  have hq' : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : (I.card : ℝ)/M/Q.card ≤ 1/4 := by
    have hd : Disjoint O A := (show Disjoint Q O from disjoint_sdiff).symm.mono_right hAQ
    have h := (Nat.mul_le_mul_left 4 (indices_card H hd hcol)).trans (collision_rate hk hw hthin)
    have h' : 4*(I.card : ℝ) ≤ Q.card*M := by exact_mod_cast h
    rw [div_le_iff₀ hq',div_le_iff₀ hM']; linarith only [h']
  have h₁ := tail hk ((card_le_card hG).trans hAn) (show 16*lg n ≤ 4*t by omega)
  have h₂ := tail hk hAn (show 16*lg n ≤ 8*κ*t by
    nlinarith only [ht,Nat.mul_le_mul_right t hκ])
  obtain ⟨c,cl,cu,cb⟩ := Color.exists_branch_coloring_on U (inside F A)
    ((hon.inside A).mono hAU Subset.rfl) G A (hG.trans hAU) hAU hM hlow hhigh
    I (fun i => i.2.1) (fun i => i.2.2) hends hq' (by linarith only [h₁,h₂,hc])
  refine ⟨{ E := own F c, sub := (show own F c ⊆ F from filter_subset ..).trans hF,
            c := c, monoEdge := fun _ _ he => (adj_own.mp he).2,
            G := G, good := hG, poor := hpoor, low := ?_, high := ?_,
            budget := by exact_mod_cast cb.le, load_le := hload }⟩
  · intro v hv
    have h := cl v hv
    rw [nbr_inside_ground F hAU (hG hv),own_degree] at h
    have : ((2*t : ℕ) : ℝ) ≤ (nbr (own F c) A v).card := by push_cast at h ⊢; linarith only [h]
    exact_mod_cast this
  · intro v hv
    have h := cu v hv
    rw [nbr_inside_ground F hAU hv,own_degree] at h
    have h' : (nbr (own F c) A v).card ≤ 2*(8*κ*t) := by exact_mod_cast h
    exact h'.trans_eq (by dsimp only [κ,t,size,routeDen]; ring)

end EG.Branch
