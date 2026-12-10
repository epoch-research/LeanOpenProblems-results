import Submission.LayerReduction

/-!
# A single-rank two-layer reduction

If consecutive layers are nested under upper shadows, the missing sets are nested under
lower shadows. Kruskal–Katona on those relative complements propagates a star cap from the
upper layer to the lower one. Thus the top two-layer tradeoff gives all the caps needed for
interpolation, without any hypothesis on matching-free families of smaller rank.
-/

namespace Erdos1020.RankReduction

open Finset Shifts Trace Interpolate
open scoped FinsetFamily

/-- If the upper layer is no larger than the `s`-star, neither is the lower layer,
provided that `d + 1` vertices fit outside the centers. -/
theorem cap_of_upper_cap {m s d : ℕ} {A R : Finset (Finset (Fin m))}
    (hdq : d + 1 ≤ m - s) (hA : (A : Set (Finset (Fin m))).Sized d)
    (hR : (R : Set (Finset (Fin m))).Sized (d + 1)) (hup : ∂⁺ A ⊆ R)
    (hcap : R.card ≤ B m s (d + 1)) : A.card ≤ B m s d := by
  let H := univ.powersetCard (d + 1) \ R
  have hH : (H : Set (Finset (Fin m))).Sized (d + 1) := fun _ he ↦
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have hcount : (m - s).choose (d + 1) ≤ H.card := by
    simp only [H, card_sdiff_of_subset hR.subset_powersetCard_univ, card_powersetCard, card_univ,
      Fintype.card_fin]
    have := Nat.choose_le_choose (d + 1) (Nat.sub_le m s)
    unfold B at hcap
    omega
  have hKK : (m - s).choose d ≤ (∂ H).card := by
    simpa using kruskal_katona_lovasz_form (i := 1) (by omega) hdq (Nat.sub_le m s) hH hcount
  have hshadow : ∂ H ⊆ univ.powersetCard d \ A := by
    intro a ha
    refine mem_sdiff.mpr ⟨mem_powersetCard_univ.mpr (by simpa using hH.shadow ha), ?_⟩
    obtain ⟨x, hx, he⟩ := mem_shadow_iff_insert_mem.mp ha
    exact fun h ↦ (mem_sdiff.mp he).2 (hup (insert_mem_upShadow h hx))
  have hlower := hKK.trans (card_le_card hshadow)
  rw [card_sdiff_of_subset hA.subset_powersetCard_univ, card_powersetCard, card_univ,
    Fintype.card_fin] at hlower
  have hsize : A.card ≤ m.choose d := by simpa using hA.card_le
  unfold B
  omega

/-- The two-layer inequality at rank `r` alone implies the matching-free upper bound at
that rank, for every `n ≥ r * k - 1`. -/
theorem upper_of_twoLayer {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hP : LayerReduction.TwoLayer r k) {n : ℕ} (hn : r * k - 1 ≤ n)
    {F : Finset (Finset (Fin n))} (hu : (F : Set (Finset (Fin n))).Sized r)
    (hno : ¬ HasMatching F k) : F.card ≤ max ((r * k - 1).choose r) (B n (k - 1) r) := by
  classical
  obtain ⟨G, hcard, hG, hnoG, hshift⟩ := exists_leftShifted F hu hno
  rw [← hcard]
  let m := r * k - 1
  let T := trace G hn
  let L := layer T
  let f := fun d ↦ (L d).card
  have hrq : r ≤ m - (k - 1) := by
    dsimp [m]
    rw [prefix_sub_centers]
    exact (show r ≤ (r - 1) * 2 by omega).trans (Nat.mul_le_mul_left _ hk)
  have hrm := hrq.trans (Nat.sub_le m (k - 1))
  have hsm : k - 1 ≤ m := Nat.sub_le_sub_right (Nat.le_mul_of_pos_left k (by omega)) 1
  have nest (d : ℕ) (hd : d < r) : ∂⁺ (L d) ⊆ L (d + 1) := upShadow_layer_subset hn hshift hG hd
  have down (d : ℕ) (hd : d < r) : f (d + 1) ≤ B m (k - 1) (d + 1) → f d ≤ B m (k - 1) d :=
    cap_of_upper_cap ((Nat.succ_le_of_lt hd).trans hrq) (layer_sized T d) (layer_sized T (d + 1))
      (nest d hd)
  have hlast : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  have hup := nest (r - 1) (by omega)
  rw [hlast] at hup
  have hun : L (r - 1) ∪ L r ⊆ T := union_subset (layer_subset _ _) (layer_subset _ _)
  have hm : ¬ HasMatching (L (r - 1) ∪ L r) k := fun ⟨M, hM, hc, hd⟩ ↦
    not_hasMatching_trace hn hshift hG hnoG ⟨M, hM.trans hun, hc, hd⟩
  have hp : (m - (k - 1)).choose r * f (r - 1) ≤ (m.choose r - f r) * B m (k - 1) (r - 1) :=
    hP _ _ (layer_sized _ _) (layer_sized _ _) hup hm
  -- Either the top cap propagates, or there are so few top holes that the tradeoff forces the cap.
  have capLast : f (r - 1) ≤ B m (k - 1) (r - 1) := by
    by_cases h : f r ≤ B m (k - 1) r
    · apply down _ (by omega)
      rwa [hlast]
    · have hmiss : m.choose r - f r ≤ (m - (k - 1)).choose r := by unfold B at h; omega
      exact Nat.le_of_mul_le_mul_left (hp.trans (Nat.mul_le_mul_right _ hmiss)) (Nat.choose_pos hrq)
  have cap {d : ℕ} (hd : d ≤ r - 1) : f d ≤ B m (k - 1) d := by
    induction hd using Nat.decreasingInduction with
    | self => exact capLast
    | of_succ d hd ih => exact down d (by omega) ih
  have hf0 : f 0 = 0 := by simpa using cap (Nat.zero_le (r - 1))
  have step (d : ℕ) (hd : 1 ≤ d) (hdr : d < r - 1) :
      f d * B m (k - 1) (d + 1) ≤ f (d + 1) * B m (k - 1) d := by
    have hs := Profile.upperShadow_profile (L d) hd (by omega : d + 1 ≤ m) (by omega : 1 ≤ k - 1)
      hsm (layer_sized T d) (cap hdr.le)
    exact hs.trans (Nat.mul_le_mul_right _ (card_le_card (nest d (by omega))))
  have hfr : f r ≤ m.choose r := by simpa using (layer_sized T r).card_le
  exact (card_le_sum_layers hn hG).trans
    (sum_le_max f hr (by omega) hsm (by omega) hn hf0 capLast step hp hfr)

end Erdos1020.RankReduction
