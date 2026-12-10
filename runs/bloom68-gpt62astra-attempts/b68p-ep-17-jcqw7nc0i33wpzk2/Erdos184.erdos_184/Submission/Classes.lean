import Submission.ClassesDRC

/-!
# Dense class extraction

`EG184.dense_classes` partitions `W` after excluding its high boundary and
a small final remainder. Its hypotheses use the same integer degree thresholds
as the dense core gap. No logarithmic hypothesis, graph validity, or additional
lower bound on `S.card` is needed here. In fact the incidence estimates do not
require `W` and `X` to be disjoint.
-/

namespace EG184.Classes

/-- Repeatedly extract a nonempty good set from the remaining vertices. The
induction stops precisely when fewer than `k` vertices remain. -/
private theorem greedy {k : ℕ} {Good : Finset ℕ → Prop} (B : Finset ℕ)
    (step : ∀ Y ⊆ B, k ≤ Y.card → ∃ U ⊆ Y, U.Nonempty ∧ Good U) :
    ∃ R ⊆ B, R.card < k ∧ ∃ 𝒰 : Finset (Finset ℕ),
      (𝒰 : Set (Finset ℕ)).PairwiseDisjoint id ∧ 𝒰.biUnion id = B \ R ∧ ∀ U ∈ 𝒰, Good U := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hk : k ≤ B.card
    · obtain ⟨U, hUB, hn, hU⟩ := step B (Finset.Subset.refl _) hk
      obtain ⟨R, hR, hsmall, us, hd, hcover, hgood⟩ :=
        ih (B \ U) (Finset.sdiff_ssubset hUB hn) fun Y hY => step Y (hY.trans Finset.sdiff_subset)
      refine ⟨R, hR.trans Finset.sdiff_subset, hsmall, insert U us, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        apply hd.insert
        intro V hV _
        have hs : V ⊆ (B \ U) \ R := hcover ▸ Finset.subset_biUnion_of_mem id hV
        exact Finset.disjoint_sdiff.mono_right (hs.trans Finset.sdiff_subset)
      · rw [Finset.biUnion_insert, hcover]
        ext x
        have hu := @hUB x
        have hr := @hR x
        simp only [id_eq, Finset.mem_union, Finset.mem_sdiff] at hr ⊢
        tauto
      · intro V hV
        exact (Finset.mem_insert.mp hV).elim (fun h => h ▸ hU) (hgood V)
    · exact ⟨B, Finset.Subset.refl _, Nat.lt_of_not_ge hk, ∅, by simp, by simp, by simp⟩

end EG184.Classes

namespace EG184

/-- Exceptional vertices and the class partition of the rest of `W`. The size
and relay lower bounds are recorded before division, so they do not lose a
vertex to rounding. See `class_size` and `relays_half` for the quotient forms. -/
structure DenseClasses (S : Finset ℕ) (F : Finset Edge) (p : ℕ) (W X T : Finset ℕ)
    (𝒰 : Finset (Finset ℕ)) : Prop where
  T_sub : T ⊆ W
  boundary_sub : Classes.highBoundary F W X (S.card / p^16) ⊆ T
  T_card : T.card ≤ 2 * S.card / p^5
  pairwiseDisjoint : (𝒰 : Set (Finset ℕ)).PairwiseDisjoint id
  cover : 𝒰.biUnion id = W \ T
  class_count : 𝒰.card ≤ p^7
  class_size_mul : ∀ U ∈ 𝒰, S.card ≤ p^7 * U.card
  degree : ∀ U ∈ 𝒰, ∀ u ∈ U, (N F X u).card ≤ S.card / p^16
  relay_mul : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    U.card ≤ 2 * (relays F W (S.card / p^3) U x y).card

namespace DenseClasses

variable {S W X T U : Finset ℕ} {F : Finset Edge} {p x y : ℕ} {𝒰 : Finset (Finset ℕ)}

theorem class_sub (h : DenseClasses S F p W X T 𝒰) (hU : U ∈ 𝒰) : U ⊆ W \ T :=
  h.cover ▸ Finset.subset_biUnion_of_mem id hU

theorem class_size (h : DenseClasses S F p W X T 𝒰) (hU : U ∈ 𝒰) : S.card / p^7 ≤ U.card :=
  Nat.div_le_of_le_mul (h.class_size_mul U hU)

theorem relays_half (h : DenseClasses S F p W X T 𝒰) (hU : U ∈ 𝒰) (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) : U.card / 2 ≤ (relays F W (S.card / p^3) U x y).card :=
  Nat.div_le_of_le_mul (h.relay_mul U hU x hx y hy hxy)

end DenseClasses

/-- The dense class extraction with the explicit absolute lower bound `100000`
on `p`. The degree bounds are measured into `W` and refer to the original `F`.
All sizes and quotients refer to the original vertex count `S.card`. -/
theorem dense_classes {S W X : Finset ℕ} {F : Finset Edge} {p : ℕ}
    (hp : 100000 ≤ p) (hm : p^10000 ≤ S.card) (hW : W ⊆ S) (hX : X ⊆ S)
    (hmin : ∀ w ∈ W, S.card / (2*p) ≤ (N F W w).card)
    (hout : ∀ b ∈ X, (N F W b).card ≤ S.card / p^64) :
    ∃ (T : Finset ℕ) (𝒰 : Finset (Finset ℕ)), DenseClasses S F p W X T 𝒰 := by
  classical
  let m := S.card
  let H := Classes.highBoundary F W X (m / p^16)
  let B := W \ H
  let Good := fun U : Finset ℕ => m ≤ p^7 * U.card ∧
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → U.card ≤ 2 * (relays F W (m / p^3) U x y).card
  have hp0 : 0 < p := by omega
  have h7 : p^7 ≤ m := calc
    p^7 ≤ p^10000 := Nat.pow_le_pow_right hp0 (by decide)
    _ ≤ m := hm
  have hm0 : 0 < m := (pow_pos hp0 7).trans_le h7
  have hstep (Y : Finset ℕ) (hY : Y ⊆ B) (hy : m / p^5 ≤ Y.card) :
      ∃ U ⊆ Y, U.Nonempty ∧ Good U := by
    obtain ⟨U, hU, hs, hr⟩ := Classes.extract hp h7 (Finset.card_le_card hW)
      (hY.trans Finset.sdiff_subset) hy hmin
    refine ⟨U, hU, Finset.card_pos.mp ?_, hs, hr⟩
    exact Nat.pos_of_mul_pos_left (hm0.trans_le hs)
  obtain ⟨R, hRB, hsmall, us, hd, hc, hg⟩ := Classes.greedy B hstep
  let T := H ∪ R
  have hT : T ⊆ W := Finset.union_subset (Finset.filter_subset ..) (hRB.trans Finset.sdiff_subset)
  have hcover : us.biUnion id = W \ T := by
    rw [hc]
    ext x
    simp only [T, B, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hH : H.card ≤ m / p^5 := (Classes.highBoundary_card hp0 hm0 (Finset.card_le_card hX) hout).trans
    (Nat.div_le_div_left (Nat.pow_le_pow_right hp0 (by decide : 5 ≤ 48)) (pow_pos hp0 5))
  refine ⟨T, us, {
    T_sub := hT
    boundary_sub := Finset.subset_union_left
    T_card := ?_
    pairwiseDisjoint := hd
    cover := hcover
    class_count := ?_
    class_size_mul := fun U hU => (hg U hU).1
    degree := ?_
    relay_mul := fun U hU => (hg U hU).2 }⟩
  · apply (Nat.le_div_iff_mul_le (pow_pos hp0 5)).mpr
    calc
      T.card * p^5 ≤ (H.card + R.card) * p^5 := Nat.mul_le_mul_right _ (Finset.card_union_le ..)
      _ ≤ (m / p^5 + m / p^5) * p^5 := Nat.mul_le_mul_right _ (Nat.add_le_add hH hsmall.le)
      _ = 2 * (m / p^5 * p^5) := by ring
      _ ≤ 2 * m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  · apply Nat.le_of_mul_le_mul_right (c := m) _ hm0
    calc
      us.card * m ≤ ∑ U ∈ us, p^7 * U.card := us.card_nsmul_le_sum _ _ fun U hU => (hg U hU).1
      _ = p^7 * (us.biUnion id).card := by rw [← Finset.mul_sum, Finset.card_biUnion hd]; rfl
      _ ≤ p^7 * m := by rw [hcover]; exact Nat.mul_le_mul_left _ (Finset.card_le_card
        (Finset.sdiff_subset.trans hW))
  · intro U hU u hu
    have hus : u ∈ us.biUnion id := Finset.mem_biUnion.mpr ⟨U, hU, hu⟩
    have hub : u ∈ B := (Finset.mem_sdiff.mp (hc ▸ hus)).1
    obtain ⟨huw, huH⟩ := Finset.mem_sdiff.mp hub
    exact Nat.le_of_not_gt fun h => huH (Finset.mem_filter.mpr ⟨huw, h⟩)

end EG184
