import Submission.StreamProfile
import Submission.ScheduleEntropy

/-! # Entropy of realized tuples of stream row profiles

The net is `Profiles.net` and its elements have the dependent tuple type
`(z : A) → Profiles.RowProfile h z.val`. We only count the image of the
actual targets under `Profiles.code h A`; neither the target-to-code map nor
any individual row descriptor need be injective.
-/

namespace Erdos66.ProfileEntropy

open Erdos66.Stream Erdos66.Stream.Profiles Erdos66.Sliding Erdos66.ScheduleEntropy
open Finset Filter

/-- The row bounds in the profile and schedule modules use exactly the same cuts and costs. -/
theorem rowBound_eq_rowCap (C : Configuration) (G : ℕ → ℕ) (u : ℕ × ℕ) (top : ℕ) :
    rowBound C G (lowCut C u) (highCut C u) top = rowCap C (slotCost C G) top u.1 u.2 := rfl

open Classical in
/-- Restricting to the realized joint codes works also for empty target/row sets.
The ambient type of row profiles need not be a `Fintype`. -/
theorem image_subset_net {C : Configuration} (h : Law C) (A : Finset (ℕ × ℕ))
    {N : Finset ℕ} {top : ℕ} (hN : ∀ n ∈ N, n ≤ top) :
    N.image (code h A) ⊆ net h A top :=
  image_subset_iff.mpr (fun n hn ↦ code_mem_net h A (hN n hn))

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)
    (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ)

/-- Only boundedness of the chain-indexed mask is needed for the descriptor law. -/
theorem config_law (hb : ∀ t a, a ∈ S t → a < s.B t) : Law (s.config S col) where
  pos r := Nat.zero_lt_of_lt (s.aug_pos r)
  bounded := by
    rintro (_ | t) a ha
    · simp [Chain.config] at ha
    · exact hb t a ha

/-- A carry-zero count suffices. Slot zero has empty mask and needs no count input. -/
theorem config_cyclicBound {G : ℕ → ℕ}
    (hg : ∀ t z, ((S t ×ˢ S t).filter fun q ↦ (q.1 + q.2) % s.B t = z % s.B t).card ≤ G (t+1)) :
    CyclicBound (s.config S col) G := by
  rintro (_ | t) z
  · simp [Chain.config]
  · exact hg t z

/-- The actual color alphabet is the image of the mask, not all natural-valued colors.
Chain slot `t` is physical slot `t+1`, including in the cyclic row bound `G`. -/
theorem slotCost_succ (G : ℕ → ℕ) (t : ℕ) :
    slotCost (s.config S col) G (t+1) = (1 + 2 * ((S t).image (col t)).card^2)^(2 * G (t+1)) := rfl

/-- The prime-certificate inequality can thus be supplied in its original, chain-indexed form. -/
theorem smallSlots_of_profile_log {G p : ℕ → ℕ} {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (hp : ∀ t, p t ≤ s.B t)
    (hlog : ∀ t R, R ≤ s.r t + 4 →
      (R+1:ℝ)^2 * Real.log (((1 + 2 * ((S t).image (col t)).card^2)^(2 * G (t+1)) : ℕ) : ℝ) ≤
        δ R * Real.log (p t)) :
    SmallSlots s (slotCost (s.config S col) G) δ :=
  smallSlots_of_prime s hδ hp hlog

/-- Eventually all rows in a schedule row set have a valid common window, in either
orientation. The conclusion is also the window condition used by `ProfileEdges`. -/
theorem eventual_windows :
    ∀ᶠ J : ℕ in atTop, ∀ A, RowSet s J A → ∀ u ∈ A,
      lowCut (s.config S col) u ≤ highCut (s.config S col) u ∧
        (s.config S col).hi u.1 ≤ u.1 ∧ (s.config S col).hi u.2 ≤ u.2 := by
  obtain ⟨M, hM⟩ := s.near_outside_size.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (M+1)] with J hJ A hA u hu
  obtain ⟨i, j, hnear, hij, hj, hJj, huv⟩ := hA u hu
  have h₁ := s.lo_mono hij
  have h₂ : s.hi i ≤ s.hi j := Nat.sub_le_sub_right hij _
  have h₃ := (hM j (by omega) i hnear hij).2
  have hi' : s.hi i ≤ i := Nat.sub_le ..
  have hj' : s.hi j ≤ j := Nat.sub_le ..
  rcases huv with rfl | rfl <;>
    simp only [lowCut, highCut, Chain.config, max_le_iff, le_min_iff, Nat.succ_le_succ_iff] <;> omega

/-- Uniform stage budget for the covering product net itself. -/
theorem net_le_budget (h : Law (s.config S col)) {G : ℕ → ℕ}
    (hg : CyclicBound (s.config S col) G) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hsmall : SmallSlots s (slotCost (s.config S col) G) δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (A : Finset (ℕ × ℕ)) (top : ℕ),
      RowSet s J A → A.card ≤ 8196 → top ≤ 2 * s.Q (J+1) →
      ((net h A top).card : ℝ) ≤ budget s δ J := by
  filter_upwards [product_le s S col hδ hsmall, eventual_windows s S col] with J hprod hw A top hA hc ht
  have hcap := card_net h hg A top (fun u hu ↦ (hw A hA u hu).1)
  exact (Nat.cast_le.mpr hcap).trans (hprod A top hA hc ht)

open Classical in
/-- The bound on tuples of realized row profiles, uniform in the finite target set `N`.
The image is definitionally `Profiles.realizedCodes h A N` when importing `ProfileEdges`. -/
theorem image_le_budget (h : Law (s.config S col)) {G : ℕ → ℕ}
    (hg : CyclicBound (s.config S col) G) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hsmall : SmallSlots s (slotCost (s.config S col) G) δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (A : Finset (ℕ × ℕ)) (top : ℕ) (N : Finset ℕ),
      RowSet s J A → A.card ≤ 8196 → top ≤ 2 * s.Q (J+1) → (∀ n ∈ N, n ≤ top) →
      ((N.image (code h A)).card : ℝ) ≤ budget s δ J := by
  filter_upwards [net_le_budget s S col h hg hδ hsmall] with J hnet A top N hA hc ht hN
  exact (Nat.cast_le.mpr (card_le_card (image_subset_net h A hN))).trans (hnet A top hA hc ht)

/-- A subset of shifted `nearList` rows and their transposes still fits the row-count bound. -/
theorem card_le_of_nearList {n₀ : ℕ} {A : Finset (ℕ × ℕ)}
    (hA : ∀ u ∈ A, ∃ i j, (i,j) ∈ s.nearList n₀ ∧ (u = (i+1,j+1) ∨ u = (j+1,i+1))) :
    A.card ≤ 8196 := by
  let f (u : ℕ × ℕ) := (u.1+1, u.2+1)
  let L := s.nearList n₀
  have h : A ⊆ L.image f ∪ L.image (fun u ↦ (f u).swap) := by
    intro u hu
    obtain ⟨i, j, hz, rfl | rfl⟩ := hA u hu
    · exact mem_union_left _ (mem_image.mpr ⟨(i,j), hz, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(i,j), hz, rfl⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add
    (card_image_le.trans (s.card_nearList_le n₀)) (card_image_le.trans (s.card_nearList_le n₀))))

open Classical in
/-- Finite target nets covered by a near list at epoch `J`. No extra cardinality or
shared-window proof is needed, and rows absent at the finite cutoff may be omitted. -/
theorem image_le_budget_of_nearList (h : Law (s.config S col)) {G : ℕ → ℕ}
    (hg : CyclicBound (s.config S col) G) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hsmall : SmallSlots s (slotCost (s.config S col) G) δ) :
    ∀ᶠ J : ℕ in atTop, ∀ n₀, s.epoch n₀ = J →
      ∀ (A : Finset (ℕ × ℕ)) (top : ℕ) (N : Finset ℕ),
      (∀ u ∈ A, ∃ i j, (i,j) ∈ s.nearList n₀ ∧ (u = (i+1,j+1) ∨ u = (j+1,i+1))) →
      top ≤ 2 * s.Q (J+1) → (∀ n ∈ N, n < top) →
      ((N.image (code h A)).card : ℝ) ≤ budget s δ J := by
  filter_upwards [image_le_budget s S col h hg hδ hsmall] with J hnet n₀ he A top N hA ht hN
  exact hnet A top N (he ▸ rowSet_of_nearList s hA) (card_le_of_nearList s hA) ht (fun n hn ↦ (hN n hn).le)

end Erdos66.ProfileEntropy
