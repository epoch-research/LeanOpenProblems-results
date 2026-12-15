import Submission.PSData

/-! # Simultaneous Gram representatives for a family of packet pairs -/
noncomputable section
namespace E773.GM
open Filter Finset

section
variable [Scale] {W : Weights} {S : ℕ → Finset Index} {X : ℕ → Index → Duo}

private theorem small_at_mild {t : ℕ → ℕ} {z : ℕ → ℂ} (ht : Mild (vn t))
    (hz : Tiny (vc z)) : ∀ᶠ i in U, ‖z i‖ * t i ≤ 1 :=
  vle.mp ((le_abs_self _).trans (hz.mul ht).lt_one.le)

/-- A member may be discarded only if it passes all tests, in both orders. -/
private def Discardable (W : Weights) (S : ℕ → Finset Index) (X : ℕ → Index → Duo)
    (i t : ℕ) (j : Index) : Prop :=
  ‖lattice (N i) (duo (N i) (X i j))‖ * t ≤ 1 ∧
  ∀ k ∈ S i,
    ‖bil (R i) (N i) (W i) (duo (N i) (X i j)) (duo (N i) (X i k))‖ * t ≤ 1 ∧
    ‖bil (R i) (N i) (W i) (duo (N i) (X i k)) (duo (N i) (X i j))‖ * t ≤ 1

private theorem inactive_discardable (hr : Resonance W) (hm : MeanRes)
    (hX : GoodFamily S X) {t : ℕ → ℕ} (ht : Mild (vn t)) {j : ℕ → Index}
    (hj : ∀ᶠ i in U, j i ∈ S i) (ha : ¬Active (fun i => X i (j i))) :
    ∀ᶠ i in U, Discardable W S X i (t i) (j i) := by
  unfold Discardable
  refine Eventually.and (small_at_mild ht ?_) (ev_all.mpr fun k => ev_imp.mpr fun hk => ?_)
  · by_contra h
    exact ha (hm _ (hX j hj) h).1
  · refine Eventually.and (small_at_mild ht ?_) (small_at_mild ht ?_)
    · by_contra h
      exact ha (hr _ _ (hX j hj) (hX k hk) h).1
    · by_contra h
      exact ha (hr _ _ (hX k hk) (hX j hj) h).2.1

/-- At any mild threshold there is one choice of representatives for all
members. Each sequence either has a mild model or can be replaced by zero. -/
private theorem family_models (hr : Resonance W) (hm : MeanRes) (hc : CanModel)
    (hX : GoodFamily S X) {t : ℕ → ℕ} (ht : Mild (vn t)) :
    ∃ V : ℕ → Index → Field2, ∀ j : ℕ → Index, (∀ᶠ i in U, j i ∈ S i) →
      Modeled (fun i => X i (j i)) (fun i => V i (j i)) ∨
      ∀ᶠ i in U, V i (j i) = 0 ∧ Discardable W S X i (t i) (j i) := by
  let P (i : ℕ) (j : Index) (n : ℕ) := ∃ v : Field2, j ∈ S i →
    Model (R i) (N i) n (X i j) v ∨ v = 0 ∧ Discardable W S X i (t i) j
  have hone : Mild (vn fun _ => 1) := by simp only [vn, Nat.cast_one]; exact mild_one
  have hp : ∀ j : ℕ → Index, ∃ n : ℕ → ℕ, Mild (vn n) ∧ ∀ᶠ i in U, P i (j i) (n i) := by
    intro j
    rcases ev_cases (fun i => j i ∈ S i) with hj|hj
    · by_cases ha : Active (fun i => X i (j i))
      · obtain ⟨V,K,hK,hV⟩ := hc _ (hX j hj) ha
        exact ⟨_,hK.ceil,hV.mono fun i hi => ⟨V i,fun _ => .inl (hi.mono (Nat.le_ceil _))⟩⟩
      · have hz := inactive_discardable hr hm hX ht hj ha
        exact ⟨_,hone,hz.mono fun _ hi => ⟨0,fun _ => .inr ⟨rfl,hi⟩⟩⟩
    · exact ⟨_,hone,hj.mono fun _ hi => ⟨0,fun h => (hi h).elim⟩⟩
  -- The uniform bound makes the finite choices valid along every sequence.
  obtain ⟨K,hK,h⟩ := uniform_forall hp
  have hchoice : ∀ᶠ i in U, ∃ V : Index → Field2, ∀ j ∈ S i,
      Model (R i) (N i) (K i) (X i j) (V j) ∨ V j = 0 ∧ Discardable W S X i (t i) j := by
    filter_upwards [h] with i hi
    unfold P at hi
    choose n hn v hv using hi
    exact ⟨v,fun j hj => (hv j hj).imp_left fun hx => hx.mono (Nat.cast_le.mpr (hn j))⟩
  obtain ⟨V,hV⟩ := ev_ex.mp hchoice
  refine ⟨V,fun j hj => ?_⟩
  have he := (hV.and hj).mono fun _ hi => hi.1 _ hi.2
  exact (ev_or.mp he).imp_left fun hv => ⟨_,hK,hv⟩

private def FamilyAccuracy (W : Weights) (S : ℕ → Finset Index) (X : ℕ → Index → Duo)
    (i t : ℕ) : Prop := ∃ V : Index → Field2,
  (∀ j ∈ S i, ‖lattice (N i) (duo (N i) (X i j)) - lattice (N i) (V j)‖ * t ≤ 1) ∧
  (∀ j ∈ S i, ∀ k ∈ S i,
    ‖bil (R i) (N i) (W i) (duo (N i) (X i j)) (duo (N i) (X i k)) -
      inn (N i) (V j) (V k)‖ * t ≤ 1)

/-- Simultaneous mean and pairing estimates with a prescribed mild accuracy. -/
private theorem family_accuracy (hr : Resonance W) (hm : MeanRes) (hc : CanModel)
    (hM : ModelMean) (hG : ModelGram W) (hX : GoodFamily S X) (t : ℕ → ℕ) (ht : Mild (vn t)) :
    ∀ᶠ i in U, FamilyAccuracy W S X i (t i) := by
  unfold FamilyAccuracy
  obtain ⟨V,hV⟩ := family_models hr hm hc hX ht
  refine ev_ex.mpr ⟨V, Eventually.and (ev_all.mpr fun j => ev_imp.mpr fun hj => ?_)
    (ev_all.mpr fun j => ev_imp.mpr fun hj => ev_all.mpr fun k => ev_imp.mpr fun hk => ?_)⟩
  · rcases hV j hj with hv|hz
    · exact small_at_mild ht (hM _ _ (hX j hj) hv)
    · filter_upwards [hz] with i hi
      simpa [hi.1, lattice] using hi.2.1
  · rcases hV j hj with hv|hz
    · rcases hV k hk with hu|hz
      · exact small_at_mild ht (hG _ _ _ _ (hX j hj) (hX k hk) hv hu)
      · filter_upwards [hz,hj] with i hi hj'
        simpa [hi.1, inn, lattice] using (hi.2.2 _ hj').2
    · filter_upwards [hz,hk] with i hi hk'
      simpa [hi.1, inn, lattice] using (hi.2.2 _ hk').1

private theorem close_of_accuracy {t : ℕ → ℕ} {x y : ℕ → ℂ} (ht : ¬Mild (vn t))
    (he : ∀ᶠ i in U, ‖x i - y i‖ * t i ≤ 1) : Close x y := by
  have hp := one_lt_of_not_mild ht
  rw [abs_of_nonneg (vn_nonneg t)] at hp
  apply (Tiny.of_big ht).mono (vc_nonneg _)
  rw [← one_div, le_div_iff₀ (zero_lt_one.trans hp)]
  exact vle.mpr he

end

/-- Overspill in the accuracy parameter yields a single family with tiny
errors, without requiring one mild cutoff to detect every non-tiny test. -/
theorem gramFamily [Scale] {W : Weights} (hr : Resonance W) (hm : MeanRes)
    (hc : CanModel) (hM : ModelMean) (hG : ModelGram W) : GramFamily W := by
  intro S X hX
  obtain ⟨t,ht,he⟩ := beyond_mild (family_accuracy hr hm hc hM hG hX)
  unfold FamilyAccuracy at he
  obtain ⟨V,hV⟩ := ev_ex.mp (he.mono fun _ hi => hi.2)
  refine ⟨V,fun j hj => close_of_accuracy ht ?_,fun j k hj hk => close_of_accuracy ht ?_⟩
  · exact (hV.and hj).mono fun _ hi => hi.1.1 _ hi.2
  · exact (hV.and (hj.and hk)).mono fun _ hi => hi.1.2 _ hi.2.1 _ hi.2.2

end E773.GM
