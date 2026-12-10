import Submission.ShadowHigh
import Submission.ShadowPrepareTrim

/-! Elementary consequences of the equivalent: an all-orders hereditary cap,
a lower exponent from the polarity highs, and near-extremizers of capped degree. -/
namespace Shadow713.Prepare
open SimpleGraph Filter Asymptotics Finset Support
open scoped Topology
noncomputable section

abbrev Law (a c : ℝ) := IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n J : ℝ))
    (fun n : ℕ ↦ c * (n:ℝ)^a)

abbrev ratio (a : ℝ) (n : ℕ) : ℝ := (extremalNumber n J : ℝ)/(n:ℝ)^a

theorem normalized {a c : ℝ} (h : Law a c) : Tendsto (ratio a) atTop (𝓝 c) := by
  obtain ⟨u,hu,he⟩ := h.exists_eq_mul
  apply (show Tendsto (fun n ↦ u n*c) atTop (𝓝 c) by simpa only [one_mul] using hu.mul_const c).congr'
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hn hn₀
  change (extremalNumber n J : ℝ) = u n * (c * (n:ℝ)^a) at hn
  rw [ratio,hn,← mul_assoc,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) a).ne']

theorem extremizer (n : ℕ) : ∃ G : SimpleGraph (Fin n), J.Free G ∧ mass G = 2*(extremalNumber n J : ℝ) := by
  classical
  have hJ : J ≠ ⊥ := by
    intro h
    have he : J.Adj (.inl 0) (.inr 0) := Or.inl rfl
    rw [h] at he; exact he.elim
  obtain ⟨G,_,hG⟩ := exists_isExtremal_free (V := Fin n) hJ
  exact ⟨G,hG.1, by rw [mass_edges,card_edgeFinset_of_isExtremal_free hG,Fintype.card_fin]⟩

theorem law_upper {a c : ℝ} (h : Law a c) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    2*(extremalNumber n J : ℝ) ≤ C*(n:ℝ)^a := by
  obtain ⟨B,hB,hb⟩ := (normalized h).bddAbove_range.exists_ge 1
  refine ⟨2*B,by linarith,fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · obtain ⟨G,_,he⟩ := extremizer 0
    rw [← he]; simp only [mass,Finset.univ_eq_empty,Finset.sum_empty]; positivity
  · have := (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) a)).mp (hb _ ⟨n,rfl⟩)
    linarith only [this]

private theorem high_ratio (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n : ℕ in atTop, 1/2-ε ≤ ratio (4/3) n :=
  ((high ε hε).and_eventually (eventually_gt_atTop (0:ℕ))).mono fun _ ⟨hn,hn₀⟩ ↦
    (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _)).mpr hn

theorem high_exponent {a c : ℝ} (h : Law a c) : 4/3 ≤ a := by
  by_contra! ha
  have hz : Tendsto (fun n : ℕ ↦ (n:ℝ)^(a-4/3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (ratio (4/3)) atTop (𝓝 0) := by
    have hh := (normalized h).mul hz; rw [mul_zero] at hh; apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.rpow_sub (Nat.cast_pos.mpr hn)]; exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) a).ne'
  linarith only [ge_of_tendsto_of_frequently ht (high_ratio (1/4) (by norm_num))]

theorem high_coefficient {c : ℝ} (h : Law (4/3) c) : 1/2 ≤ c := by
  by_contra! hc
  have hh := ge_of_tendsto_of_frequently (normalized h) (high_ratio ((1/2-c)/2) (by linarith))
  linarith

/-- Spanning witnesses of any degree-sum coefficient strictly below `2c`,
with max degree a fixed multiple of `n^(a-1)`. -/
theorem capped_witnesses {a c : ℝ} (h : Law a c) (b : ℝ) (hb : b < 2*c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), J.Free G ∧
      (∀ v, (deg G v : ℝ) ≤ D*(n:ℝ)^(a-1)) ∧ b*(n:ℝ)^a ≤ mass G := by
  obtain ⟨C,hC,hU⟩ := law_upper h
  let η := (2*c-b)/2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨D,hD,htrim⟩ := preliminary_trim (by linarith only [high_exponent h] : 1 < a) hC hU η hη
  refine ⟨D,hD,?_⟩
  have hlow := (normalized h).eventually_const_le (show (b+η)/2 < c by dsimp [η]; linarith)
  filter_upwards [htrim,hlow,eventually_gt_atTop (0:ℕ)] with n ht hl hn
  obtain ⟨G,hG,he⟩ := extremizer n
  obtain ⟨H,hHG,hcap,hcost⟩ := ht G hG
  refine ⟨H,free_sub hG hHG,hcap,?_⟩
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) a)).mp hl
  linarith only [he,hcost,hh]

end
end Shadow713.Prepare
