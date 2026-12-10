import Submission.ShadowMomentRotation

/-! Second moment for lists with two light turns. All constants are absolute
(for the fixed tester). There is no regularity or minimum-degree assumption. -/

namespace Shadow713.Moment
open Finset SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def cut : ℝ := max (starCut (1/100)) (32768 * 10^15)
def coeff : ℝ := 14 * 64^3 * 10^15

theorem cut_big : (32768 * 10^15 : ℝ) ≤ cut := le_max_right ..
theorem cut_pos : 0 < cut := lt_of_lt_of_le (by norm_num) cut_big

theorem clear_large (hG : J.Free G) (p z : V) (hc : cut < cap G p z) :
    1/2 ≤ edgeProb (fun e f : Entry G p z ↦ Clear G p z e.val f.val) := by
  have hcpos := cut_pos.trans hc
  have : Nonempty (Entry G p z) := Fintype.card_pos_iff.mp (by rw [← card_entry] at hcpos; exact_mod_cast hcpos)
  have hl : starCut (1/100) < (Fintype.card (Entry G p z) : ℝ) := by rw [card_entry]; exact (le_max_left ..).trans_lt hc
  have hr := star_sparse hG p (fun e : Entry G p z ↦ e.val.1) (fun e ↦ (ent e).1.1.symm) (root_fibre p z) (1/100) (by norm_num) hl
  have hm := star_sparse hG z (fun e : Entry G p z ↦ e.val.2) (fun e ↦ (ent e).1.2.2.1) (mid_fibre p z) (1/100) (by norm_num) hl
  have cross (a b : Bool) : edgeProb (fun e f : Entry G p z ↦ coord a e = coord b f) ≤ 1/100 := by
    rw [edgeProb_eq]; refine (avg_mono (fun f ↦ coord_bound p z a (coord b f))).trans ((avg_const _).le.trans ?_)
    rw [div_le_div_iff₀ hcpos (by norm_num)]; have := cut_big.trans hc.le; linarith
  let E := Entry G p z
  let P (ef : E × E) := Clear G p z ef.1.val ef.2.val
  let bad : Fin 4 → E × E → Prop := ![fun ef ↦ ¬ Light G ef.1.val.1 ef.2.val.1, fun ef ↦ ¬ Light G ef.1.val.2 ef.2.val.2,
    fun ef ↦ coord true ef.1 = coord false ef.2,fun ef ↦ coord false ef.1 = coord true ef.2]
  have hnot := prob_union_bound (P := fun ef ↦ ¬P ef) univ bad (by
    intro ⟨e,f⟩ h
    by_cases h₁ : Light G e.val.1 f.val.1
    · by_cases h₂ : Light G e.val.2 f.val.2
      · by_cases h₃ : e.val.2 = f.val.1
        · exact ⟨2,mem_univ _,h₃⟩
        · by_cases h₄ : e.val.1 = f.val.2
          · exact ⟨3,mem_univ _,h₄⟩
          · exact (h (clear_of_entries e f h₁ h₂ h₃ (Ne.symm h₄))).elim
      · exact ⟨1,mem_univ _,h₂⟩
    · exact ⟨0,mem_univ _,h₁⟩)
  have hb : ∑ i, prob (bad i) ≤ ∑ _ : Fin 4, (1/100:ℝ) := by
    apply sum_le_sum; intro i _; fin_cases i <;> first | exact hr | exact hm | apply cross
  have hbad := hnot.trans hb; norm_num at hbad
  have hcom := prob_compl P
  change _ ≤ prob P; linarith

def paid (G : SimpleGraph V) (p z : V) := ∑ U ∈ triples G p, charge G p z U

theorem paid_eq (p z : V) : paid G p z = (hits G p z).card / cap G p z := by
  unfold paid charge; rw [← sum_filter]; simp only [sum_const,nsmul_eq_mul,hits]; ring

theorem paid_nn (p z : V) : 0 ≤ paid G p z := sum_nonneg fun _ _ ↦ charge_nonneg ..

theorem paid_total (p : V) : ∑ z, paid G p z ≤ 256 * (deg G p : ℝ)^3 := by
  unfold paid; rw [sum_comm]; refine (sum_le_sum fun U _ ↦ charge_total (G := G) p U).trans_eq ?_
  simp [triples_card,mul_comm]

private theorem dense_scalar {c h b : ℝ} (hc : 32768*10^15 < c) (hb : 1/10 ≤ b)
    (ht : b^15 ≤ 256*(64/c) + 7*h*(64/c)^3) : c^2 ≤ coeff * (h / c) := by
  have hc' : 0 < c := by linarith
  have h1 := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10) hb 15).trans ht
  have hx : 256 * (64 / c) ≤ 1 / (2 * 10^15) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hc' (by norm_num)]; linarith
  have hy : 1 / (2 * 10^15 : ℝ) ≤ 7*h*(64/c)^3 := by linarith only [h1,hx]
  calc c^2 = (2 * 10^15) * ((1/(2 * 10^15)) * c^2) := by ring
       _ ≤ (2 * 10^15) * ((7*h*(64/c)^3) * c^2) := by gcongr
       _ = _ := by unfold coeff; field_simp; ring

private theorem clean_local (hG : J.Free G) (p z : V) :
    cap G p z ^2 ≤ 2 * massAt (Hex G) (p,z) + cut^2 := by
  by_cases hc : cut < cap G p z
  · rw [clear_mass]; have h := mul_le_mul_of_nonneg_left (clear_large hG p z hc) (sq_nonneg (cap G p z)); dsimp; linarith [sq_nonneg cut]
  · have h : cap G p z ^2 ≤ cut^2 := pow_le_pow_left₀ (cap_nonneg ..) (le_of_not_gt hc) _
    have hnn : 0 ≤ massAt (Hex G) (p,z) := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ bit_nonneg _
    linarith

private theorem compat_local (hG : J.Free G) (p z : V) : massAt (MaxHex G) (p,z) ≤
    (1/10) * cap G p z ^2 + cut^2 + coeff * paid G p z := by
  rw [compat_mass]; dsimp only
  have hp : edgeProb (Rel G p z) ≤ 1 := by
    rw [edgeProb,prob_eq]; exact div_le_one_of_le₀ (by exact_mod_cast (card_filter_le ..).trans_eq (card_univ)) (by positivity)
  have hsq := sq_nonneg (cap G p z)
  have h1 : cap G p z ^2 * edgeProb (Rel G p z) ≤ cap G p z^2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hsq
  have hnn := mul_nonneg (show 0 ≤ coeff by unfold coeff; positivity) (paid_nn (G := G) p z)
  by_cases hc : cut < cap G p z
  · by_cases hd : 1/10 ≤ edgeProb (Rel G p z)
    · have h := dense_scalar (cut_big.trans_lt hc) hd (template_bound hG p z (cut_pos.trans hc))
      rw [← paid_eq] at h; linarith [sq_nonneg cut]
    · have h := mul_le_mul_of_nonneg_left (le_of_not_ge hd) hsq; linarith [sq_nonneg cut]
  · have h := pow_le_pow_left₀ (cap_nonneg p z) (le_of_not_gt hc) 2; linarith

/-- One fixed constant, independent of the sort sizes and degree sequence. -/
def momentConstant : ℝ := 20 * cut^2 + 16 * coeff * 256

theorem momentConstant_pos : 0 < momentConstant := by unfold momentConstant coeff; positivity

/-- One orientation, allowing any pole set closed under moving two edges. -/
theorem clean_moment_closed (hG : J.Free G) (S : Finset V) (hS : Closed G S) :
    ∑ p ∈ S, ∑ z, cap G p z^2 ≤ momentConstant *
      ((Fintype.card V : ℝ)^2 + ∑ p ∈ S, (deg G p : ℝ)^3) := by
  have h1 := sum_le_sum (s := S) (fun p _ ↦ sum_le_sum (s := univ) (fun z _ ↦ clean_local hG p z))
  have h2 := rotation S hS
  have h3 := sum_le_sum (s := S) (fun p _ ↦ sum_le_sum (s := univ) (fun z _ ↦ compat_local hG p z))
  have h4 := sum_le_sum (s := S) (fun p _ ↦ paid_total (G := G) p)
  simp only [sum_add_distrib, ← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h1 h3 h4
  have h5 : (S.card : ℝ) * (Fintype.card V * cut^2) ≤ (Fintype.card V : ℝ)^2 * cut^2 := by
    rw [sq (Fintype.card V : ℝ),mul_assoc]; gcongr; exact_mod_cast S.card_le_univ
  have hn : 0 ≤ ∑ p ∈ S, (deg G p : ℝ)^3 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ coeff by unfold coeff; positivity)
  unfold momentConstant
  linarith only [h1,h2,h3,h5,h6,mul_nonneg (sq_nonneg cut) hn,
    mul_nonneg (sq_nonneg (Fintype.card V : ℝ)) (sq_nonneg cut),
    mul_nonneg (sq_nonneg (Fintype.card V : ℝ)) (show 0 ≤ coeff by unfold coeff; positivity),
    mul_nonneg (show 0 ≤ coeff by unfold coeff; positivity) hn]

/-- Both orientations together. In fact excluding collisions across the two
parities made the all-vertices statement valid even without a bipartition. -/
theorem clean_moment (hG : J.Free G) : ∑ p, ∑ z, cap G p z^2 ≤ momentConstant *
    ((Fintype.card V : ℝ)^2 + ∑ p, (deg G p : ℝ)^3) := clean_moment_closed hG univ (by intro _ _ _ _ _ _; exact mem_univ _)

/-- A specified bipartition side, with the degree sum on that side alone.
The reversed orientation follows by applying the same theorem to `hb.symm`. -/
theorem clean_moment_side {S T : Finset V} (hG : J.Free G) (hb : G.IsBipartiteWith S T) :
    ∑ p ∈ S, ∑ z ∈ T, cap G p z^2 ≤ momentConstant *
      ((Fintype.card V : ℝ)^2 + ∑ p ∈ S, (deg G p : ℝ)^3) := by
  refine (sum_le_sum fun p _ ↦ sum_le_univ_sum_of_nonneg fun z ↦ sq_nonneg (cap G p z)).trans ?_
  exact clean_moment_closed hG S (by intro x y z hx hxy hyz; exact hb.symm.mem_of_mem_adj (hb.mem_of_mem_adj hx hxy) hyz)

/-- Natural-number count defined by filtering `Shadow713.paths3` itself. -/
def clean3 (G : SimpleGraph V) (M : ℕ) (p z : V) : ℕ := ((paths3 G p z).filter
  (fun e ↦ (common G p e.2).card < M ∧ (common G z e.1).card < M)).card

theorem clean3_eq (p z : V) : (clean3 G 64 p z : ℝ) = cap G p z := by
  unfold clean3 cap; congr 2; ext ⟨i,j⟩; simp only [mem_filter,paths3,mem_univ,true_and,cleanList,Clean,Light]
  constructor
  · rintro ⟨h,h₁,h₂⟩; exact ⟨h,⟨h.2.2.2.2.1,h₁⟩,⟨Ne.symm h.2.2.2.2.2,h₂⟩⟩
  · rintro ⟨h,⟨_,h₁⟩,_,h₂⟩; exact ⟨h,h₁,h₂⟩

theorem clean3_le_cap {M : ℕ} (hM : M ≤ 64) (p z : V) : (clean3 G M p z : ℝ) ≤ cap G p z := by
  rw [← clean3_eq]; apply Nat.cast_le.mpr; apply card_le_card
  intro e h; obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hm,h₁.trans_le hM,h₂.trans_le hM⟩

/-- Integer version, valid in particular for the pole graph's cutoff
`2 + 46 = 48`. The same constant works for smaller light cutoffs. -/
theorem clean3_moment_side {M : ℕ} (hM : M ≤ 64) {S T : Finset V} (hG : J.Free G)
    (hb : G.IsBipartiteWith S T) : ∑ p ∈ S, ∑ z ∈ T, clean3 G M p z ^ 2 ≤
      ⌈momentConstant⌉₊ * ((Fintype.card V)^2 + ∑ p ∈ S, deg G p ^ 3) := by
  have h := calc
    ∑ p ∈ S, ∑ z ∈ T, (clean3 G M p z : ℝ)^2 ≤ ∑ p ∈ S, ∑ z ∈ T, cap G p z ^ 2 := by
      gcongr with p _ z _; exact clean3_le_cap hM p z
    _ ≤ _ := clean_moment_side hG hb
    _ ≤ (⌈momentConstant⌉₊ : ℝ) * ((Fintype.card V : ℝ)^2 + ∑ p ∈ S, (deg G p : ℝ)^3) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast h

/-- One host-independent natural constant for both orientations. -/
theorem exists_clean3_moment : ∃ C : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W), J.Free H →
    ∀ (S T : Finset W), H.IsBipartiteWith S T → ∀ M ≤ 64,
    (∑ p ∈ S, ∑ z ∈ T, clean3 H M p z^2 ≤ C*((Fintype.card W)^2+∑ p ∈ S, deg H p^3)) ∧
    (∑ p ∈ T, ∑ z ∈ S, clean3 H M p z^2 ≤ C*((Fintype.card W)^2+∑ p ∈ T, deg H p^3)) :=
  ⟨_,fun _ h _ _ hb _ hM ↦ ⟨clean3_moment_side hM h hb,clean3_moment_side hM h hb.symm⟩⟩

end
end Shadow713.Moment
