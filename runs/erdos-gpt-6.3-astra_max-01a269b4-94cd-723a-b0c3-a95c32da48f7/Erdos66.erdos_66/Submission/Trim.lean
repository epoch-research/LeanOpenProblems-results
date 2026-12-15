import Submission.Sweep
import Submission.Resampling
import Submission.Medium
import Submission.Hashes

/-! # Trimming the multiplicities: translations followed by hashes -/
namespace Erdos66.Book
open Finset Real Filter
noncomputable section

/-- The earlier block, target and two boundary coordinates tested in `Scarce`. -/
private def trimTests (B : Book) (q : Params) (b : ℕ) : Finset (ℕ × ℤ × ℤ × ℕ) :=
  ((neighborhood q b).filter (· < b)) ×ˢ targets b ×ˢ Ico (0:ℤ) (B.P b : ℤ) ×ˢ range (B.C b)

private lemma mem_trimTests {B : Book} {q : Params} {a b l : ℕ} {n r : ℤ} :
    (a, n, r, l) ∈ B.trimTests q b ↔ a ∈ neighborhood q b ∧ a < b ∧
      n ∈ targets b ∧ r ∈ Ico (0:ℤ) (B.P b : ℤ) ∧ l ∈ range (B.C b) := by
  simp only [trimTests, mem_product, mem_filter, and_assoc]

/-- For hashing we can afford to test every active digit, not just common ones. -/
private lemma trim_counts (q : Params) : ∀ᶠ b : ℕ in atTop, ∀ B : Book, B.Valid q b →
    ((B.trimTests q b).card : ℝ) ≤ exp (5*b) ∧
    ((B.trimTests q b ×ˢ B.active b).card : ℝ) ≤ exp (6*b) := by
  classical
  have he : Tendsto (fun b : ℕ ↦ exp b) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [targets_le, he.eventually_ge_atTop q.L] with b ht hL
  intro B hv
  have w := hv b (q.refl b)
  have ha : (((neighborhood q b).filter (· < b)).card : ℝ) ≤ exp b := by
    unfold neighborhood
    refine (Nat.cast_le.mpr ((card_filter_le _ _).trans (card_filter_le _ _))).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_one_le_exp _
  have hm : ((B.trimTests q b).card : ℝ) ≤ exp (5*b) := by
    simp only [trimTests, card_product, Int.card_Ico, sub_zero, Int.toNat_natCast,
      card_range, Nat.cast_mul]
    have hpc := mul_le_mul w.period_size w.low_size (Nat.cast_nonneg _) (exp_pos _).le
    refine (mul_le_mul ha (mul_le_mul ht hpc (by positivity) (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    exact le_of_eq (by ring)
  have hi : ((B.active b).card : ℝ) ≤ exp b := (Nat.cast_le.mpr w.length).trans hL
  refine ⟨hm, ?_⟩
  rw [card_product, Nat.cast_mul]
  refine (mul_le_mul hm hi (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  exact le_of_eq (by ring)

/-- A fixed moment order suffices for all the translation tests. When resampling
block `b`, the candidates are frozen because they only test eligibility at `a < b`. -/
private lemma scarce_tail (q : Params) : ∀ᶠ b : ℕ in atTop, ∀ B : Book, B.Valid q b →
    ∀ μ : Law Table, μ.Indep (B.nodes b) B.shifts →
      μ.prob (fun τ ↦ ¬B.Scarce τ q b) ≤ 1/(b:ℝ)^3 := by
  have hr : 0 < q.γ/8 := div_pos q.hg (by norm_num)
  obtain ⟨t, ht⟩ := exists_nat_ge (12 / (q.γ/8))
  have htγ : 12 ≤ t * (q.γ/8) := (div_le_iff₀ hr).mp ht
  have hA : 0 ≤ mediumCost q t := by unfold mediumCost; positivity
  have he : Tendsto (fun b : ℕ ↦ exp (q.γ/8*b)) atTop atTop :=
    tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop)
  filter_upwards [trim_counts q, exp_error (by norm_num : (5:ℝ) < 12),
    he.eventually_ge_atTop (2*t), he.eventually_ge_atTop (2*mediumCost q t)]
    with b hcount herr hsmall hcost
  have hH : 2*t ≤ exp (q.γ*b/4) := by
    refine hsmall.trans (exp_le_exp.mpr ?_)
    linarith only [mul_nonneg q.hg.le (Nat.cast_nonneg (α := ℝ) b)]
  have hdecay : 2*mediumCost q t ≤ exp (-(q.γ/8*b)) * exp (q.γ*b/4) := by
    rw [← exp_add, show -(q.γ/8*b) + q.γ*b/4 = q.γ/8*b by ring]
    exact hcost
  intro B hv μ hμ
  let Q : (ℕ × ℤ × ℤ × ℕ) → Table → Prop := fun ⟨a, n, r, l⟩ τ ↦
    exp (q.γ*b/4) ≤ ((B.survivors τ b (B.candidates τ a b n r l)).card : ℝ)
  refine (μ.union_bound _ Q (hcount B hv).1 (exp_pos _).le ?_ ?_).trans herr
  · intro τ h
    unfold Scarce at h
    push Not at h
    obtain ⟨a, ha, hab, n, hn, r, hr, l, hl, hbad⟩ := h
    exact ⟨(a, n, r, l), mem_trimTests.mpr ⟨ha, hab, hn, hr, hl⟩, hbad.le⟩
  · rintro ⟨a, n, r, l⟩ hx
    obtain ⟨ha, hab, _⟩ := mem_trimTests.mp hx
    have w := hv a (mem_neighborhood.mp ha)
    refine hμ.resample_bound _ _ ?_
    intro σ ν hν
    refine (ν.prob_mono ?_).trans
      (tree_decay hν (medium_step w hab σ n r l t) hA (exp_pos _) hH htγ hdecay)
    rintro τ ⟨heq, hbad⟩
    have hfix : B.candidates τ a b n r l = B.candidates σ a b n r l := by
      ext y
      simp only [candidates, mem_filter, earlier_eligible hab heq]
    rw [← hfix]
    exact hbad

/-- Once the translations give scarcity, the same hash bound applies to every
survivor set. Separation at all common digits then gives the multiplicity bound. -/
theorem trim_laws : TrimLaws := by
  intro q
  obtain ⟨k, hk⟩ := hash_tail q
  refine ⟨k, ?_⟩
  filter_upwards [scarce_tail q, trim_counts q, exp_error (by norm_num : (6:ℝ) < 12)]
    with b hscarce hcount herr
  intro B hv
  refine ⟨hscarce B hv, ?_⟩
  intro τ hs ν hν
  let Q : (ℕ × ℤ × ℤ × ℕ) × ℕ → Table → Prop := fun ⟨⟨a, n, r, l⟩, i⟩ u ↦
    ¬B.Separated u b i k (B.survivors τ b (B.candidates τ a b n r l))
  refine (ν.union_bound _ Q (hcount B hv).2 (exp_pos _).le ?_ ?_).trans herr
  · intro u hu
    by_contra h
    refine hu (thin_of_split hv ?_)
    intro a ha hab n hn r hr l hl i hi
    have hi' : i ∈ B.active b := Ico_subset_Ico_right (hv a (mem_neighborhood.mp ha)).upper hi
    by_contra hbad
    exact h ⟨((a, n, r, l), i),
      mem_product.mpr ⟨mem_trimTests.mpr ⟨ha, hab, hn, hr, hl⟩, hi'⟩, hbad⟩
  · rintro ⟨⟨a, n, r, l⟩, i⟩ hx
    obtain ⟨hx, hi⟩ := mem_product.mp hx
    obtain ⟨ha, hab, hn, hr, hl⟩ := mem_trimTests.mp hx
    exact hk b B hv i hi _ (hs a ha hab n hn r hr l hl) ν hν

end
end Erdos66.Book
