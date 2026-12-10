import Submission.E66RowPhysical
import Submission.E66RowFactory
import Submission.E66MixedSites

/-! # Two-ended bad-wide and clip budgets on the actual near dyads

The f118 maximum-period grid may pick either endpoint. The collision cost
uses a union bound on links and sixteen poses *only on the link being tested*.
The guard-tie cost uses that endpoint's actual native repeat floor. Neither
requires `Covers` or an oracle for the bad set. The optional f118 multiplier
is charged to the same, stronger, preselected inner clock.
-/
noncomputable section
namespace E66RowTags
open E66Layout E66Cohort E66NearKey E66MixedBad Finset Filter
variable {P : SitePlan} {s t S D : ℕ}

theorem NearRate.both (h : NearRate P s t S D) (n : ℕ) :
    ((bothTags P s t (wide P s t) n).card:ℝ)/wide P s t ≤ 960*(D:ℝ)/2^(S/4) := by
  let M := wide P s t
  have hc : (bothTags P s t M n).card ≤ (badWide P s t M n).card + (badWide P t s M n).card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  have hh : ((bothTags P s t M n).card:ℝ)/(M:ℝ) ≤ ((badWide P s t M n).card+(badWide P t s M n).card:ℕ)/(M:ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg M)
  push_cast at hh; rw [add_div] at hh
  calc
    _ ≤ _ := hh.trans (add_le_add (h.left n) (h.right n))
    _ = _ := by ring

theorem NearRate.true (h : NearRate P s t S D) (n : ℕ) (span : Finset ℕ) :
    ((trueTags P s t (wide P s t) n span).card:ℝ)/wide P s t ≤ 960*(D:ℝ)/2^(S/4) := by
  apply le_trans _ (h.both n)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (trueTags_sub h.pitches.large_pos h.pitches.divides.2.2.1 h.pitches.divides.2.2.2 span)

private theorem unread_cost {L : Layout} (h : (P.layout s).links.card ≤ D)
    (rep : ∀ u∈(P.layout s).slots, repCost P u ≤ 1/(2:ℝ)^(S/4)) :
    ∑ u∈unread P L s, repCost P u ≤ 2*(D:ℝ)/2^(S/4) := by
  classical
  have sub : unread P L s ⊆ (P.layout s).slots := fun _ hu ↦ (mem_filter.mp hu).2.1
  have hc : (unread P L s).card ≤ 2*D := (card_le_card sub).trans <| (card_union_le ..).trans <|
    (Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h)).trans_eq (two_mul D).symm
  calc
    _ ≤ ∑ _u∈unread P L s, 1/(2:ℝ)^(S/4) := sum_le_sum fun u hu ↦ rep u (sub hu)
    _ = (unread P L s).card / (2:ℝ)^(S/4) := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- Actual flags: not just a collision-cardinality estimate. The first term is
for the source, `2` for the partner is f118's reflected macro-block menu. -/
theorem NearRate.costs (h : NearRate P s t S D) (L : Layout) (n : ℕ) :
    let M := wide P s t
    (clipFlags P L s t M n).cost P M + 2*(clipFlags P L t s M n).cost P M ≤ rowBadRate D S := by
  simp only [clipFlags_cost,rowBadRate]
  have hl := add_le_add (h.left n) (unread_cost (L:=L) h.countL h.repsL)
  have hr := add_le_add (h.right n) (unread_cost (L:=L) h.countR h.repsR)
  have hi : (0:ℝ) ≤ D/(2:ℝ)^(S/4) := by positivity
  simp only [mul_div_assoc] at hl hr ⊢
  linarith

def rowTol (F : Factory {}) (k : ℕ) : ℝ := 128^(dim F k) * rowBadRate (dim F k) (tagStage F k)

theorem near_clip_budget (F : Factory {}) (z : Policy) : ∀ᶠ k : ℕ in atTop, ∀ x y,
    inBand k x → inBand k y → ∀ n, let P := F.physical z; let s := P.era x; let t := P.era y
    let L := grid P s t; let M := wide P s t
    overhead L * ((clipFlags P L s t M n).cost P M+2*(clipFlags P L t s M n).cost P M) ≤ rowTol F k := by
  filter_upwards [near_rates F z] with k hk x y hx hy n
  let P := F.physical z; let s := P.era x; let t := P.era y
  have H := hk x y hx hy
  have hc : (grid P s t).links.card ≤ dim F k := by unfold grid; split; exacts [H.countR,H.countL]
  have htol : 0 ≤ rowBadRate (dim F k) (tagStage F k) := by unfold rowBadRate; positivity
  exact (mul_le_mul_of_nonneg_left (H.costs _ n) (by unfold overhead; positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤128) hc) htol)

/-- Diagonal scalar inequality for the *same* factory at every target in a
dyad. This pays the entire max-grid overhead in addition to `2^(A*d)`. -/
theorem tuned_tol (inner : ℕ → ℕ) (outer : Charge {}) (A : ℕ) (K : ℝ) :
    let F := tuned inner outer
    ∀ᶠ k : ℕ in atTop, (2:ℝ)^(A*dim F k) * rowTol F k ≤ Real.exp (-K*(32:ℝ)^(dim F k)) := by
  let F := tuned inner outer
  have paid : ∀ᶠ s : ℕ in atTop, innerNeed (F.shape (s+4)) ≤ s := by
    filter_upwards [tuned_inner inner outer] with s hs; exact (Nat.le_add_right ..).trans (hs _ le_rfl)
  filter_upwards [(tagStage_atTop F).eventually (eventually_rate F.shape paid (A+7) K)] with k hk
  change (2:ℝ)^((A+7)*dim F k)*rowBadRate (dim F k) (tagStage F k) ≤ _ at hk
  change (2:ℝ)^(A*dim F k)*(128^(dim F k)*rowBadRate (dim F k) (tagStage F k)) ≤ _
  rwa [add_mul,pow_add,pow_mul (2:ℝ) 7 (dim F k),show (2:ℝ)^7=128 by norm_num,mul_assoc] at hk

/-- The requested inequality on the bare rate, before multiplying by the
maximum-period grid overhead. The same fixed `F` works for all `A,K`. -/
theorem tuned_rate (inner : ℕ → ℕ) (outer : Charge {}) (A : ℕ) (K : ℝ) :
    let F := tuned inner outer
    ∀ᶠ k : ℕ in atTop, (2:ℝ)^(A*dim F k) * rowBadRate (dim F k) (tagStage F k) ≤
      Real.exp (-K*(32:ℝ)^(dim F k)) := by
  let F := tuned inner outer
  filter_upwards [tuned_tol inner outer A K] with k h
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by unfold rowBadRate; positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ)≤128))) (by positivity)

/-- Direct handoff on the tuned physical plan, with the two price-free
cardinality terms and the full oriented flag loss. No cardinal or slow-clock
hypotheses appear in this statement. The span may itself depend on all data. -/
theorem tuned_near (inner : ℕ → ℕ) (outer : Charge {}) (z : Policy) (A : ℕ) (K : ℝ) :
    let F := tuned inner outer; let P := F.physical z
    ∀ᶠ k : ℕ in atTop, ∀ x y, inBand k x → inBand k y → ∀ n,
      let s := P.era x; let t := P.era y; let M := wide P s t; let L := grid P s t
      let d := dim F k; let δ := Real.exp (-K*(32:ℝ)^d)
      (2:ℝ)^(A*d)*(((bothTags P s t M n).card:ℝ)/M) ≤ δ ∧
      (∀ span, (2:ℝ)^(A*d)*(((trueTags P s t M n span).card:ℝ)/M) ≤ δ) ∧
      (2:ℝ)^(A*d)*(overhead L*((clipFlags P L s t M n).cost P M+2*(clipFlags P L t s M n).cost P M)) ≤ δ := by
  let F := tuned inner outer
  filter_upwards [tuned_tol inner outer A K,near_clip_budget F z,near_rates F z] with k hδ hc hr x y hx hy n
  let d := dim F k; let S := tagStage F k
  have H := hr x y hx hy
  have hb : 960*(d:ℝ)/(2:ℝ)^(S/4) ≤ rowTol F k := calc
    _ ≤ rowBadRate d S := by unfold rowBadRate; gcongr; norm_num
    _ ≤ _ := le_mul_of_one_le_left (by unfold rowBadRate; positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 128))
  have trans {v : ℝ} (h : v≤rowTol F k) := (mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2^(A*d) by positivity)).trans hδ
  exact ⟨trans ((H.both n).trans hb),fun span ↦ trans ((H.true n span).trans hb),trans (hc x y hx hy n)⟩
end E66RowTags
