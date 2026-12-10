import Submission.E66RowNative
import Submission.E66RowSlow
import Submission.E66CohortUse

/-! # Collision rates at the original near sites of the cohort calendar

`tagStage` uses the first represented era of the dyad. The link count uses
its four-step shape lookahead, so it covers *both* epochs including a seam.
The local defect estimate does not require a frame, active-set hypothesis,
partner key, carry agreement, or disjointness of exceptions.
-/
noncomputable section
namespace E66RowTags
open E66Layout E66Cohort E66NearKey E66Time Finset Filter
open E66MixedBad (badWide repCost)

abbrev inBand (k x : ℕ) := nearStart k ≤ x ∧ x < 2^(k+1)

def tagStage {q : Requests} (F : Factory q) (k : ℕ) := F.tag (F.schedule.roundOf (F.time.era (nearStart k)))
def dim {q : Requests} (F : Factory q) (k : ℕ) := 2^(F.shape (tagStage F k+4))

theorem tagStage_atTop {q : Requests} (F : Factory q) : Tendsto (tagStage F) atTop atTop :=
  F.tag.grows.comp (F.round_sites.comp nearStart_tendsto)

private theorem pitches_of_two {P : SitePlan} {s t i : ℕ}
    (hl : P.tagMod s=2^i ∨ P.tagMod s=2*2^i) (hr : P.tagMod t=2^i ∨ P.tagMod t=2*2^i) : Pitches P s t := by
  have hp : 0<(2:ℕ)^i := pow_pos (by decide) _
  have he : (2:ℕ)^i ≤ 2*2^i := by omega
  rcases hl with hl|hl <;> rcases hr with hr|hr <;> constructor <;>
    simp [small,wide,hl,hr,min_eq_left he,max_eq_right he,min_eq_right he,max_eq_left he]

/-- A quantified physical near result. Both endpoints may choose their own
protected links; their field moduli and native pitches need not agree. -/
structure NearRate (P : SitePlan) (s t S D : ℕ) : Prop where
  pitches : Pitches P s t
  countL : (P.layout s).links.card ≤ D
  countR : (P.layout t).links.card ≤ D
  left : ∀ n, ((badWide P s t (wide P s t) n).card:ℝ)/wide P s t ≤ 480*(D:ℝ)/2^(S/4)
  right : ∀ n, ((badWide P t s (wide P s t) n).card:ℝ)/wide P s t ≤ 480*(D:ℝ)/2^(S/4)
  repsL : ∀ u∈(P.layout s).slots, repCost P u ≤ 1/(2:ℝ)^(S/4)
  repsR : ∀ u∈(P.layout t).slots, repCost P u ≤ 1/(2:ℝ)^(S/4)


section
variable {q : Requests} (F : Factory q) (z : Policy)
local notation "P" => F.physical z

private theorem round_between {u s : ℕ} (hs : u ≤ s ∧ s ≤ u+1) :
    F.schedule.roundOf u ≤ F.schedule.roundOf s ∧ F.schedule.roundOf s ≤ F.schedule.roundOf u+1 := by
  constructor
  · rw [F.round_eq,F.round_eq]; exact round_mono _ hs.1
  · apply le_trans _ (F.round_next u); rw [F.round_eq,F.round_eq]; exact round_mono _ hs.2

private theorem era_tag {u s : ℕ} (hs : u ≤ s ∧ s ≤ u+1) :
    let S := F.tag (F.schedule.roundOf u)
    (P).tagMod s=2^S ∨ (P).tagMod s=2*2^S := by
  obtain ⟨hlo,hhi⟩ := round_between F hs
  have lo := F.tag.mono hlo
  have hi := F.tag.within (show F.schedule.roundOf s ≤ F.schedule.roundOf u+4 by omega)
  change 2^(F.tag (F.schedule.roundOf s)) = _ ∨ 2^(F.tag (F.schedule.roundOf s)) = _
  change F.tag (F.schedule.roundOf u) ≤ F.tag (F.schedule.roundOf s) at lo
  change F.tag (F.schedule.roundOf s) ≤ F.tag (F.schedule.roundOf u)+1 at hi
  rcases (show F.tag (F.schedule.roundOf s) = F.tag (F.schedule.roundOf u) ∨
    F.tag (F.schedule.roundOf s) = F.tag (F.schedule.roundOf u)+1 by omega) with h|h
  · exact Or.inl (congrArg _ h)
  · exact Or.inr ((congrArg _ h).trans (pow_succ' ..))

private theorem era_count {u s : ℕ} (hs : u ≤ s ∧ s ≤ u+1) :
    ((P).layout s).links.card ≤ 2^(F.shape (F.tag (F.schedule.roundOf u)+4)) := by
  have h := (round_between F hs).2
  have hh := F.tag.within (show F.schedule.roundOf s+1 ≤ F.schedule.roundOf u+4 by omega)
  exact (F.schedule.layout_card s).2.trans (Nat.pow_le_pow_right (by decide) (F.shape.mono (hh.trans (by omega))))

/-- Integer cardinality with the actual per-width cohort allowances, before
passing to rates. `E` can be any subset of this endpoint's physical links. -/
theorem epoch_menu_card {u s t : ℕ} (hs : u ≤ s ∧ s ≤ u+1) (ht : u ≤ t ∧ t ≤ u+1)
    (n : ℕ) (E : Finset Link) (hE : E ⊆ ((P).layout s).links) :
    (rowTags P s t (wide P s t) n E).card ≤ ∑ e∈E, 48*allowance F e.bits := by
  have ls := round_between F hs
  have rt := round_between F ht
  apply card_rowTags (pitches_of_two (era_tag F z hs) (era_tag F z ht)) E (fun e ↦ allowance F e.bits)
  intro e he
  have seen := F.seen_link (hE he)
  exact native_cell F e (max_le (F.tag_le_pitch seen (Nat.le_succ _)) (F.tag_le_pitch seen (by omega))) (F.row_link (hE he))

/-- Two native protected-link menus, in the same left wide coordinate.
No epoch fitting/cost hypothesis, not even for the initial finite prefix. -/
theorem epoch_both_card {u s t : ℕ} (hs : u ≤ s ∧ s ≤ u+1) (ht : u ≤ t ∧ t ≤ u+1) (n : ℕ) :
    (bothTags P s t (wide P s t) n).card ≤ (∑ e∈protect P s, 48*allowance F e.bits) +
      ∑ e∈protect P t, 48*allowance F e.bits := by
  have l := epoch_menu_card F z hs ht n (protect P s) (fun _ he ↦ (mem_protect.mp he).1)
  have r := epoch_menu_card F z ht hs n (protect P t) (fun _ he ↦ (mem_protect.mp he).1)
  rw [rowTags_protect] at l r
  rw [show wide P t s=wide P s t from max_comm ..] at r
  exact (card_union_le ..).trans (Nat.add_le_add l (card_image_le.trans r))
end

section
variable (F : Factory {}) (z : Policy)
local notation "P" => F.physical z

/-- Finite arithmetic at any one- or two-epoch comparison (same order or
reversed). Natural cardinalities of the *literal* f118 set. -/
theorem epoch_bad_rate {u s t : ℕ} (hs : u ≤ s ∧ s ≤ u+1) (ht : u ≤ t ∧ t ≤ u+1) (n : ℕ) :
    let S := F.tag (F.schedule.roundOf u)
    let M := wide P s t
    ((badWide P s t M n).card : ℝ)/M ≤ 480*((protect P s).card : ℝ)/(2:ℝ)^(S/4) := by
  classical
  let M := wide P s t
  let S := F.tag (F.schedule.roundOf u)
  have hl := era_tag F z hs
  have hr := era_tag F z ht
  have p := pitches_of_two hl hr
  have hlower : 2^S ≤ (P).tagMod s := by
    rcases hl with h|h
    · exact h.ge
    · rw [h]; change 2^S ≤ 2*2^S; omega
  have hM : 2^S ≤ M := hlower.trans (le_max_left ..)
  let B (e : Link) := allowance F e.bits
  have H := epoch_menu_card F z hs ht n (protect P s) (fun _ he ↦ (mem_protect.mp he).1)
  change (badWide P s t M n).card ≤ ∑ e∈protect P s, 48*B e at H
  have H' : ∀ e∈protect P s, (B e : ℝ)/(M:ℝ) ≤ 10/(2:ℝ)^(S/4) := by
    intro e he; have hb := F.birthTag_le (F.seen_link (mem_protect.mp he).1)
    have ls := round_between F hs
    have hh := F.tag.within (show F.schedule.roundOf s ≤ F.schedule.roundOf u+4 by omega)
    exact allowance_ratio F (hb.trans hh) hM
  have hp : 0 < (M:ℝ) := by exact_mod_cast p.large_pos
  calc
    _ ≤ (∑ e∈protect P s, 48*(B e:ℝ))/M := by gcongr; exact_mod_cast H
    _ = ∑ e∈protect P s, 48*((B e:ℝ)/M) := by simp_rw [Finset.sum_div,mul_div_assoc]
    _ ≤ ∑ _e∈protect P s, (48:ℝ)*(10/2^(S/4)) := sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (H' e he) (by norm_num)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; dsimp only [S]; ring

private theorem rep_rate {u s : ℕ} (hs : u ≤ s ∧ s ≤ u+1)
    (sized : ∀ e∈((P).layout s).links, (F.spec e.bits).H ≤ 2^e.bits / (F.guard e.bits * F.prime e.bits)) :
    ∀ v∈((P).layout s).slots, repCost P v ≤ 1/(2:ℝ)^(F.tag (F.schedule.roundOf u)/4) := by
  let S := F.tag (F.schedule.roundOf u)
  have link (e : Link) (he : e∈((P).layout s).links) :
      F.guard e.bits * F.prime e.bits * 2^(S/4) ≤ 2^e.bits := by
    have hb := F.lookahead (F.seen_link he) ((round_between F hs).1.trans (Nat.le_succ _))
    have h : S/4 ≤ 2^(F.birthTag e.bits) := by dsimp only [S]; have := Nat.lt_two_pow_self (n:=F.birthTag e.bits); omega
    have hH : (2:ℕ)^(S/4) ≤ (F.spec e.bits).H := (Nat.pow_le_pow_right (by decide) h).trans (le_max_right ..)
    have hh : 0 < F.guard e.bits := (F.spec e.bits).h_pos
    have hp := (F.primeFact e.bits).out.pos
    simpa only [Nat.mul_comm (2^(S/4))] using (Nat.le_div_iff_mul_le (Nat.mul_pos hh hp)).mp (hH.trans (sized e he))
  intro v hv
  have H : (P).guard v.bits*(P).prime v.bits*2^(S/4) ≤ v.radix := by
    rcases mem_union.mp hv with hv|hv <;> obtain ⟨e,he,rfl⟩ := mem_image.mp hv <;> exact link e he
  apply (div_le_div_iff₀ (by exact_mod_cast v.radix_pos) (by positivity)).mpr
  rw [one_mul]; exact_mod_cast H

theorem near_rates : ∀ᶠ k : ℕ in atTop, ∀ x y, inBand k x → inBand k y →
    NearRate P ((P).era x) ((P).era y) (tagStage F k) (dim F k) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (F.sized_sites z)
  filter_upwards [F.near_dyads z,nearStart_tendsto.eventually_ge_atTop N] with k hk hN' x y hx hy
  let u := (P).era (nearStart k)
  have hm a (ha : inBand k a) : u≤(P).era a ∧ (P).era a≤u+1 := by
    have H := (hk a ha.1 ha.2).1; dsimp [u]; omega
  have bound a b (ha : inBand k a) (hb : inBand k b) (n : ℕ) := epoch_bad_rate F z (hm a ha) (hm b hb) n
  have counts a (ha : inBand k a) : ((P).layout ((P).era a)).links.card ≤ dim F k := era_count F z (hm a ha)
  have left a b (ha : inBand k a) (hb : inBand k b) (n : ℕ) :
      ((badWide P ((P).era a) ((P).era b) (wide P ((P).era a) ((P).era b)) n).card : ℝ)/wide P ((P).era a) ((P).era b) ≤
        480*(dim F k : ℝ)/(2:ℝ)^(tagStage F k/4) := by
    apply (bound a b ha hb n).trans
    have hcount : (protect P ((P).era a)).card ≤ dim F k := (card_filter_le ..).trans (counts a ha)
    apply div_le_div_of_nonneg_right _ (show (0:ℝ) ≤ 2^(tagStage F k/4) by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by norm_num)
  have reps a (ha : inBand k a) := rep_rate F z (hm a ha) (fun e he ↦ (hN a (hN'.trans ha.1) e he).1)
  refine ⟨pitches_of_two (era_tag F z (hm x hx)) (era_tag F z (hm y hy)),counts x hx,counts y hy,
    left x y hx hy,?_,reps x hx,reps y hy⟩
  intro n; simpa only [wide,max_comm ((P).tagMod ((P).era y))] using left y x hy hx n
end
end E66RowTags
