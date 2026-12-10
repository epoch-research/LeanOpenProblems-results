import Submission.E101.Process.CoreSlab

/-! # Measurable peeling in the actual finite incidence table

A step deletes *all* current rows of one incident name below threshold. The
trace charges each deletion to a different name; the row loss is at most the
threshold times the original name count. Choice is only on countable discrete
finite records. In particular we do not choose from an a.e. existence theorem.
-/
namespace E101.Process.Core
open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- A complete pruning trace on one and the same parent incidence table. -/
inductive Peels (E : Table) (d : ℝ) : Finset Cell → Finset Cell → Prop
  | done (S) (rich : ∀ i ∈ names E S, d ≤ ((hits E S i).card : ℝ)) : Peels E d S S
  | drop {S T i} (used : i ∈ names E S) (low : ((hits E S i).card : ℝ) < d)
      (rest : Peels E d (S \ hits E S i) T) : Peels E d S T

theorem exists_peels (E : Table) (d : ℝ) (S : Finset Cell) : ∃ T, Peels E d S T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ i ∈ names E S, d ≤ ((hits E S i).card : ℝ)
    · exact ⟨S,.done S h⟩
    · push Not at h
      obtain ⟨i,hi,low⟩ := h
      obtain ⟨p,hp,he⟩ := mem_names.mp hi
      obtain ⟨T,hT⟩ := ih _ (sdiff_ssubset (filter_subset _ _) ⟨p,mem_hits.mpr ⟨hp,he⟩⟩)
      exact ⟨T,.drop hi low hT⟩

def peel (E : Table) (d : ℝ) (S : Finset Cell) : Finset Cell := (exists_peels E d S).choose

theorem peel_trace (E : Table) (d : ℝ) (S : Finset Cell) : Peels E d S (peel E d S) :=
  (exists_peels E d S).choose_spec

private theorem names_drop {E : Table} {S : Finset Cell} {i : Flag} (hi : i ∈ names E S) :
    (names E (S \ hits E S i)).card < (names E S).card := by
  apply card_lt_card; apply ssubset_iff_subset_ne.mpr
  refine ⟨names_mono E sdiff_subset, fun eq => ?_⟩
  obtain ⟨p,hp,he⟩ := mem_names.mp (eq ▸ hi : i ∈ names E (S \ hits E S i))
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp; exact h₂ (mem_hits.mpr ⟨h₁,he⟩)

theorem Peels.bounds {E d S T} (h : Peels E d S T) (hd : 0 ≤ d) :
    T ⊆ S ∧ (∀ i ∈ names E T, d ≤ ((hits E T i).card : ℝ)) ∧
    (S.card : ℝ) ≤ T.card + d * (names E S).card := by
  induction h with
  | done S rich => exact ⟨Subset.rfl,rich,le_add_of_nonneg_right (by positivity)⟩
  | @drop S T i used low rest ih =>
    obtain ⟨hs,hr,hl⟩ := ih
    refine ⟨hs.trans sdiff_subset,hr,?_⟩
    have h₁ : ((S \ hits E S i).card : ℝ) + (hits E S i).card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _ : hits E S i ⊆ S)
    have h₂ : ((names E (S \ hits E S i)).card : ℝ) + 1 ≤ (names E S).card := by
      exact_mod_cast Nat.succ_le_of_lt (names_drop used)
    linarith [mul_le_mul_of_nonneg_left h₂ hd]

/-- The gate is tested *before* peeling, on all used parent lines meeting the
closed physical square (even without a witness in it). Infinite counts do
not pass by the `toReal ∞ = 0` convention. -/
def Pass (gap B θ : ℝ) (n : ℕ) (x : Code) : Prop :=
  Valid gap x ∧ 8 ≤ θ*n ∧ crossingCount n x < ∞ ∧ (crossingCount n x).toReal ≤ B*n

theorem measurableSet_pass (gap B θ : ℝ) (n : ℕ) : MeasurableSet {x | Pass gap B θ n x} :=
  (isClosed_valid gap).measurableSet.inter <| (MeasurableSet.const _).inter <|
    (measurableSet_lt (measurable_crossingCount n) measurable_const).inter
    (measurableSet_le (measurable_crossingCount n).ennreal_toReal measurable_const)

theorem Pass.crossing_le {gap B θ : ℝ} {n : ℕ} {x : Code} (h : Pass gap B θ n x) :
    crossingCount n x ≤ ENNReal.ofReal (B*n) :=
  (ENNReal.ofReal_toReal h.2.2.1.ne).symm.le.trans (ENNReal.ofReal_le_ofReal h.2.2.2)

def crop (gap B θ : ℝ) (n : ℕ) (x : Code) : Finset Cell :=
  if Pass gap B θ n x then peel (table n x) (θ*n) (liveRows n x) else ∅

theorem crop_of_fail {gap B θ : ℝ} {n : ℕ} {x : Code} (h : ¬Pass gap B θ n x) :
    crop gap B θ n x = ∅ := if_neg h

@[fun_prop] theorem measurable_crop (gap B θ : ℝ) (n : ℕ) : Measurable (crop gap B θ n) :=
  Measurable.ite (measurableSet_pass ..)
    ((measurable_of_countable (f := fun a : Table × Finset Cell => peel a.1 (θ*n) a.2)).comp
      ((measurable_table n).prodMk (measurable_liveRows n))) measurable_const

theorem crop_sub {gap B θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) (x : Code) : crop gap B θ n x ⊆ liveRows n x := by
  rw [crop]; split_ifs
  · exact ((peel_trace ..).bounds (mul_nonneg hθ n.cast_nonneg)).1
  · exact empty_subset _

theorem crop_rich {gap B θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) (x : Code) :
    ∀ i ∈ names (table n x) (crop gap B θ n x),
      θ*n ≤ ((hits (table n x) (crop gap B θ n x) i).card : ℝ) := by
  rw [crop]; split_ifs
  · exact ((peel_trace ..).bounds (mul_nonneg hθ n.cast_nonneg)).2.1
  · simp

theorem crop_name_bound {gap B θ : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ) (n : ℕ) (x : Code) :
    ((names (table n x) (crop gap B θ n x)).card : ℝ) ≤ B*n := by
  by_cases h : Pass gap B θ n x
  · apply (Nat.cast_le.mpr (card_le_card (names_mono _ (crop_sub hθ ..)))).trans
    apply le_trans _ h.2.2.2
    simpa only [ENNReal.toReal_natCast,whole] using ENNReal.toReal_mono h.2.2.1.ne (whole_le_crossingCount h.1.nameLaw)
  · rw [crop_of_fail h,names_empty,card_empty,Nat.cast_zero]; positivity

/-- Markov charging without conditioning the base: on an oversized sample even
throwing away every row costs at most `(4/B)*n` times its whole-name count. -/
theorem crop_charge {gap B θ : ℝ} (hB : 0 < B) (hθ : 0 ≤ θ) {n : ℕ} {x : Code}
    (hx : Valid gap x) (h8 : 8 ≤ θ*n) (hf : crossingCount n x < ∞) :
    ((liveRows n x).card : ℝ) ≤ (crop gap B θ n x).card + ((θ + 4/B)*n) * (crossingCount n x).toReal := by
  let m := (crossingCount n x).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hn : ((whole n x).card : ℝ) ≤ m := by
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hf.ne (whole_le_crossingCount hx.nameLaw)
  by_cases h : m ≤ B*n
  · have hp : Pass gap B θ n x := ⟨hx,h8,hf,h⟩
    rw [crop,if_pos hp]
    apply ((peel_trace (table n x) (θ*n) (liveRows n x)).bounds (mul_nonneg hθ n.cast_nonneg)).2.2.trans
    apply add_le_add_right
    calc θ*n*((whole n x).card : ℝ) ≤ θ*n*m := mul_le_mul_of_nonneg_left hn (by positivity)
         _ ≤ ((θ+4/B)*n)*m := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hs : ((liveRows n x).card : ℝ) ≤ 4*(n : ℝ)^2 := by
      calc _ ≤ ((square n).card : ℝ) := Nat.cast_le.mpr (card_filter_le ..)
           _ = _ := by rw [card_square]; push_cast; ring
    change _ ≤ _ + ((θ + 4/B)*n)*m
    have he : (4/B * (n : ℝ)) * (B*n) = 4*(n : ℝ)^2 := by field_simp
    have hm' := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ 4/B * (n : ℝ) by positivity)
    rw [he] at hm'
    nlinarith only [hs,hm',mul_nonneg (mul_nonneg hθ n.cast_nonneg) hm,
      Nat.cast_nonneg (α := ℝ) (crop gap B θ n x).card]

end
end E101.Process.Core
