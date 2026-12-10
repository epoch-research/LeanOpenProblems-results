import Submission.TorusBits
import Submission.TorusLaw

/-! # Avoidance by weighted deletion of table keys

An event is tested as soon as all its keys are present. To add one key `i`, charge
an unsuccessful extension to an incident event and delete all keys of that event.
Disjoint restrictions make the cost a product even for biased bits.
-/

namespace Torus138

open Finset

variable {I E : Type*} [DecidableEq I]

/-- The events that are fully visible on `U` and use `i`. -/
private def activeAt (ev : Finset E) (S : E → Finset I) (U : Finset I) (i : I) : Finset E :=
  (ev.filter fun a => i ∈ S a).filter fun a => S a ⊆ U

private theorem mem_activeAt {ev : Finset E} {S : E → Finset I} {U : Finset I} {i : I} {a : E} :
    a ∈ activeAt ev S U i ↔ a ∈ ev ∧ i ∈ S a ∧ S a ⊆ U := by
  simp only [activeAt, mem_filter, and_assoc]

/-- The local constraints of `ev` that are visible on `U`, tested on the marks `r`. -/
private def goodOn (ev : Finset E) (S : E → Finset I) (bad : E → Finset I → Prop)
    (U r : Finset I) : Prop := ∀ a ∈ ev, S a ⊆ U → ¬ bad a (r ∩ S a)

private theorem goodOn_restrict {ev : Finset E} {S : E → Finset I} {bad : E → Finset I → Prop}
    {U r : Finset I} : goodOn ev S bad U (r ∩ U) ↔ goodOn ev S bad U r := by
  unfold goodOn
  constructor <;> intro h a ha hs <;>
    simpa only [inter_assoc, inter_eq_right.mpr hs] using h a ha hs

/-- If an extension fails, one newly visible bad event explains the failure, and
the part of the table off its support still satisfies all visible constraints. -/
private theorem extension_cover {ev : Finset E} {S : E → Finset I} {bad : E → Finset I → Prop}
    {U r : Finset I} {i : I} (h : goodOn ev S bad (U.erase i) (r ∩ U.erase i)) :
    goodOn ev S bad U r ∨ ∃ a ∈ activeAt ev S U i,
      bad a (r ∩ S a) ∧ goodOn ev S bad (U \ S a) (r ∩ (U \ S a)) := by
  classical
  by_cases hgood : goodOn ev S bad U r
  · exact Or.inl hgood
  unfold goodOn at hgood
  push Not at hgood
  obtain ⟨a, ha, haU, hbad⟩ := hgood
  have hh := goodOn_restrict.mp h
  have hia : i ∈ S a := by
    by_contra hn
    exact hh a ha (subset_erase.mpr ⟨haU, hn⟩) hbad
  refine Or.inr ⟨a, mem_activeAt.mpr ⟨ha, hia, haU⟩, hbad, goodOn_restrict.mpr ?_⟩
  intro b hb hsub
  exact hh b hb (hsub.trans (subset_erase.mpr ⟨sdiff_subset, notMem_sdiff_of_mem_right hia⟩))

/-- Probability of satisfying all events fully supported in `U`. -/
private noncomputable def goodMass (p : ℝ) (ev : Finset E) (S : E → Finset I)
    (bad : E → Finset I → Prop) (U : Finset I) : ℝ := bitProb p U (goodOn ev S bad U)

/-- Weighted deletion: on the ambient table `U`, the event-local failure and the
constraints off its support depend on disjoint sets of keys. -/
private theorem weighted_delete (ev : Finset E) (S : E → Finset I) (bad : E → Finset I → Prop)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (U : Finset I) (i : I) :
    goodMass p ev S bad (U.erase i) ≤ goodMass p ev S bad U +
      ∑ a ∈ activeAt ev S U i, bitProb p (S a) (bad a) * goodMass p ev S bad (U \ S a) := by
  classical
  let F (a : E) (r : Finset I) :=
    bad a (r ∩ S a) ∧ goodOn ev S bad (U \ S a) (r ∩ (U \ S a))
  calc
    goodMass p ev S bad (U.erase i) =
        bitProb p U (fun r => goodOn ev S bad (U.erase i) (r ∩ U.erase i)) :=
      (bitProb_restrict p (erase_subset ..) _).symm
    _ ≤ bitProb p U (fun r => goodOn ev S bad U r ∨ ∃ a ∈ activeAt ev S U i, F a r) :=
      bitProb_mono hp hp' fun _ _ h => extension_cover h
    _ ≤ goodMass p ev S bad U + bitProb p U (fun r => ∃ a ∈ activeAt ev S U i, F a r) :=
      bitProb_union_le hp hp' U _ _
    _ ≤ goodMass p ev S bad U + ∑ a ∈ activeAt ev S U i, bitProb p U (F a) := by
      apply add_le_add le_rfl
      apply bitProb_biUnion_le <;> assumption
    _ = _ := by
      congr 1
      exact sum_congr rfl fun a ha => bitProb_inter_restrict p (mem_activeAt.mp ha).2.2 _ _

private noncomputable def retention (k : ℕ) : ℝ := 1 - 1 / (2 * (k : ℝ))

private theorem retention_pos {k : ℕ} (hk : 2 ≤ k) : 0 < retention k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [retention, sub_pos, div_lt_iff₀ (by linarith : 0 < 2 * (k : ℝ))]
  linarith

/-- Bernoulli's inequality pays for any deletion of at most `k` keys. -/
private theorem half_le_retention_pow {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ k) :
    (1 / 2 : ℝ) ≤ retention k ^ n := by
  have hK : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr := retention_pos hk
  apply le_trans _ (one_add_mul_sub_le_pow (by linarith : -1 ≤ retention k) n)
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast hn
  unfold retention
  field_simp
  linarith

/-- Abstract induction for the good mass `Z`.  The strengthened conclusion for
nested sets lets an inductive step delete all the other keys of an incident event. -/
private theorem deletion_growth (ev : Finset E) (S : E → Finset I) (w : E → ℝ)
    (Z : Finset I → ℝ) {k : ℕ} (hk : 2 ≤ k) (hZ : ∀ U, 0 ≤ Z U) (hw : ∀ a ∈ ev, 0 ≤ w a)
    (hsize : ∀ a ∈ ev, (S a).card ≤ k)
    (hsum : ∀ i : I, ∑ a ∈ ev.filter (fun a => i ∈ S a), w a ≤ 1 / (4 * (k : ℝ)))
    (hdel : ∀ (U : Finset I) (i : I), i ∈ U →
      Z (U.erase i) ≤ Z U + ∑ a ∈ activeAt ev S U i, w a * Z (U \ S a))
    (U T : Finset I) (hT : T ⊆ U) : retention k ^ (U.card - T.card) * Z T ≤ Z U := by
  induction U using Finset.strongInductionOn generalizing T with
  | _ U ih =>
    by_cases heq : T = U
    · simp [heq]
    obtain ⟨i, hi, hT'⟩ :=
      ssubset_iff_exists_subset_erase.mp (Finset.ssubset_iff_subset_ne.mpr ⟨hT, heq⟩)
    have hcharge (a : E) (ha : a ∈ activeAt ev S U i) : Z (U \ S a) ≤ 2 * Z (U.erase i) := by
      obtain ⟨ha', hia, haU⟩ := mem_activeAt.mp ha
      have hsub : U \ S a ⊆ U.erase i :=
        subset_erase.mpr ⟨sdiff_subset, notMem_sdiff_of_mem_right hia⟩
      have hlen : (U.erase i).card - (U \ S a).card ≤ k := by
        rw [card_erase_of_mem hi, card_sdiff_of_subset haU]
        have := hsize a ha'
        omega
      have hIH := ih _ (erase_ssubset hi) _ hsub
      have hhalf := mul_le_mul_of_nonneg_right (half_le_retention_pow hk hlen) (hZ (U \ S a))
      linarith only [hIH, hhalf]
    have hbudget : ∑ a ∈ activeAt ev S U i, w a ≤ 1 / (4 * (k : ℝ)) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun a ha _ => hw a (mem_filter.mp ha).1)).trans (hsum i)
    have hcost : (∑ a ∈ activeAt ev S U i, w a * Z (U \ S a)) ≤
        (1 - retention k) * Z (U.erase i) := calc
      _ ≤ ∑ a ∈ activeAt ev S U i, w a * (2 * Z (U.erase i)) :=
        sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_left (hcharge a ha) (hw a (mem_activeAt.mp ha).1)
      _ = (∑ a ∈ activeAt ev S U i, w a) * (2 * Z (U.erase i)) := (sum_mul ..).symm
      _ ≤ (1 / (4 * (k : ℝ))) * (2 * Z (U.erase i)) :=
        mul_le_mul_of_nonneg_right hbudget (mul_nonneg (by norm_num) (hZ _))
      _ = _ := by unfold retention; ring
    have hstep : retention k * Z (U.erase i) ≤ Z U := by linarith only [hdel U i hi, hcost]
    have hlen : U.card - T.card = ((U.erase i).card - T.card) + 1 := by
      have := card_erase_add_one hi
      have := card_le_card hT'
      omega
    calc
      retention k ^ (U.card - T.card) * Z T =
          retention k * (retention k ^ ((U.erase i).card - T.card) * Z T) := by
        rw [hlen, pow_succ]; ring
      _ ≤ retention k * Z (U.erase i) :=
        mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hi) _ hT') (retention_pos hk).le
      _ ≤ Z U := hstep

/-- A per-key probability budget guarantees a simultaneous avoiding assignment on
the union of the event supports. The keys and the event index type need not be finite. -/
theorem exists_avoid_bits (ev : Finset E) (S : E → Finset I) (bad : E → Finset I → Prop)
    {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hne : ∀ a ∈ ev, (S a).Nonempty) (hsize : ∀ a ∈ ev, (S a).card ≤ k)
    (hsum : ∀ i : I, ∑ a ∈ ev.filter (fun a => i ∈ S a), bitProb p (S a) (bad a) ≤
      1 / (4 * (k : ℝ))) : ∃ r : Finset I, ∀ a ∈ ev, ¬ bad a (r ∩ S a) := by
  classical
  let V := ev.biUnion S
  have hmass0 : goodMass p ev S bad ∅ = 1 := by
    have htrue : goodOn ev S bad ∅ = fun _ => True := by
      funext r
      apply propext
      exact iff_true_intro fun a ha hsub => (not_nonempty_empty ((hne a ha).mono hsub)).elim
    rw [goodMass, htrue, bitProb_true]
  have h := deletion_growth ev S (fun a => bitProb p (S a) (bad a)) (goodMass p ev S bad) hk
    (fun U => bitProb_nonneg hp hp' U _) (fun a _ => bitProb_nonneg hp hp' (S a) _) hsize hsum
    (fun U i _ => weighted_delete ev S bad hp hp' U i) V ∅ (empty_subset _)
  rw [hmass0, mul_one] at h
  have hpos := (pow_pos (retention_pos hk) _).trans_le h
  by_contra hno
  have hbad (r : Finset I) : ¬goodOn ev S bad V r := fun hr =>
    hno ⟨r, fun a ha => hr a ha (subset_biUnion_of_mem S ha)⟩
  simp [goodMass, bitProb, hbad] at hpos

end Torus138
