import Submission.EG.LedgerDegree
import Submission.EG.LedgerPowers

/-! # Bounds on the two inputs to the resilient router -/
namespace EG.Ledger

structure Budget (N : ℕ) (D : Finset Task) : Prop where
  calls_le : (calls D : ℝ) ≤ pw N 1570
  width_le : ∀ t ∈ D, (t.req.length : ℝ) ≤ pw N 720
  load_le : ∀ x, (load D x : ℝ) ≤ pw N 860
  avoid_le : ∀ t ∈ D, ∀ a ∈ t.req, (a.avoid.card : ℝ) ≤ pw N 800

variable {N : ℕ} {D : Finset Task} {S : Finset Key} {p : Paths} {U : Finset ℕ}

private theorem mass_le {L : ℝ} (hl : ∀ j ∈ S, ((p j).length : ℝ) ≤ L) :
    ((∑ j ∈ S, (inner j (p j)).card : ℕ) : ℝ) ≤ S.card * L := by
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ S, L := Finset.sum_le_sum fun j hj => (Nat.cast_le.mpr (card_inner j (p j))).trans (hl j hj)
    _ = _ := by simp

/-- Total internal traffic is at most `pw N 1570 * pw N 70`; a saturated
vertex accounts for at least `pw N 865` of it. -/
theorem sat_le (hm : Margins N) (hb : Budget N D) (hS : S ⊆ jobs D)
    (hl : ∀ j ∈ S, ((p j).length : ℝ) ≤ pw N 70) :
    ((saturated U (cap N) S p).card : ℝ) ≤ pw N 775 := by
  let T := saturated U (cap N) S p
  have hcard : (S.card : ℝ) ≤ pw N 1570 := (Nat.cast_le.mpr ((Finset.card_le_card hS).trans_eq (card_jobs D))).trans hb.calls_le
  have hs : (T.card : ℝ) * (cap N : ℝ) ≤ ((∑ j ∈ S, (inner j (p j)).card : ℕ) : ℝ) := by
    exact_mod_cast sat_weight U (cap N) S p
  apply le_of_mul_le_mul_right _ hm.pos
  calc
    (T.card : ℝ) * pw N 865 ≤ (T.card : ℝ) * (cap N : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
    _ ≤ _ := hs.trans (mass_le hl)
    _ ≤ pw N 1570 * pw N 70 := mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hm.one_le_length)
    _ = _ := hm.traffic

/-- The old interiors of a *single* task cost only width times path length. -/
theorem old_le (hm : Margins N) (hb : Budget N D) {t : Task} (ht : t ∈ D)
    (hl : ∀ j ∈ S, ((p j).length : ℝ) ≤ pw N 70) : ((old S p t).card : ℝ) ≤ pw N 790 := by
  have hf : ((fiber S t).card : ℝ) ≤ pw N 720 := (Nat.cast_le.mpr (card_fiber S t)).trans (hb.width_le t ht)
  calc
    ((old S p t).card : ℝ) ≤ ((∑ j ∈ fiber S t, (inner j (p j)).card : ℕ) : ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
    _ ≤ (fiber S t).card * pw N 70 := mass_le fun j hj => hl j (Finset.mem_filter.mp hj).1
    _ ≤ pw N 720 * pw N 70 := mul_le_mul_of_nonneg_right hf (zero_le_one.trans hm.one_le_length)
    _ = _ := hm.local_size

noncomputable def forbidden (N : ℕ) (U : Finset ℕ) (S : Finset Key) (p : Paths) (j : Key) : Finset ℕ :=
  (ask j).avoid ∪ saturated U (cap N) S p ∪ ends j.1 ∪ old S p j.1

theorem mem_forbidden {j : Key} {x : ℕ} : x ∈ forbidden N U S p j ↔
    x ∈ (ask j).avoid ∨ x ∈ saturated U (cap N) S p ∨ x ∈ ends j.1 ∨ x ∈ old S p j.1 := by
  simp only [forbidden, Finset.mem_union, or_assoc]

private theorem card_union_cast_le (A B : Finset ℕ) : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + B.card := by
  exact_mod_cast Finset.card_union_le A B

theorem forbidden_lt (hm : Margins N) (hb : Budget N D) (hS : S ⊆ jobs D) (j : Key) (hj : j ∈ jobs D)
    (hl : ∀ k ∈ S, ((p k).length : ℝ) ≤ pw N 70) :
    ((forbidden N U S p j).card : ℝ) < (N : ℝ)^(91/100 : ℝ) := by
  let A := (ask j).avoid
  let T := saturated U (cap N) S p
  let B := ends j.1
  let L := old S p j.1
  have ht := mem_jobs.mp hj
  have ha := hb.avoid_le j.1 ht (ask j) (j.1.req.get_mem j.2)
  have he : (B.card : ℝ) ≤ 2 * (j.1.req.length : ℝ) := by exact_mod_cast card_ends j.1
  change ((A ∪ T ∪ B ∪ L).card : ℝ) < _
  have hs : (T.card : ℝ) ≤ pw N 775 := sat_le hm hb hS hl
  have ho : (L.card : ℝ) ≤ pw N 790 := old_le hm hb ht hl
  change (A.card : ℝ) ≤ _ at ha
  linarith only [card_union_cast_le A T, card_union_cast_le (A ∪ T) B, card_union_cast_le (A ∪ T ∪ B) L,
    ha, he, hb.width_le j.1 ht, hs, ho, hm.forbid]

theorem spent_degree_lt (hm : Margins N) (hb : Budget N D) (hS : S ⊆ jobs D)
    (hn : ∀ j ∈ S, (p j).Nodup) (hc : ∀ x ∈ U, uses S p x ≤ cap N) (x : ℕ) (hx : x ∈ U) :
    ((adjIn (spent S p) x U).card : ℝ) < (N : ℝ)^(90/100 : ℝ) := by
  have hd : ((adjIn (spent S p) x U).card : ℝ) ≤ 2 * ((uses S p x : ℝ) + (hits S x : ℝ)) := by
    exact_mod_cast spent_degree U S p hn x
  have hl := (Nat.cast_le.mpr (hits_le_load hS x)).trans (hb.load_le x)
  have hcap : (uses S p x : ℝ) ≤ (cap N : ℝ) := Nat.cast_le.mpr (hc x hx)
  linarith only [hd, hcap, hl, hm.degree]

end EG.Ledger
