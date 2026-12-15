import Submission.CoreThresholdBasic
import Submission.CoreThresholdScale

/-!
# Core and attachment-threshold selection

Starting at `d/4`, lower the core threshold only while the set of outside vertices
with many neighbors in the core is too large. Each such step multiplies the core
order by at least `growthFactor`. The initial edge density bounds the number of
steps, so the stopped core and its attachment threshold still have large degrees.
-/

namespace Erdos184.CoreThreshold

open Finset SimpleGraph CutDense DFS

universe u
variable {V : Type u} {G : SimpleGraph V} {U : Finset V}

/-- The core at a given index of the density sequence. -/
noncomputable def coreAt (G : SimpleGraph V) (U : Finset V) (c₀ : ℝ) (i : ℕ) : Finset V :=
  core G U (scale c₀ i * (U.card : ℝ))

/-- Outside vertices attached to the current core at the next threshold. -/
noncomputable def heavyAt (G : SimpleGraph V) (U : Finset V) (c₀ : ℝ) (i : ℕ) : Finset V :=
  heavy G U (coreAt G U c₀ i) (attachment (U.card : ℝ) (scale c₀ i))

lemma coreAt_union_heavyAt_subset [DecidableEq V] {c₀ : ℝ} (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (i : ℕ) : coreAt G U c₀ i ∪ heavyAt G U c₀ i ⊆ coreAt G U c₀ (i + 1) := by
  have hs := nextScale_le (scale_pos hc i).le ((scale_le_initial hc hc' i).trans hc')
  exact core_union_heavy_subset (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg U.card))

lemma coreAt_mono {c₀ : ℝ} (hc : 0 < c₀) (hc' : c₀ ≤ 1) : Monotone (coreAt G U c₀) := by
  classical
  exact monotone_nat_of_le_succ fun i ↦ Finset.subset_union_left.trans
    (coreAt_union_heavyAt_subset hc hc' i)

/-- The first index with a small attachment set exists. Before it, each step has grown
by at least `growthFactor`, yielding the displayed lower bound on its core order. -/
theorem exists_first_small_heavy (G : SimpleGraph V) (U : Finset V) {c₀ : ℝ}
    (hc : 0 < c₀) (hc' : c₀ ≤ 1) (h₀ : (coreAt G U c₀ 0).Nonempty) :
    ∃ i, (heavyAt G U c₀ i).card ≤ growthFactor * (coreAt G U c₀ i).card ∧
      (∀ k < i, growthFactor * (coreAt G U c₀ k).card < (heavyAt G U c₀ k).card) ∧
      growthFactor ^ i * (coreAt G U c₀ 0).card ≤ (coreAt G U c₀ i).card := by
  classical
  let C := coreAt G U c₀
  let S := heavyAt G U c₀
  let P (i : ℕ) := (S i).card ≤ growthFactor * (C i).card
  have hgrow (i : ℕ) (h : ∀ k < i, ¬ P k) :
      growthFactor ^ i * (C 0).card ≤ (C i).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hpre := ih (fun k hk ↦ h k (hk.trans (Nat.lt_succ_self _)))
      have hbad : growthFactor * (C i).card ≤ (S i).card :=
        (lt_of_not_ge (h i (Nat.lt_succ_self i))).le
      have hdis : Disjoint (C i) (S i) := disjoint_heavy _ _ _ _
      have hsub : (C i ∪ S i).card ≤ (C (i + 1)).card :=
        Finset.card_le_card (coreAt_union_heavyAt_subset hc hc' i)
      rw [Finset.card_union_of_disjoint hdis] at hsub
      rw [pow_succ', mul_assoc]
      exact (Nat.mul_le_mul_left _ hpre).trans (hbad.trans ((Nat.le_add_left _ _).trans hsub))
  have hP : ∃ i, P i := by
    by_contra! h
    have hs := hgrow U.card (fun k _ ↦ h k)
    have hCU : (C U.card).card ≤ U.card := Finset.card_le_card (isCore_core G U _).subset
    have htwo : 2 ≤ growthFactor := by norm_num [growthFactor]
    have hpow : 2 ^ U.card ≤ growthFactor ^ U.card := Nat.pow_le_pow_left htwo _
    have hN : 1 ≤ (C 0).card := Finset.card_pos.mpr h₀
    have hmul : growthFactor ^ U.card ≤ growthFactor ^ U.card * (C 0).card := by
      simpa only [mul_one] using Nat.mul_le_mul_left (growthFactor ^ U.card) hN
    exact (not_le_of_gt Nat.lt_two_pow_self) (hpow.trans (hmul.trans (hs.trans hCU)))
  let i := Nat.find hP
  have hbefore (k : ℕ) (hk : k < i) : ¬ P k := Nat.find_min hP hk
  exact ⟨i, Nat.find_spec hP, fun k hk ↦ lt_of_not_ge (hbefore k hk), hgrow i hbefore⟩

/-- The initial square-root bound and the upper bound on the order give `q / |C₀| ≤ √6 f`. -/
lemma order_div_card_initial_core_le (hG : On G U) {d f : ℝ} (hd : 0 < d) (hf : 0 ≤ f)
    (hq : 0 < (U.card : ℝ)) (hu : (U.card : ℝ) ≤ 3 * d * f ^ 2)
    (he : d * (U.card : ℝ) / 2 ≤ edgeCount G) :
    (U.card : ℝ) / (core G U (d / 4)).card ≤ Real.sqrt 6 * f := by
  let q : ℝ := U.card
  let m : ℝ := (core G U (d / 4)).card
  have hm := sqrt_le_card_core hG hd.le he
  change Real.sqrt (d * q / 2) ≤ m at hm
  have hm0 : 0 < m := (Real.sqrt_pos.2 (by positivity)).trans_le hm
  have hmsq := (Real.sqrt_le_iff.mp hm).2
  apply (div_le_iff₀ hm0).mpr
  apply (sq_le_sq₀ hq.le (by positivity)).mp
  calc
    q ^ 2 = q * q := sq q
    _ ≤ q * (3 * d * f ^ 2) := mul_le_mul_of_nonneg_left hu hq.le
    _ = (d * q / 2) * (6 * f ^ 2) := by ring
    _ ≤ m ^ 2 * (6 * f ^ 2) := mul_le_mul_of_nonneg_right hmsq (by positivity)
    _ = (Real.sqrt 6 * f * m) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring

/-- Data at the selected threshold. The density estimate here is stronger than
`q^(-1/2000) ≤ c`: the latter is already true at the *next* scale. -/
structure Selection (G : SimpleGraph V) (U : Finset V) (d : ℝ)
    (C S : Finset V) (c : ℝ) : Prop where
  scale_lower_strong : (U.card : ℝ) ^ (-(1 / 200000) : ℝ) ≤ c
  scale_upper : c ≤ 1 / 4
  threshold_le : c * (U.card : ℝ) ≤ d / 4
  attachment_lower : (U.card : ℝ) ^ (1999 / 2000 : ℝ) ≤ attachment (U.card : ℝ) c
  isCore : IsCore G U (c * (U.card : ℝ)) C
  core_nonempty : C.Nonempty
  core_card : Real.sqrt (d * (U.card : ℝ) / 2) ≤ C.card
  heavy_eq : S = heavy G U C (attachment (U.card : ℝ) c)
  heavy_card : S.card ≤ growthFactor * C.card
  outside_edges_le : (edgeCount (G \ restrict G C) : ℝ) ≤
    c * (U.card : ℝ) * ((U.card : ℝ) - C.card)

variable {C S : Finset V} {d c : ℝ}

lemma Selection.one_le_order (h : Selection G U d C S c) : 1 ≤ (U.card : ℝ) := by
  have hne := h.core_nonempty.mono h.isCore.subset
  exact_mod_cast Finset.card_pos.mpr hne

lemma Selection.scale_lower (h : Selection G U d C S c) :
    (U.card : ℝ) ^ (-(1 / 2000) : ℝ) ≤ c :=
  (Real.rpow_le_rpow_of_exponent_le h.one_le_order (by norm_num)).trans h.scale_lower_strong

lemma Selection.scale_pos (h : Selection G U d C S c) : 0 < c :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le h.one_le_order) _).trans_le h.scale_lower_strong

lemma Selection.mem_heavy_iff (h : Selection G U d C S c) {v : V} :
    v ∈ S ↔ v ∈ U ∧ v ∉ C ∧ attachment (U.card : ℝ) c ≤ (degreeIn G C v : ℝ) := by
  rw [h.heavy_eq, mem_heavy]

lemma Selection.disjoint (h : Selection G U d C S c) : Disjoint C S := by
  rw [h.heavy_eq]
  exact disjoint_heavy _ _ _ _

lemma Selection.threshold_le_card (h : Selection G U d C S c) :
    c * (U.card : ℝ) ≤ C.card := by
  obtain ⟨v, hv⟩ := h.core_nonempty
  exact (h.isCore.minDegree v hv).trans (by exact_mod_cast degreeIn_le_card G C v)

/-- Core selection at all sufficiently large dyadic levels, on an arbitrary finite support.
The constants and the exponent `1999/2000` do not depend on the ambient vertex type. -/
theorem exists_selection :
    ∃ J : ℕ, ∀ j ≥ J, ∀ {V : Type u} (G : SimpleGraph V) (U : Finset V), On G U →
      (2 : ℝ) ^ j + 1 ≤ (U.card : ℝ) →
      (U.card : ℝ) ≤ 3 * (2 : ℝ) ^ j * orderFactor j ^ 2 →
      (2 : ℝ) ^ j * (U.card : ℝ) / 2 ≤ edgeCount G →
      ∃ C S c, Selection G U ((2 : ℝ) ^ j) C S c := by
  classical
  obtain ⟨J, hJ⟩ := exists_eventual_scale_lower (show 0 < (1 / 2000 : ℝ) by norm_num)
  refine ⟨J, fun j hj V G U hG hqlo hqu he ↦ ?_⟩
  let q : ℝ := U.card
  let d : ℝ := (2 : ℝ) ^ j
  let c₀ := initialScale j q
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : d ≤ q := by linarith only [hqlo]
  have hq0 : 0 < q := hd.trans_le hq
  have hc₀ : 0 < c₀ := initialScale_pos j hq0
  have hc₀q : c₀ * q = d / 4 := initialScale_mul j hq0
  have hc₀quarter : c₀ ≤ 1 / 4 := initialScale_le_quarter hq
  have hc₀1 := hc₀quarter.trans (show (1 / 4 : ℝ) ≤ 1 by norm_num)
  have hC₀ : coreAt G U c₀ 0 = core G U (d / 4) := by
    simp only [coreAt, scale_zero]
    rw [hc₀q]
  have hsize := sqrt_le_card_core hG hd.le he
  rw [← hC₀] at hsize
  have hsizepos : 0 < ((coreAt G U c₀ 0).card : ℝ) :=
    (Real.sqrt_pos.2 (show 0 < d * q / 2 by positivity)).trans_le hsize
  have hne : (coreAt G U c₀ 0).Nonempty := Finset.card_pos.mp (by exact_mod_cast hsizepos)
  obtain ⟨i, hsmall, _, hgrow⟩ := exists_first_small_heavy G U hc₀ hc₀1 hne
  let C := coreAt G U c₀ i
  let S := heavyAt G U c₀ i
  let c := scale c₀ i
  have hC : IsCore G U (c * q) C := isCore_core G U _
  have hf : 0 ≤ orderFactor j := by unfold orderFactor; positivity
  have hratio := order_div_card_initial_core_le hG hd hf hq0 hqu he
  rw [← hC₀] at hratio
  have hig : (growthFactor : ℝ) ^ i * (coreAt G U c₀ 0).card ≤ q := by
    change (growthFactor : ℝ) ^ i * (coreAt G U c₀ 0).card ≤ (U.card : ℝ)
    exact_mod_cast hgrow.trans (Finset.card_le_card hC.subset)
  have hibound := ((le_div_iff₀ hsizepos).mpr hig).trans hratio
  have hnext : q ^ (-(1 / 2000) : ℝ) ≤ nextScale c := hJ j hj hq hqu hibound
  have hc : 0 < c := scale_pos hc₀ i
  have hcstrong : q ^ (-(1 / 200000) : ℝ) ≤ c := by
    apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) hc.le
    rw [← Real.rpow_mul_natCast hq0.le, show (-(1 / 200000) : ℝ) * (100 : ℕ) =
      -(1 / 2000 : ℝ) by norm_num]
    apply hnext.trans
    unfold nextScale decayDivisor
    exact div_le_self (by positivity) (by norm_num)
  have heta : q ^ (1999 / 2000 : ℝ) ≤ attachment q c := by
    rw [show (1999 / 2000 : ℝ) = -(1 / 2000) + 1 by norm_num, Real.rpow_add hq0,
      Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hnext hq0.le
  have hmono : coreAt G U c₀ 0 ⊆ C := coreAt_mono hc₀ hc₀1 (Nat.zero_le i)
  have hci := scale_le_initial hc₀ hc₀1 i
  exact ⟨C, S, c, hcstrong, hci.trans hc₀quarter,
    (mul_le_mul_of_nonneg_right hci hq0.le).trans_eq hc₀q, heta, hC, hne.mono hmono,
    hsize.trans (by exact_mod_cast Finset.card_le_card hmono), rfl, hsmall, hC.edge_loss_le hG⟩

end Erdos184.CoreThreshold
