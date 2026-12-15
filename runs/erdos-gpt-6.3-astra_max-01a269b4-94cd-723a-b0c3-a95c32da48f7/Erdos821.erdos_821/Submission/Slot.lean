import Submission.Basic

/-! Averaging over disjoint finite subsets of prescribed sizes. -/

namespace E821
open Finset
open scoped BigOperators NNRat

/-- All `l`-element subsets of the index set. -/
def slots (ι : Type) [Fintype ι] (l : ℕ) := (univ : Finset ι).powersetCard l

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- All `m`-element subsets avoiding `T`. -/
def avoid (T : Finset ι) (m : ℕ) := Tᶜ.powersetCard m

variable {l m : ℕ} {T U : Finset ι}

omit [DecidableEq ι] in
@[simp] lemma mem_slots : T ∈ slots ι l ↔ #T = l := by simp [slots]

lemma mem_avoid : U ∈ avoid T m ↔ Disjoint T U ∧ #U = m := by
  rw [avoid, mem_powersetCard, disjoint_right, subset_iff]
  simp only [mem_compl]

section Average
variable {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]

/-- Nested averages are uniform on pairs when the inner cardinality is constant. -/
private lemma expect_sigma_of_card {α β : Type} {s : Finset α} {t : α → Finset β} {n : ℕ}
    (h : ∀ x ∈ s, #(t x) = n) (f : α → β → M) :
    𝔼 x ∈ s, 𝔼 y ∈ t x, f x y = 𝔼 p ∈ s.sigma t, f p.1 p.2 := by
  have hc : #(s.sigma t) = #s * n := by
    rw [card_sigma, sum_congr rfl h, sum_const, smul_eq_mul]
  rw [expect, expect, hc, Nat.cast_mul, mul_inv, mul_smul, ← sum_sigma' s t f]
  congr 1
  rw [smul_sum]
  exact sum_congr rfl fun x hx => by rw [expect, h x hx]

private lemma expect_slots_sigma (l m : ℕ) (f : Finset ι → Finset ι → M) :
    𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, f T U =
      𝔼 p ∈ (slots ι l).sigma (fun T => avoid T m), f p.1 p.2 := by
  apply expect_sigma_of_card (n := (Fintype.card ι - l).choose m)
  intro T hT
  rw [avoid, card_powersetCard, card_compl, mem_slots.mp hT]

/-- Exchanging the two draws preserves the uniform law on disjoint pairs. -/
lemma expect_slots_avoid_comm (l m : ℕ) (f : Finset ι → Finset ι → M) :
    𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, f T U =
      𝔼 U ∈ slots ι m, 𝔼 T ∈ avoid U l, f T U := by
  rw [expect_slots_sigma, expect_slots_sigma]
  refine expect_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    simp only [mem_sigma, mem_slots, mem_avoid]
    exact fun p ⟨hT, hd, hU⟩ => ⟨hU, hd.symm, hT⟩

omit [Fintype ι] in
/-- Double count `I ⊆ U ⊆ S` of sizes `i, m`. -/
private lemma expect_powersetCard_sum {S : Finset ι} {i m : ℕ} (hi : i ≤ m) (hm : m ≤ #S)
    (g : Finset ι → M) :
    𝔼 U ∈ S.powersetCard m, ∑ I ∈ U.powersetCard i, g I =
      m.choose i • 𝔼 I ∈ S.powersetCard i, g I := by
  rw [expect, card_powersetCard, inv_smul_eq_iff₀ (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hm)),
    Nat.cast_smul_eq_nsmul, ← mul_smul, Nat.choose_mul hi, mul_comm,
    mul_smul, ← card_powersetCard i S, card_smul_expect, smul_sum]
  trans ∑ I ∈ S.powersetCard i, ∑ _U ∈ (S.powersetCard m).filter (I ⊆ ·), g I
  · refine sum_comm' (f := fun _ I => g I) ?_
    intro U I
    simp only [mem_powersetCard, mem_filter]
    exact ⟨fun ⟨hU, hIU, hI⟩ => ⟨⟨hU, hIU⟩, hIU.trans hU.1, hI⟩,
      fun ⟨⟨hU, hIU⟩, _, hI⟩ => ⟨hU, hIU, hI⟩⟩
  · refine sum_congr rfl fun I hI => ?_
    obtain ⟨hIS, hIi⟩ := mem_powersetCard.mp hI
    rw [sum_const, card_filter_powersetCard_subset I S m hIS (hIi.le.trans hi), hIi]

/-- Subset expansion for a uniformly chosen disjoint pair, with natural scalar coefficients. -/
lemma expect_slots_sum_powerset_smul (f : Finset ι → Finset ι → M)
    (hlm : l + m ≤ Fintype.card ι) :
    𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, ∑ I ∈ U.powerset, f T I =
      ∑ i ∈ range (m + 1), m.choose i • 𝔼 I ∈ slots ι i, 𝔼 T ∈ avoid I l, f T I := by
  calc
    _ = 𝔼 T ∈ slots ι l, ∑ i ∈ range (m + 1), m.choose i • 𝔼 I ∈ avoid T i, f T I := by
      refine expect_congr rfl fun T hT => ?_
      have hm : m ≤ #Tᶜ := by rw [card_compl, mem_slots.mp hT]; omega
      trans 𝔼 U ∈ avoid T m, ∑ i ∈ range (m + 1), ∑ I ∈ U.powersetCard i, f T I
      · refine expect_congr rfl fun U hU => ?_
        rw [sum_powerset, (mem_avoid.mp hU).2]
      · rw [expect_sum_comm]
        exact sum_congr rfl fun i hi =>
          expect_powersetCard_sum (Nat.le_of_lt_succ (mem_range.mp hi)) hm (f T)
    _ = _ := by
      rw [expect_sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← smul_expect, expect_slots_avoid_comm l i f]

/-- Binomially weighted subset expansion, in particular for real or complex values. -/
lemma expect_slots_sum_powerset {K : Type*} [Semiring K] [Module ℚ≥0 K]
    (f : Finset ι → Finset ι → K) (hlm : l + m ≤ Fintype.card ι) :
    𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, ∑ I ∈ U.powerset, f T I =
      ∑ i ∈ range (m + 1), (m.choose i : K) * 𝔼 I ∈ slots ι i, 𝔼 T ∈ avoid I l, f T I := by
  simpa only [nsmul_eq_mul] using expect_slots_sum_powerset_smul f hlm

/-- Reparametrize disjoint pairs by their union `S` and the first set `T ⊆ S`. -/
lemma expect_slots_avoid_union (l m : ℕ) (f : Finset ι → Finset ι → M) :
    𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, f T U =
      𝔼 S ∈ slots ι (l + m), 𝔼 T ∈ S.powersetCard l, f T (S \ T) := by
  have hc : ∀ S ∈ slots ι (l + m), #(S.powersetCard l) = (l + m).choose l := by
    intro S hS
    rw [card_powersetCard, mem_slots.mp hS]
  rw [expect_slots_sigma, expect_sigma_of_card hc]
  refine expect_nbij' (fun p => ⟨p.1 ∪ p.2, p.1⟩) (fun p => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_sigma, mem_slots, mem_avoid, mem_powersetCard]
  · rintro p ⟨hT, hd, hU⟩
    exact ⟨by rw [card_union_of_disjoint hd, hT, hU], subset_union_left, hT⟩
  · rintro p ⟨hS, hTS, hT⟩
    exact ⟨hT, disjoint_sdiff_self_right,
      by rw [card_sdiff_of_subset hTS, hS, hT, Nat.add_sub_cancel_left]⟩
  · rintro p ⟨_, hd, _⟩
    rw [union_sdiff_cancel_left hd]
  · rintro p ⟨_, hTS, _⟩
    rw [union_sdiff_of_subset hTS]
  · rintro p ⟨_, hd, _⟩
    rw [union_sdiff_cancel_left hd]

end Average

/-- Given the union `S`, a successful pair must have `T = S \ E`. -/
lemma expect_slots_disjoint_le (E : Finset ι) (_hl : 0 < l) (_hm : 0 < m)
    (hlm : l + m ≤ Fintype.card ι) :
    𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, (if Disjoint E T ∧ U ⊆ E then (1 : ℝ) else 0) ≤
      1 / ((l + m).choose l : ℝ) := by
  rw [expect_slots_avoid_union]
  refine expect_le (powersetCard_nonempty.mpr (by rwa [card_univ])) fun S hS => ?_
  rw [expect_eq_sum_div_card, card_powersetCard, mem_slots.mp hS]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [sum_boole, Nat.cast_le_one, card_le_one_iff_subset_singleton]
  refine ⟨S \ E, fun T hT => mem_singleton.mpr ?_⟩
  obtain ⟨hT, hd, hs⟩ := mem_filter.mp hT
  rw [← union_sdiff_of_subset (mem_powersetCard.mp hT).1, union_sdiff_distrib,
    sdiff_eq_self_of_disjoint hd.symm, sdiff_eq_empty_iff_subset.mpr hs, union_empty]

end E821
