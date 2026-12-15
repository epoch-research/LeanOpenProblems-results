import Submission.Erdos104Research
import Mathlib.Data.Finset.Powerset

/-!
# An elementary sampling lemma for Erdős problem 104

For a finite incidence system in which each object contains between `k` and `K` points,
a single subset preserves exactly `k` points on a fixed positive fraction of the objects.
This is a purely combinatorial ingredient; it does not prove the missing geometric estimate.
-/

namespace Erdos104Research

open Classical in
/-- A single object incident with between `k` and `K` points has at least
    `2^(|P|-K)` subsets of `P` meeting it in exactly `k` points. -/
lemma many_exact_samples {α : Type*} (P F : Finset α) (k K : ℕ)
    (hFP : F ⊆ P) (hk : k ≤ F.card) (hK : F.card ≤ K) :
    2 ^ (P.card - K) ≤ (P.powerset.filter (fun Q => (Q ∩ F).card = k)).card := by
  classical
  obtain ⟨T, hTF, hT⟩ := Finset.exists_subset_card_eq hk
  let S := (P \ F).powerset.image (fun U => U ∪ T)
  have hdis : Disjoint (P \ F) T := Finset.disjoint_left.mpr (by
    intro x hx ht
    exact (Finset.mem_sdiff.mp hx).2 (hTF ht))
  have hinj : Set.InjOn (fun U : Finset α => U ∪ T) ((P \ F).powerset : Set (Finset α)) := by
    intro A hA B hB hAB
    have hA' : Disjoint A T := Disjoint.mono_left (Finset.mem_powerset.mp hA) hdis
    have hB' : Disjoint B T := Disjoint.mono_left (Finset.mem_powerset.mp hB) hdis
    calc
      A = (A ∪ T) \ T := (Finset.union_sdiff_cancel_right hA').symm
      _ = (B ∪ T) \ T := congrArg (fun U : Finset α => U \ T) hAB
      _ = B := Finset.union_sdiff_cancel_right hB'
  have hS : S.card = 2 ^ (P.card - F.card) := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset,
      Finset.card_sdiff_of_subset hFP]
  have hsub : S ⊆ P.powerset.filter (fun Q => (Q ∩ F).card = k) := by
    intro Q hQ
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hQ
    have hUPF : U ⊆ P \ F := Finset.mem_powerset.mp hU
    have hUT : U ⊆ P := hUPF.trans Finset.sdiff_subset
    have hf : (U ∪ T) ∩ F = T := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxF⟩
        · exact False.elim ((Finset.mem_sdiff.mp (hUPF hx)).2 hxF)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hTF hx⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (Finset.union_subset hUT (hTF.trans hFP)), by rw [hf, hT]⟩
  calc
    2 ^ (P.card - K) ≤ 2 ^ (P.card - F.card) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hK _)
    _ = S.card := hS.symm
    _ ≤ _ := Finset.card_le_card hsub

open Classical in
/-- A finite, deterministic averaging lemma: some subset retains exactly `k`
    incidences for at least a `2^(-K)` fraction of the objects. -/
theorem exists_exact_sample {α β : Type*} (P : Finset α) (C : Finset β)
    (R : β → α → Prop) (k K : ℕ)
    (h : ∀ c ∈ C, k ≤ (P.filter (R c)).card ∧ (P.filter (R c)).card ≤ K) :
    ∃ Q ⊆ P, C.card ≤ 2 ^ K * (C.filter (fun c => (Q.filter (R c)).card = k)).card := by
  classical
  let rel : β → Finset α → Prop := fun c Q => (Q.filter (R c)).card = k
  let score : Finset α → ℕ := fun Q => (C.bipartiteBelow rel Q).card
  let L := P.powerset.sup score
  have lower : ∀ c ∈ C, 2 ^ (P.card - K) ≤ (P.powerset.bipartiteAbove rel c).card := by
    intro c hc
    have := many_exact_samples P (P.filter (R c)) k K
      (Finset.filter_subset _ _) (h c hc).1 (h c hc).2
    have hsub : P.powerset.filter (fun Q => (Q ∩ P.filter (R c)).card = k) ⊆
        P.powerset.bipartiteAbove rel c := by
      intro Q hQ
      have h1 := Finset.mem_filter.mp hQ
      have hQP : Q ⊆ P := Finset.mem_powerset.mp h1.1
      have hf : Q ∩ P.filter (R c) = Q.filter (R c) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨hx, _, hr⟩
          exact ⟨hx, hr⟩
        · rintro ⟨hx, hr⟩
          exact ⟨hx, hQP hx, hr⟩
      apply (Finset.mem_bipartiteAbove rel).mpr
      exact ⟨h1.1, by simpa [rel, hf] using h1.2⟩
    exact this.trans (Finset.card_le_card hsub)
  have upper : ∀ Q ∈ P.powerset, (C.bipartiteBelow rel Q).card ≤ L := by
    intro Q hQ
    change score Q ≤ P.powerset.sup score
    exact Finset.le_sup hQ
  have hd := Finset.card_mul_le_card_mul rel lower upper
  have hp : 2 ^ P.card ≤ 2 ^ K * 2 ^ (P.card - K) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  have hcanc : C.card * 2 ^ (P.card - K) ≤
      (2 ^ K * L) * 2 ^ (P.card - K) := by
    calc
      _ ≤ P.powerset.card * L := hd
      _ = 2 ^ P.card * L := by rw [Finset.card_powerset]
      _ ≤ (2 ^ K * 2 ^ (P.card - K)) * L := Nat.mul_le_mul_right L hp
      _ = (2 ^ K * L) * 2 ^ (P.card - K) := by ring
  have hL : C.card ≤ 2 ^ K * L :=
    Nat.le_of_mul_le_mul_right hcanc (Nat.pow_pos (by norm_num))
  obtain ⟨Q, hQ, hLQ⟩ := Finset.exists_mem_eq_sup P.powerset (Finset.powerset_nonempty P) score
  refine ⟨Q, Finset.mem_powerset.mp hQ, ?_⟩
  change C.card ≤ 2 ^ K * P.powerset.sup score at hL
  rw [hLQ] at hL
  simpa only [score, rel, Finset.bipartiteBelow] using hL


open scoped EuclideanGeometry
open EuclideanGeometry

open Classical in
lemma mem_richFinset_filter_iff (P : Finset ℝ²) (s : Sphere ℝ²) :
    s ∈ richFinset P ↔ s.radius = 1 ∧ 3 ≤ (P.filter (fun p => p ∈ s)).card := by
  classical
  have heq : ({p ∈ (P : Set ℝ²) | p ∈ s} : Set ℝ²) =
      ((P.filter (fun p => p ∈ s)) : Set ℝ²) := by ext p; simp
  rw [mem_richFinset, heq, Set.ncard_coe_finset]

open Classical in
/-- Unit circles which meet `P` in exactly three points, as a finite set. -/
noncomputable def exactThreeFinset (P : Finset ℝ²) : Finset (Sphere ℝ²) :=
  (richFinset P).filter (fun s => (P.filter (fun p => p ∈ s)).card = 3)

open Classical in
lemma mem_exactThreeFinset (P : Finset ℝ²) (s : Sphere ℝ²) :
    s ∈ exactThreeFinset P ↔
      s.radius = 1 ∧ (P.filter (fun p => p ∈ s)).card = 3 := by
  classical
  have heq : ({p ∈ (P : Set ℝ²) | p ∈ s} : Set ℝ²) =
      ((P.filter (fun p => p ∈ s)) : Set ℝ²) := by ext p; simp
  rw [exactThreeFinset, Finset.mem_filter, mem_richFinset, heq, Set.ncard_coe_finset]
  constructor
  · rintro ⟨⟨hr, _⟩, he⟩
    exact ⟨hr, he⟩
  · rintro ⟨hr, he⟩
    exact ⟨⟨hr, by omega⟩, he⟩

lemma exactThreeFinset_le_rich (P : Finset ℝ²) :
    (exactThreeFinset P).card ≤ Erdos104.unitCircleCount P := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_richFinset P)

open Classical in
/-- A bounded-richness family of unit circles has a subset that makes a
    fixed positive fraction of those circles ordinary (exactly 3-rich). -/
theorem sample_unit_circles (P : Finset ℝ²) (C : Finset (Sphere ℝ²)) (K : ℕ)
    (hC : ∀ s ∈ C, s.radius = 1 ∧
      3 ≤ (P.filter (fun p => p ∈ s)).card ∧
      (P.filter (fun p => p ∈ s)).card ≤ K) :
    ∃ Q ⊆ P, C.card ≤ 2 ^ K * (exactThreeFinset Q).card := by
  classical
  obtain ⟨Q, hQP, hQ⟩ := exists_exact_sample P C (fun s p => p ∈ s) 3 K
    (fun s hs => ⟨(hC s hs).2.1, (hC s hs).2.2⟩)
  have hsub : C.filter (fun s => (Q.filter (fun p => p ∈ s)).card = 3) ⊆
      exactThreeFinset Q := by
    intro s hs
    have hs' := Finset.mem_filter.mp hs
    exact (mem_exactThreeFinset Q s).mpr ⟨(hC s hs'.1).1, hs'.2⟩
  exact ⟨Q, hQP, hQ.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))⟩


open Classical in
/-- Quantitative reduction to exactly-three-point circles: after discarding very rich
    circles using pair counting, one subset of `P` makes a fixed fraction of the
    remaining circles ordinary. The inequality is valid for every natural cutoff `K`. -/
theorem rich_to_exact_three (P : Finset ℝ²) (K : ℕ) :
    ∃ Q ⊆ P,
      (K * (K + 1)) * Erdos104.unitCircleCount P ≤
        (K * (K + 1)) * (2 ^ K * (exactThreeFinset Q).card) +
          2 * (P.card * P.card - P.card) := by
  classical
  let low : Finset (Sphere ℝ²) :=
    (richFinset P).filter (fun s => (P.filter (fun p => p ∈ s)).card ≤ K)
  let high : Finset (Sphere ℝ²) :=
    (richFinset P).filter (fun s => K < (P.filter (fun p => p ∈ s)).card)
  have hsplit : low.card + high.card = Erdos104.unitCircleCount P := by
    have h := Finset.card_filter_add_card_filter_not
      (s := richFinset P) (fun s => (P.filter (fun p => p ∈ s)).card ≤ K)
    simpa [low, high, Nat.not_le, card_richFinset] using h
  have hlow : ∀ s ∈ low, s.radius = 1 ∧
      3 ≤ (P.filter (fun p => p ∈ s)).card ∧
      (P.filter (fun p => p ∈ s)).card ≤ K := by
    intro s hs
    have hs' := Finset.mem_filter.mp hs
    have hs'' := (mem_richFinset_filter_iff P s).mp hs'.1
    exact ⟨hs''.1, hs''.2, hs'.2⟩
  obtain ⟨Q, hQP, hsample⟩ := sample_unit_circles P low K hlow
  have hhigh : ∀ s ∈ high, s.radius = 1 ∧
      K + 1 ≤ (P.filter (fun p => p ∈ s)).card := by
    intro s hs
    have hs' := Finset.mem_filter.mp hs
    have hs'' := (mem_richFinset_filter_iff P s).mp hs'.1
    exact ⟨hs''.1, Nat.succ_le_iff.mpr hs'.2⟩
  have hpair := family_pair_bound P high (K + 1) hhigh
  have hfactor : (K + 1) * (K + 1) - (K + 1) = K * (K + 1) := by
    have hle : K + 1 ≤ (K + 1) * (K + 1) := by nlinarith
    have hcancel := Nat.sub_add_cancel hle
    nlinarith
  rw [hfactor] at hpair
  refine ⟨Q, hQP, ?_⟩
  calc
    _ = (K * (K + 1)) * (low.card + high.card) := by rw [hsplit]
    _ = (K * (K + 1)) * low.card + high.card * (K * (K + 1)) := by ring
    _ ≤ (K * (K + 1)) * (2 ^ K * (exactThreeFinset Q).card) +
          2 * (P.card * P.card - P.card) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hsample) hpair


open Classical in
/-- Real-valued version of the quantitative reduction. -/
theorem rich_to_exact_three_real (P : Finset ℝ²) (K : ℕ) (hK : 0 < K) :
    ∃ Q ⊆ P,
      (Erdos104.unitCircleCount P : ℝ) ≤
        (2 : ℝ) ^ K * ((exactThreeFinset Q).card : ℝ) +
          (2 / ((K : ℝ) * ((K : ℝ) + 1))) * (P.card : ℝ)^2 := by
  classical
  obtain ⟨Q, hQP, hQ⟩ := rich_to_exact_three P K
  let w : ℝ := (K : ℝ) * ((K : ℝ) + 1)
  have hw : 0 < w := by dsimp [w]; positivity
  have hnat : (K * (K + 1)) * Erdos104.unitCircleCount P ≤
      (K * (K + 1)) * (2 ^ K * (exactThreeFinset Q).card) +
        2 * (P.card * P.card) :=
    hQ.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _)
  have hr : w * (Erdos104.unitCircleCount P : ℝ) ≤
      w * ((2 : ℝ)^K * ((exactThreeFinset Q).card : ℝ)) +
        2 * (P.card : ℝ)^2 := by
    dsimp [w]
    have hc := (Nat.cast_le (α := ℝ)).2 hnat
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow,
      pow_two] using hc
  have hf : (w * ((2 : ℝ)^K * ((exactThreeFinset Q).card : ℝ)) +
      2 * (P.card : ℝ)^2) / w =
        (2 : ℝ)^K * ((exactThreeFinset Q).card : ℝ) +
          (2 / w) * (P.card : ℝ)^2 := by
    field_simp
  refine ⟨Q, hQP, ?_⟩
  change (Erdos104.unitCircleCount P : ℝ) ≤
    (2 : ℝ)^K * ((exactThreeFinset Q).card : ℝ) + (2 / w) * (P.card : ℝ)^2
  rw [← hf]
  apply (le_div_iff₀ hw).2
  nlinarith [hr]


lemma exactThree_card_le_square (P : Finset ℝ²) :
    ((exactThreeFinset P).card : ℝ) ≤ (P.card : ℝ)^2 := by
  have he := exactThreeFinset_le_rich P
  have hb := strong_quadratic_bound P
  have hs := Nat.sub_le (P.card * P.card) P.card
  have hn : (exactThreeFinset P).card ≤ P.card * P.card := by omega
  have hc := (Nat.cast_le (α := ℝ)).2 hn
  simpa only [Nat.cast_mul, pow_two] using hc

/-- The original conjecture is equivalent to its exactly-three-point version,
    with both bounds uniform in the point configuration. -/
theorem exactlyThree_uniform_iff_littleO :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ P : Finset ℝ², P.card = n →
      ((exactThreeFinset P).card : ℝ) ≤ ε * (n : ℝ)^2) ↔
    ((fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) := by
  constructor
  · intro h
    apply uniform_iff_littleO.mpr
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
    have hKr : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
    have hKn : 0 < K := by exact_mod_cast hKr
    let w : ℝ := (K : ℝ) * ((K : ℝ) + 1)
    let B : ℝ := (2 : ℝ)^K
    let δ : ℝ := ε / (4 * B)
    have hw : 0 < w := by dsimp [w]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hwge : (K : ℝ) ≤ w := by dsimp [w]; nlinarith [hKr]
    have h4 : 4 < ε * (K : ℝ) := by
      have htmp := (div_lt_iff₀ hε).mp hK
      nlinarith
    have htail : 2 / w ≤ ε / 2 := by
      apply (div_le_iff₀ hw).2
      have hwε := mul_le_mul_of_nonneg_left hwge (le_of_lt hε)
      nlinarith
    obtain ⟨N, hN⟩ := h δ hδ
    have hbound : ∀ Q : Finset ℝ²,
        ((exactThreeFinset Q).card : ℝ) ≤ δ * (Q.card : ℝ)^2 + (N : ℝ)^2 := by
      intro Q
      by_cases hQN : N ≤ Q.card
      · have hq := hN Q.card hQN Q rfl
        have : (0 : ℝ) ≤ (N : ℝ)^2 := sq_nonneg _
        linarith
      · have hqN : (Q.card : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hQN))
        have hqN2 : (Q.card : ℝ)^2 ≤ (N : ℝ)^2 :=
          pow_le_pow_left₀ (by positivity) hqN 2
        have hqδ : (0 : ℝ) ≤ δ * (Q.card : ℝ)^2 :=
          mul_nonneg (le_of_lt hδ) (sq_nonneg _)
        have hq := exactThree_card_le_square Q
        linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 + 4 * B * (N : ℝ)^2 / ε)
    refine ⟨N₀, ?_⟩
    intro n hn P hPn
    have hnr : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnon : (0 : ℝ) ≤ 4 * B * (N : ℝ)^2 / ε := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hcdiv : 4 * B * (N : ℝ)^2 / ε < (n : ℝ) := by linarith
    have hc : 4 * B * (N : ℝ)^2 < ε * (n : ℝ) := by
      have hc' := (div_lt_iff₀ hε).mp hcdiv
      nlinarith
    have hn2 : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith [hn1]
    have hmul := mul_le_mul_of_nonneg_left hn2 (le_of_lt hε)
    have hconst : B * (N : ℝ)^2 ≤ (ε / 4) * (n : ℝ)^2 := by nlinarith
    obtain ⟨Q, hQP, hQ⟩ := rich_to_exact_three_real P K hKn
    have hqn : (Q.card : ℝ) ≤ (n : ℝ) := by
      have hq := Finset.card_le_card hQP
      rw [hPn] at hq
      exact_mod_cast hq
    have hqn2 : (Q.card : ℝ)^2 ≤ (n : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) hqn 2
    have hBδ : B * δ = ε / 4 := by
      dsimp [δ]
      field_simp
    have hscaled : B * ((exactThreeFinset Q).card : ℝ) ≤
        (ε / 4) * (n : ℝ)^2 + B * (N : ℝ)^2 := by
      calc
        _ ≤ B * (δ * (Q.card : ℝ)^2 + (N : ℝ)^2) :=
          mul_le_mul_of_nonneg_left (hbound Q) (le_of_lt hB)
        _ = (ε / 4) * (Q.card : ℝ)^2 + B * (N : ℝ)^2 := by rw [mul_add, ← mul_assoc, hBδ]
        _ ≤ (ε / 4) * (n : ℝ)^2 + B * (N : ℝ)^2 := by gcongr
    have hscaled' : B * ((exactThreeFinset Q).card : ℝ) ≤
        (ε / 2) * (n : ℝ)^2 := by linarith
    have htail' : (2 / w) * (n : ℝ)^2 ≤ (ε / 2) * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right htail (sq_nonneg _)
    change (Erdos104.unitCircleCount P : ℝ) ≤
      B * ((exactThreeFinset Q).card : ℝ) + (2 / w) * (P.card : ℝ)^2 at hQ
    rw [hPn] at hQ
    nlinarith
  · intro h ε hε
    obtain ⟨N, hN⟩ := uniform_iff_littleO.mp h ε hε
    refine ⟨N, ?_⟩
    intro n hn P hP
    exact (Nat.cast_le.mpr (exactThreeFinset_le_rich P)).trans (hN n hn P hP)

end Erdos104Research
