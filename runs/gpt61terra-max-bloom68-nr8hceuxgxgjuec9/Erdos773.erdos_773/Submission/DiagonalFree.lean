import FormalConjecturesUtil
import Mathlib

/-! Removing all three-root square collisions with negligible loss. -/
namespace Erdos773Diagonal

open Filter

/-- Translation averaging: an arbitrary set in `[0,X)` contains a 3AP-free
    subset of relative size at least `rothNumberNat X / (2X)`. -/
theorem threeAPFree_transfer (X : ℕ) (S B : Finset ℕ) (hX : 0 < X)
    (hS : S ⊆ Finset.range X) (hB : B ⊆ Finset.range X)
    (hfree : ThreeAPFree (B : Set ℕ)) :
    ∃ T : Finset ℕ, T ⊆ S ∧ ThreeAPFree (T : Set ℕ) ∧
      S.card * B.card ≤ 2 * X * T.card := by
  classical
  let P : Finset (ℕ × ℕ) := S.product B
  let f : ℕ × ℕ → ℕ := fun p => p.1 + X - p.2
  let U := Finset.range (2 * X)
  let fiber (t : ℕ) : Finset (ℕ × ℕ) := P.filter fun p => f p = t
  have hf : Set.MapsTo f (P : Set (ℕ × ℕ)) (U : Set ℕ) := by
    intro p hp
    have hp' : p.1 ∈ S ∧ p.2 ∈ B := Finset.mem_product.mp hp
    have ha : p.1 < X := Finset.mem_range.mp (hS hp'.1)
    have hb : p.2 < X := Finset.mem_range.mp (hB hp'.2)
    dsimp [U, f]
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  have hn : U.Nonempty := by
    refine ⟨0, ?_⟩
    dsimp [U]
    simp [hX]
  obtain ⟨t, ht, htmax⟩ := Finset.exists_mem_eq_sup U hn (fun t => (fiber t).card)
  have hsum : P.card = ∑ t ∈ U, (fiber t).card := by
    exact Finset.card_eq_sum_card_fiberwise hf
  have hbound : S.card * B.card ≤ (2 * X) * (fiber t).card := by
    have hle := Finset.sum_le_card_nsmul U (fun i => (fiber i).card)
      (fiber t).card (by
        intro i hi
        have hi' : (fiber i).card ≤ U.sup (fun j => (fiber j).card) :=
          Finset.le_sup (f := fun j => (fiber j).card) hi
        simpa only [htmax] using hi')
    rw [← hsum] at hle
    dsimp [U] at hle
    simp only [Finset.card_range] at hle
    change (S.product B).card ≤ _ at hle
    have hp : (S.product B).card = S.card * B.card := Finset.card_product S B
    omega
  let T : Finset ℕ := (fiber t).image Prod.fst
  have hcard : T.card = (fiber t).card := by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    have hp0 : p ∈ P ∧ f p = t := Finset.mem_filter.mp hp
    have hq0 : q ∈ P ∧ f q = t := Finset.mem_filter.mp hq
    have hpB : p.2 ∈ B := (Finset.mem_product.mp hp0.1).2
    have hqB : q.2 ∈ B := (Finset.mem_product.mp hq0.1).2
    have hp' : p.2 < X := Finset.mem_range.mp (hB hpB)
    have hq' : q.2 < X := Finset.mem_range.mp (hB hqB)
    dsimp [f] at hp0 hq0
    apply Prod.ext heq
    omega
  refine ⟨T, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro a ha b hb c hc habc
    obtain ⟨pa, hpa, hpae⟩ := Finset.mem_image.mp ha
    obtain ⟨pb, hpb, hpbe⟩ := Finset.mem_image.mp hb
    obtain ⟨pc, hpc, hpce⟩ := Finset.mem_image.mp hc
    have ha0 : pa ∈ P ∧ f pa = t := Finset.mem_filter.mp hpa
    have hb0 : pb ∈ P ∧ f pb = t := Finset.mem_filter.mp hpb
    have hc0 : pc ∈ P ∧ f pc = t := Finset.mem_filter.mp hpc
    have haB : pa.2 ∈ B := (Finset.mem_product.mp ha0.1).2
    have hbB : pb.2 ∈ B := (Finset.mem_product.mp hb0.1).2
    have hcB : pc.2 ∈ B := (Finset.mem_product.mp hc0.1).2
    have ha' : pa.2 < X := Finset.mem_range.mp (hB haB)
    have hb' : pb.2 < X := Finset.mem_range.mp (hB hbB)
    have hc' : pc.2 < X := Finset.mem_range.mp (hB hcB)
    dsimp [f] at ha0 hb0 hc0
    have hAP : pa.2 + pc.2 = pb.2 + pb.2 := by omega
    have heq := hfree haB hbB hcB hAP
    omega
  · simpa only [hcard] using hbound


/-- Only the four-distinct-element Sidon collisions are forbidden. -/
def FourDistinctFree (S : Set ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a + b ≠ c + d

/-- Every Sidon set is free of four-distinct-element collisions. -/
theorem fourDistinctFree_of_sidon {S : Set ℕ} (hs : IsSidon S) : FourDistinctFree S := by
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd heq
  rcases hs a ha c hc b hb d hd heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hac h1
  · exact had h1

/-- The only missing part of Sidonicity after excluding 4-distinct collisions
    is the presence of a nontrivial three-term progression. -/
theorem sidon_of_fourDistinctFree_threeAPFree {S : Set ℕ}
    (h4 : FourDistinctFree S) (h3 : ThreeAPFree S) : IsSidon S := by
  intro a ha b hb c hc d hd eqn
  by_cases hab : a = b
  · left; constructor <;> omega
  by_cases had : a = d
  · right; constructor <;> omega
  have hcb : c ≠ b := by intro h; exact had (by omega)
  have hcd : c ≠ d := by intro h; exact hab (by omega)
  by_cases hac : a = c
  · by_cases hbd : b = d
    · exfalso; apply hab; omega
    · have hAP : b + d = a + a := by omega
      have hba := h3 hb ha hd hAP
      exact (hab hba.symm).elim
  · by_cases hbd : b = d
    · have hAP : a + c = b + b := by omega
      have hab' := h3 ha hb hc hAP
      exact (hab hab').elim
    · exfalso
      apply h4 a ha c hc b hb d hd hac hab had hcb hcd hbd
      omega

/-- Maximum cardinality when only four-distinct-element collisions are banned. -/
noncomputable def maxFourDistinctFreeCard (S : Finset ℕ) : ℕ := by
  classical
  exact (S.powerset.filter fun T : Finset ℕ => FourDistinctFree (T : Set ℕ)).sup Finset.card

/-- The weak maximum is at least the usual Sidon maximum. -/
theorem maxSidon_le_maxFourDistinctFree (S : Finset ℕ) :
    Finset.maxSidonSubsetCard S ≤ maxFourDistinctFreeCard S := by
  classical
  let P := S.powerset.filter fun T : Finset ℕ => IsSidon (T : Set ℕ)
  have he : (∅ : Finset ℕ) ∈ P := by dsimp [P]; simp [IsSidon]
  obtain ⟨T, hTP, hmax⟩ := Finset.exists_mem_eq_sup P ⟨∅, he⟩ Finset.card
  have hsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hTP).1
  have hsid : IsSidon (T : Set ℕ) := (Finset.mem_filter.mp hTP).2
  have h4 := fourDistinctFree_of_sidon hsid
  change P.sup Finset.card ≤ _
  rw [hmax]
  unfold maxFourDistinctFreeCard
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, h4⟩

/-- The transfer bound with Mathlib's explicit Behrend estimate. -/
theorem behrend_transfer (X : ℕ) (S : Finset ℕ) (hX : 0 < X)
    (hS : S ⊆ Finset.range X) :
    ∃ T : Finset ℕ, T ⊆ S ∧ ThreeAPFree (T : Set ℕ) ∧
      (S.card : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (X : ℝ))) ≤ 2 * T.card := by
  obtain ⟨B, hBX, hBcard, hBfree⟩ := rothNumberNat_spec X
  obtain ⟨T, hTS, hTfree, hTbound⟩ := threeAPFree_transfer X S B hX hS hBX hBfree
  refine ⟨T, hTS, hTfree, ?_⟩
  have hR : (X : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (X : ℝ))) ≤ B.card := by
    simpa only [hBcard] using (Behrend.roth_lower_bound (N := X))
  have hcount : (S.card : ℝ) * B.card ≤ 2 * X * T.card := by exact_mod_cast hTbound
  have hprod := mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ S.card by positivity)
  have hpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hcancel : (X : ℝ) * ((S.card : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (X : ℝ)))) ≤
      (X : ℝ) * (2 * T.card) := by nlinarith
  exact le_of_mul_le_mul_left hcancel hpos


/-- Passing from weak Sidon to Sidon costs at most the Behrend subpower factor.
    This inequality is valid for any finite subset of `[0,X)`. -/
theorem maxFourDistinctFree_to_sidon (X : ℕ) (S : Finset ℕ) (hX : 0 < X)
    (hS : S ⊆ Finset.range X) :
    (maxFourDistinctFreeCard S : ℝ) *
        Real.exp (-4 * Real.sqrt (Real.log (X : ℝ))) ≤
      2 * Finset.maxSidonSubsetCard S := by
  classical
  let P := S.powerset.filter fun T : Finset ℕ => FourDistinctFree (T : Set ℕ)
  have he : (∅ : Finset ℕ) ∈ P := by dsimp [P, FourDistinctFree]; simp
  obtain ⟨U, hUP, hmax⟩ := Finset.exists_mem_eq_sup P ⟨∅, he⟩ Finset.card
  have hsub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hUP).1
  have h4 : FourDistinctFree (U : Set ℕ) := (Finset.mem_filter.mp hUP).2
  obtain ⟨T, hTU, h3, hbound⟩ := behrend_transfer X U hX (hsub.trans hS)
  have h4T : FourDistinctFree (T : Set ℕ) := by
    intro a ha b hb c hc d hd
    exact h4 a (hTU ha) b (hTU hb) c (hTU hc) d (hTU hd)
  have hsid : IsSidon (T : Set ℕ) := sidon_of_fourDistinctFree_threeAPFree h4T h3
  have hTmax : T.card ≤ Finset.maxSidonSubsetCard S := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hTU.trans hsub), hsid⟩
  have hcast : (T.card : ℝ) ≤ Finset.maxSidonSubsetCard S := by exact_mod_cast hTmax
  have hmax' : maxFourDistinctFreeCard S = U.card := by
    change P.sup Finset.card = U.card
    exact hmax
  rw [hmax']
  linarith

/-- The finite transfer inequality specialized to the first `N` squares. -/
theorem squares_maxFourDistinctFree_to_sidon (N : ℕ) :
    (maxFourDistinctFreeCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) *
        Real.exp (-4 * Real.sqrt (Real.log (N ^ 2 + 1 : ℕ))) ≤
      2 * (Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  let X := N ^ 2 + 1
  let S := Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)
  have hX : 0 < X := by dsimp [X]; omega
  have hS : S ⊆ Finset.range X := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn2 : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hnN 2
    dsimp [X]
    simp only [Finset.mem_range]
    omega
  exact maxFourDistinctFree_to_sidon X S hX hS

/-- Among the first `N` squares one can remove all 3APs with a subpower loss. -/
theorem squares_threeAPFree_quantitative (N : ℕ) :
    ∃ T : Finset ℕ,
      T ⊆ Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N) ∧
      ThreeAPFree (T : Set ℕ) ∧
      (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N ^ 2 + 1 : ℕ))) ≤ 2 * T.card := by
  let X := N ^ 2 + 1
  let S := Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)
  have hX : 0 < X := by dsimp [X]; omega
  have hS : S ⊆ Finset.range X := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn2 : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hnN 2
    dsimp [X]
    simp only [Finset.mem_range]
    omega
  have hcard : S.card = N := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0))]
    simp
  obtain ⟨T, hTS, hTfree, hbound⟩ := behrend_transfer X S hX hS
  refine ⟨T, hTS, hTfree, ?_⟩
  simpa only [X, hcard] using hbound

/-- The quantitative Behrend loss is smaller than any fixed power. -/
theorem behrend_loss_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) * (N : ℝ) ^ (-ε) ≤
        Real.exp (-4 * Real.sqrt (Real.log (N ^ 2 + 1 : ℕ))) := by
  have htend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ N : ℕ in atTop, (16 / ε) ^ 2 ≤ Real.log (N : ℝ) :=
    htend.eventually_ge_atTop ((16 / ε) ^ 2)
  have hlarge1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    htend.eventually_ge_atTop 1
  filter_upwards [hlarge, hlarge1, eventually_ge_atTop (2 : ℕ)] with N hhigh hlog1 hN
  let x : ℝ := N
  let y : ℝ := Real.log x
  let u : ℝ := Real.sqrt y
  let v : ℝ := Real.sqrt (Real.log (N ^ 2 + 1 : ℕ))
  have hx2 : (2 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ y := hlog1
  have hy0 : 0 ≤ y := by linarith
  have hu0 : 0 ≤ u := Real.sqrt_nonneg y
  have hu1 : 1 ≤ u := by
    dsimp [u]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hu2 : u ^ 2 = y := Real.sq_sqrt hy0
  have huL : 16 / ε ≤ u := by
    dsimp [u]
    exact Real.le_sqrt_of_sq_le hhigh
  have hU : 16 ≤ ε * u := by
    have h := (div_le_iff₀ hε).mp huL
    nlinarith
  have hquad := mul_nonneg (show 0 ≤ ε * u - 16 by linarith) hu0
  have hsqmul : ε * u ^ 2 = ε * y := congrArg (fun z : ℝ => ε * z) hu2
  have hlog2x : Real.log 2 ≤ y := Real.log_le_log (by norm_num) hx2
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hnum : ((N ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * x ^ 2 := by
    dsimp [x]
    push_cast
    have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hbasepos : (0 : ℝ) < (N ^ 2 + 1 : ℕ) := by positivity
  have hlogbase : Real.log (N ^ 2 + 1 : ℕ) ≤ 4 * y := by
    have h := Real.log_le_log hbasepos hnum
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (pow_ne_zero 2 (ne_of_gt hx0)), Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    nlinarith
  have hvbound : v ≤ 2 * u := by
    dsimp [v]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith
  have hmain : 4 * v + Real.log 2 ≤ ε * y := by nlinarith [hquad, hsqmul]
  have hexponents : Real.log x * (-ε) + Real.log 2 ≤ -4 * v := by
    dsimp [y] at hmain
    nlinarith
  have hexp := Real.exp_le_exp.mpr hexponents
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_def_of_pos hx0] at hexp
  change x ^ (-ε) * 2 ≤ Real.exp (-4 * v) at hexp
  nlinarith

/-- For every positive epsilon, at least `N^(1-epsilon)` of the first `N` squares
    can be chosen without a nontrivial 3-term arithmetic progression. This is
    weaker than Sidonicity: four-distinct-element collisions remain. -/
theorem squares_threeAPFree_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ T : Finset ℕ,
      T ⊆ Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N) ∧
      ThreeAPFree (T : Set ℕ) ∧ (N : ℝ) ^ (1 - ε) ≤ T.card := by
  filter_upwards [behrend_loss_eventually ε hε, eventually_ge_atTop (2 : ℕ)] with N hloss hN
  obtain ⟨T, hTS, hTfree, hbound⟩ := squares_threeAPFree_quantitative N
  refine ⟨T, hTS, hTfree, ?_⟩
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : (N : ℝ) * (N : ℝ) ^ (-ε) = (N : ℝ) ^ (1 - ε) := by
    calc
      (N : ℝ) * (N : ℝ) ^ (-ε) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-ε) := by
        rw [Real.rpow_one]
      _ = (N : ℝ) ^ (1 + (-ε)) := by rw [Real.rpow_add hx0]
      _ = (N : ℝ) ^ (1 - ε) := by congr 1
  have hprod := mul_le_mul_of_nonneg_left hloss hx0.le
  nlinarith [hp]


/-- A weak-Sidon power bound transfers to every strictly weaker Sidon power. -/
theorem fourDistinct_power_to_sidon (δ ε : ℝ) (hδε : δ < ε)
    (hW : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - δ) ≤
      (maxFourDistinctFreeCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) ≤
      (Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  let η : ℝ := ε - δ
  have hη : 0 < η := by dsimp [η]; linarith
  filter_upwards [hW, behrend_loss_eventually η hη, eventually_ge_atTop (2 : ℕ)] with
    N hweak hloss hN
  let x : ℝ := N
  let E : ℝ := Real.exp (-4 * Real.sqrt (Real.log (N ^ 2 + 1 : ℕ)))
  let W : ℝ := maxFourDistinctFreeCard
    (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N))
  let F : ℝ := Finset.maxSidonSubsetCard
    (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N))
  have hx0 : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < N by omega)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hP0 : 0 ≤ x ^ (1 - δ) := (Real.rpow_pos_of_pos hx0 _).le
  have hpow : x ^ (1 - δ) * x ^ (-η) = x ^ (1 - ε) := by
    rw [← Real.rpow_add hx0]
    congr 1
    dsimp [η]
    ring
  have hloss' : 2 * x ^ (-η) ≤ E := hloss
  have hweak' : x ^ (1 - δ) ≤ W := hweak
  have hbound : W * E ≤ 2 * F := squares_maxFourDistinctFree_to_sidon N
  have hfinal : 2 * x ^ (1 - ε) ≤ 2 * F := by
    calc
      2 * x ^ (1 - ε) = x ^ (1 - δ) * (2 * x ^ (-η)) := by nlinarith [hpow]
      _ ≤ x ^ (1 - δ) * E := mul_le_mul_of_nonneg_left hloss' hP0
      _ ≤ W * E := mul_le_mul_of_nonneg_right hweak' hE0
      _ ≤ 2 * F := hbound
  change x ^ (1 - ε) ≤ F
  linarith

/-- The full Erdős-773 power statement is equivalent to the same statement
    with only four-distinct-element collisions forbidden. The equivalence is
    not a proof of either statement. -/
theorem erdos773_iff_fourDistinctFree :
    (∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) ≤
      (Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ)) ↔
    (∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) ≤
      (maxFourDistinctFreeCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ)) := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with N hN
    have hmax := maxSidon_le_maxFourDistinctFree
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N))
    have hreal : (Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) ≤
        maxFourDistinctFreeCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by exact_mod_cast hmax
    exact hN.trans hreal
  · intro h ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδε : δ < ε := by dsimp [δ]; linarith
    exact fourDistinct_power_to_sidon δ ε hδε (h δ hδ)

end Erdos773Diagonal
