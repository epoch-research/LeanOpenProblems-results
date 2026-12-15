/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.PathPrim

/-!
# Cut-Dense Sparse Slice, Reservoir Routers, and Batch Path-to-Cycle Routing

This module formalizes the probabilistic cut-dense sparse slice and reservoir routing machinery
for graphs of size `n = Fintype.card V` with `Nat.log 2 n ≥ 400`, using a self-contained finite
binomial MGF / Chernoff engine (zero `MeasureTheory`, zero `Real.rpow`, zero `Real.log`):

1. **Finite Binomial MGF & Chernoff Engine**: Exact `bernWeight` identities on `A.powerset` by
   `Finset.insert_induction`, yielding clean dyadic lower-tail and upper-tail bounds.
2. **Cut-Dense Sparse Slice (`exists_cutDense_slice_and_reservoirs`)**: Partitions any cut-dense
   graph `G` into `Γ₁ ⊔ Γ₂ ⊔ G_main = G` such that every `H ≤ Γ₁ ⊔ Γ₂` decomposes into at most
   `2000000 * |V|` cycles and single edges (via Krivelevich DFS dyadic halving), while `Γ₁` hosts
   two disjoint reservoirs `U₁, U₂` and `Γ₂` hosts `U₃` satisfying `IsReservoirRouter`.
3. **Routing Corollaries (`route_paths_to_cycles`, `daisy_chain_batches_to_cycles`)**: Both ambient
   embedded (`emb : V ↪ W`) and in-place (`W = V`) theorems closing edge-disjoint paths or batches
   of vertex-disjoint paths into `1` cycle per path / per batch.
-/

open SimpleGraph

namespace Erdos184Proof

/- Core Definitions -/

open scoped Classical in
/-- Number of edges of `G` between `X` and `Finset.univ \ X`. -/
noncomputable def cutEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) : ℕ :=
  ((X ×ˢ (Finset.univ \ X)).filter (fun p ↦ G.Adj p.1 p.2)).card

/-- Linear cycle-and-edge decomposition constant for any subgraph of `Γ₁ ⊔ Γ₂`. -/
def sparseSliceConst : ℕ := 2000000

open scoped Classical in
/-- `IsReservoirRouter Γ U` means `U ⊆ V` can route short paths of length in `[2, 2^(k/16 + 15)]`
(in particular `≤ 2^(k/8 + 12)`) in `Γ` between any distinct `x, y ∉ U`, avoiding a forbidden
vertex subset `W_forbid ⊆ U` and forbidden `U`-internal edge graph `E_used`, with ALL internal
vertices strictly inside `U \ W_forbid`. -/
def IsReservoirRouter {V : Type*} [Fintype V] (Γ : SimpleGraph V) (U : Finset V) : Prop :=
  let n := Fintype.card V
  let k := Nat.log 2 n
  ∀ (x y : V), x ≠ y → x ∉ U → y ∉ U →
  ∀ (W_forbid : Finset V), W_forbid ⊆ U → W_forbid.card ≤ 2 ^ (3 * k / 4 + 10) →
  ∀ (E_used : SimpleGraph V),
    (∀ a b, E_used.Adj a b → a ∈ U ∧ b ∈ U) →
    E_used.edgeFinset.card ≤ 2 ^ (25 * k / 16 + 15) →
    ∃ Q : SimplePath (Γ \ E_used),
      Q.u = x ∧ Q.v = y ∧
      2 ≤ Q.walk.length ∧
      Q.walk.length ≤ 2 ^ (k / 16 + 15) ∧
      (∀ z ∈ Q.walk.support, z = x ∨ z = y ∨ z ∈ U \ W_forbid)

open scoped Classical in
/-- Convenience specialization of `IsReservoirRouter` with the standard `2^(3*k/2 + 20)` edge
budget and `2^(k/8 + 12)` length bound for `k ≥ 400`. -/
lemma IsReservoirRouter.route {V : Type*} [Fintype V] {Γ : SimpleGraph V} {U : Finset V}
    (hR : IsReservoirRouter Γ U) (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    {x y : V} (hne : x ≠ y) (hx : x ∉ U) (hy : y ∉ U)
    {W_forbid : Finset V} (hWsub : W_forbid ⊆ U)
    (hWcard : W_forbid.card ≤ 2 ^ (3 * Nat.log 2 (Fintype.card V) / 4 + 10))
    {E_used : SimpleGraph V} (hE_in_U : ∀ a b, E_used.Adj a b → a ∈ U ∧ b ∈ U)
    (hEcard : E_used.edgeFinset.card ≤ 2 ^ (3 * Nat.log 2 (Fintype.card V) / 2 + 20)) :
    ∃ Q : SimplePath (Γ \ E_used),
      Q.u = x ∧ Q.v = y ∧
      2 ≤ Q.walk.length ∧
      Q.walk.length ≤ 2 ^ (Nat.log 2 (Fintype.card V) / 8 + 12) ∧
      (∀ z ∈ Q.walk.support, z = x ∨ z = y ∨ z ∈ U \ W_forbid) := by
  set k := Nat.log 2 (Fintype.card V)
  have hE' : E_used.edgeFinset.card ≤ 2 ^ (25 * k / 16 + 15) :=
    hEcard.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨Q, hQu, hQv, hQ2, hQlen, hQsup⟩ := hR x y hne hx hy W_forbid hWsub hWcard E_used hE_in_U hE'
  refine ⟨Q, hQu, hQv, hQ2, ?_, hQsup⟩
  exact hQlen.trans (Nat.pow_le_pow_right (by omega) (by omega))

/- Section 1: Finite Binomial MGF & Chernoff Engine -/

/-- Product Bernoulli weight `p ^ |S| * (1 - p) ^ (|A| - |S|)` of `S ⊆ A`. -/
noncomputable def bernWeight {α : Type*} (A : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (A.card - S.card)

lemma bernWeight_nonneg {α : Type*} (A : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) :
    0 ≤ bernWeight A p S := by
  unfold bernWeight
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

/-- Exact finite MGF identity on `A.powerset` without binomial coefficients. -/
lemma sum_bernWeight_mul_pow_inter {α : Type*} [DecidableEq α] (A B : Finset α) (p c : ℝ) :
    ∑ S ∈ A.powerset, bernWeight A p S * c ^ (S ∩ B).card =
      (p * c + (1 - p)) ^ (A ∩ B).card := by
  induction A using Finset.induction_on with
  | empty =>
    simp [bernWeight]
  | @insert a A' ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint A'.powerset (A'.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS himg
      obtain ⟨T, _, hEq⟩ := Finset.mem_image.mp himg
      have haS : a ∈ S := hEq ▸ Finset.mem_insert_self a T
      exact ha (Finset.mem_powerset.mp hS haS)
    have hinj : Set.InjOn (insert a) (A'.powerset : Set (Finset α)) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
      have her := congrArg (fun X : Finset α ↦ X.erase a) hEq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using her
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hcard_ins : (insert a A').card = A'.card + 1 := Finset.card_insert_of_notMem ha
    have h0 : ∀ S ∈ A'.powerset,
        bernWeight (insert a A') p S * c ^ (S ∩ B).card =
          (1 - p) * (bernWeight A' p S * c ^ (S ∩ B).card) := by
      intro S hS
      have hle : S.card ≤ A'.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have hsub : A'.card + 1 - S.card = (A'.card - S.card) + 1 := by omega
      simp only [bernWeight, hcard_ins, hsub, pow_succ]
      ring
    have h1 : ∀ S ∈ A'.powerset,
        bernWeight (insert a A') p (insert a S) * c ^ ((insert a S) ∩ B).card =
          p * (if a ∈ B then c else 1) * (bernWeight A' p S * c ^ (S ∩ B).card) := by
      intro S hS
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      have hS_ins : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem haS
      have hsub : A'.card + 1 - (S.card + 1) = A'.card - S.card := by omega
      by_cases haB : a ∈ B
      · have hint : (insert a S) ∩ B = insert a (S ∩ B) := Finset.insert_inter_of_mem haB
        have haSB : a ∉ S ∩ B := fun h ↦ haS (Finset.mem_inter.mp h).1
        have hint_c : ((insert a S) ∩ B).card = (S ∩ B).card + 1 := by
          rw [hint, Finset.card_insert_of_notMem haSB]
        simp only [bernWeight, hcard_ins, hS_ins, hsub, hint_c, haB, ↓reduceIte, pow_succ]
        ring
      · have hint : (insert a S) ∩ B = S ∩ B := Finset.insert_inter_of_notMem haB
        simp only [bernWeight, hcard_ins, hS_ins, hsub, hint, haB, ↓reduceIte, pow_succ]
        ring
    rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1,
      ← Finset.mul_sum, ← Finset.mul_sum, ih]
    by_cases haB : a ∈ B
    · have hint : (insert a A') ∩ B = insert a (A' ∩ B) := Finset.insert_inter_of_mem haB
      have haAB : a ∉ A' ∩ B := fun h ↦ ha (Finset.mem_inter.mp h).1
      rw [hint, Finset.card_insert_of_notMem haAB, pow_succ]
      simp only [haB, ↓reduceIte]
      ring
    · have hint : (insert a A') ∩ B = A' ∩ B := Finset.insert_inter_of_notMem haB
      rw [hint]
      simp only [haB, ↓reduceIte]
      ring

/-- The total `bernWeight` over `A.powerset` is `1`. -/
lemma sum_bernWeight {α : Type*} [DecidableEq α] (A : Finset α) (p : ℝ) :
    ∑ S ∈ A.powerset, bernWeight A p S = 1 := by
  have h := sum_bernWeight_mul_pow_inter A ∅ p 1
  simpa using h

/-- Elementary rational-power bound `(2 : ℝ) ≤ Real.exp (3 / 4)` without logarithms. -/
lemma two_le_exp_three_quarters : (2 : ℝ) ≤ Real.exp (3 / 4) := by
  have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
    have := Real.add_one_le_exp (1 / 8 : ℝ)
    linarith
  have hpow : ((9 / 8 : ℝ) ^ 6) ≤ (Real.exp (1 / 8)) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  have hexp6 : (Real.exp (1 / 8)) ^ 6 = Real.exp (3 / 4) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hnum : (2 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 := by norm_num
  linarith

lemma exp_neg_le_half_pow {x : ℝ} {r : ℕ} (hr : (r : ℝ) ≤ x) :
    Real.exp (- x) ≤ (1 / 2 : ℝ) ^ r := by
  have hmono : Real.exp (- x) ≤ Real.exp (- (r : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2
  have hexp_r : Real.exp (- (r : ℝ)) = ((Real.exp 1)⁻¹) ^ r := by
    rw [← Real.exp_neg, show -(r : ℝ) = (r : ℝ) * (-1) by ring, Real.exp_nat_mul]
  rw [hexp_r] at hmono
  exact hmono.trans (pow_le_pow_left₀ (by positivity) hinv r)

lemma exp_le_two_pow_two_mul {x : ℝ} {m : ℕ} (hm : x ≤ (m : ℝ)) :
    Real.exp x ≤ (2 : ℝ) ^ (2 * m) := by
  have hmono : Real.exp x ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hm
  have hexp4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
  have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul]
    simp
  calc
    Real.exp x ≤ Real.exp (m : ℝ) := hmono
    _ = (Real.exp 1) ^ m := hexp_m
    _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hexp4 m
    _ = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

/-- Classical filter of `A.powerset` by `Bad`, canonicalizing `DecidablePred` so nested
existential/boolean predicates never trigger `DecidablePred` diamonds in `whnf`. -/
noncomputable def badSubsets {α : Type*} (A : Finset α) (Bad : Finset α → Prop) :
    Finset (Finset α) :=
  @Finset.filter (Finset α) Bad (fun S ↦ Classical.propDecidable (Bad S)) A.powerset

@[simp]
lemma mem_badSubsets {α : Type*} {A : Finset α} {Bad : Finset α → Prop} {S : Finset α} :
    S ∈ badSubsets A Bad ↔ S ∈ A.powerset ∧ Bad S := by
  unfold badSubsets
  exact @Finset.mem_filter _ _ (fun S ↦ Classical.propDecidable (Bad S)) _ _

lemma badSubsets_subset {α : Type*} (A : Finset α) (Bad : Finset α → Prop) :
    badSubsets A Bad ⊆ A.powerset := by
  intro S hS
  exact (mem_badSubsets.mp hS).1

/-- **Chernoff Lower Tail (`c = 1 / 2`)**:
For `B ⊆ A`, `0 ≤ p ≤ 1`, `μ = p * B.card`, `(T : ℝ) ≤ μ / 2`, and `(r : ℝ) ≤ μ / 8`,
the weight of `S ⊆ A` with `(S ∩ B).card ≤ T` is at most `(1 / 2) ^ r`. -/
lemma chernoff_lower_tail {α : Type*} [DecidableEq α] {A B : Finset α} (hBA : B ⊆ A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {T r : ℕ} (hT : (T : ℝ) ≤ p * (B.card : ℝ) / 2)
    (hr : (r : ℝ) ≤ p * (B.card : ℝ) / 8) :
    ∑ S ∈ badSubsets A (fun S ↦ (S ∩ B).card ≤ T), bernWeight A p S ≤
      (1 / 2 : ℝ) ^ r := by
  set μ := p * (B.card : ℝ)
  have hAB : A ∩ B = B := Finset.inter_eq_right.mpr hBA
  have hmgf := sum_bernWeight_mul_pow_inter A B p (1 / 2)
  rw [hAB] at hmgf
  have hmarkov :
      (1 / 2 : ℝ) ^ T *
        ∑ S ∈ badSubsets A (fun S ↦ (S ∩ B).card ≤ T), bernWeight A p S ≤
      (1 - p / 2) ^ B.card := by
    rw [Finset.mul_sum]
    calc
      ∑ S ∈ badSubsets A (fun S ↦ (S ∩ B).card ≤ T),
          (1 / 2 : ℝ) ^ T * bernWeight A p S
        ≤ ∑ S ∈ badSubsets A (fun S ↦ (S ∩ B).card ≤ T),
            bernWeight A p S * (1 / 2 : ℝ) ^ (S ∩ B).card := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hle : (S ∩ B).card ≤ T := (mem_badSubsets.mp hS).2
          have hpow : (1 / 2 : ℝ) ^ T ≤ (1 / 2 : ℝ) ^ (S ∩ B).card :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
          have hw := bernWeight_nonneg A hp0 hp1 S
          nlinarith
      _ ≤ ∑ S ∈ A.powerset, bernWeight A p S * (1 / 2 : ℝ) ^ (S ∩ B).card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (badSubsets_subset _ _) fun S _ _ ↦ ?_
          have hw := bernWeight_nonneg A hp0 hp1 S
          positivity
      _ = (p * (1 / 2) + (1 - p)) ^ B.card := hmgf
      _ = (1 - p / 2) ^ B.card := by ring_nf
  have h1p2_exp : (1 - p / 2) ^ B.card ≤ Real.exp (- μ / 2) := by
    have hstep : 1 - p / 2 ≤ Real.exp (- p / 2) := by
      have := Real.add_one_le_exp (- p / 2)
      linarith
    have hnn : 0 ≤ 1 - p / 2 := by linarith
    calc
      (1 - p / 2) ^ B.card ≤ (Real.exp (- p / 2)) ^ B.card :=
        pow_le_pow_left₀ hnn hstep B.card
      _ = Real.exp (- μ / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        simp [μ]
        ring
  have h2T_exp : (2 : ℝ) ^ T ≤ Real.exp ((3 / 4 : ℝ) * (T : ℝ)) := by
    calc
      (2 : ℝ) ^ T ≤ (Real.exp (3 / 4)) ^ T :=
        pow_le_pow_left₀ (by norm_num) two_le_exp_three_quarters T
      _ = Real.exp ((3 / 4 : ℝ) * (T : ℝ)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
  have hprod :
      ∑ S ∈ badSubsets A (fun S ↦ (S ∩ B).card ≤ T), bernWeight A p S ≤
        (2 : ℝ) ^ T * Real.exp (- μ / 2) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
    have hcancel : (2 : ℝ) ^ T * (1 / 2 : ℝ) ^ T = 1 := by
      rw [← mul_pow]
      norm_num
    have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans h1p2_exp) (le_of_lt hpos)
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  calc
    ∑ S ∈ badSubsets A (fun S ↦ (S ∩ B).card ≤ T), bernWeight A p S
      ≤ (2 : ℝ) ^ T * Real.exp (- μ / 2) := hprod
    _ ≤ Real.exp ((3 / 4 : ℝ) * (T : ℝ)) * Real.exp (- μ / 2) :=
        mul_le_mul_of_nonneg_right h2T_exp (le_of_lt (Real.exp_pos _))
    _ = Real.exp ((3 / 4 : ℝ) * (T : ℝ) - μ / 2) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (- (μ / 8)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ ≤ (1 / 2 : ℝ) ^ r := exp_neg_le_half_pow hr

/-- **Chernoff Upper Tail (`c = 2 ^ d`)**:
For `B ⊆ A`, `0 ≤ p ≤ 1`, `1 ≤ d`, `((2 ^ d : ℝ) - 1) * p * B.card ≤ m`, and
`2 * m + r ≤ d * T`, the weight of `S ⊆ A` with `T ≤ (S ∩ B).card` is at most `(1 / 2) ^ r`. -/
lemma chernoff_upper_tail_dyadic {α : Type*} [DecidableEq α] {A B : Finset α} (hBA : B ⊆ A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {d m T r : ℕ} (hd : 1 ≤ d)
    (hm : ((2 : ℝ) ^ d - 1) * p * (B.card : ℝ) ≤ (m : ℝ))
    (hr : 2 * m + r ≤ d * T) :
    ∑ S ∈ badSubsets A (fun S ↦ T ≤ (S ∩ B).card), bernWeight A p S ≤
      (1 / 2 : ℝ) ^ r := by
  let c : ℝ := (2 : ℝ) ^ d
  have hc_ge_two : (2 : ℝ) ≤ c := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    simpa [c] using this
  have hc_ge_one : (1 : ℝ) ≤ c := by linarith
  have hAB : A ∩ B = B := Finset.inter_eq_right.mpr hBA
  have hmgf := sum_bernWeight_mul_pow_inter A B p c
  rw [hAB] at hmgf
  have hmarkov :
      c ^ T * ∑ S ∈ badSubsets A (fun S ↦ T ≤ (S ∩ B).card), bernWeight A p S ≤
        (1 + (c - 1) * p) ^ B.card := by
    rw [Finset.mul_sum]
    calc
      ∑ S ∈ badSubsets A (fun S ↦ T ≤ (S ∩ B).card), c ^ T * bernWeight A p S
        ≤ ∑ S ∈ badSubsets A (fun S ↦ T ≤ (S ∩ B).card),
            bernWeight A p S * c ^ (S ∩ B).card := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hle : T ≤ (S ∩ B).card := (mem_badSubsets.mp hS).2
          have hpow : c ^ T ≤ c ^ (S ∩ B).card := pow_le_pow_right₀ hc_ge_one hle
          have hw := bernWeight_nonneg A hp0 hp1 S
          nlinarith
      _ ≤ ∑ S ∈ A.powerset, bernWeight A p S * c ^ (S ∩ B).card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (badSubsets_subset _ _) fun S _ _ ↦ ?_
          have hw := bernWeight_nonneg A hp0 hp1 S
          positivity
      _ = (p * c + (1 - p)) ^ B.card := hmgf
      _ = (1 + (c - 1) * p) ^ B.card := by ring_nf
  have hexp_bound : (1 + (c - 1) * p) ^ B.card ≤ (2 : ℝ) ^ (2 * m) := by
    have hstep : 1 + (c - 1) * p ≤ Real.exp ((c - 1) * p) := by
      have := Real.add_one_le_exp ((c - 1) * p)
      linarith
    have hnn : 0 ≤ 1 + (c - 1) * p := by nlinarith
    calc
      (1 + (c - 1) * p) ^ B.card ≤ (Real.exp ((c - 1) * p)) ^ B.card :=
        pow_le_pow_left₀ hnn hstep B.card
      _ = Real.exp (((2 : ℝ) ^ d - 1) * p * (B.card : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        simp [c]
        ring
      _ ≤ (2 : ℝ) ^ (2 * m) := exp_le_two_pow_two_mul hm
  have hcT : c ^ T = (2 : ℝ) ^ (d * T) := by
    simp [c, ← pow_mul]
  rw [hcT] at hmarkov
  have hsum_le :
      (2 : ℝ) ^ (d * T) *
        ∑ S ∈ badSubsets A (fun S ↦ T ≤ (S ∩ B).card), bernWeight A p S ≤
      (2 : ℝ) ^ (2 * m) :=
    hmarkov.trans hexp_bound
  have hpow_le : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (d * T) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hr
  have h2dT_pos : (0 : ℝ) < (2 : ℝ) ^ (d * T) := by positivity
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hkey :
      (2 : ℝ) ^ r *
        ∑ S ∈ badSubsets A (fun S ↦ T ≤ (S ∩ B).card), bernWeight A p S ≤ 1 := by
    have hmul :
        (2 : ℝ) ^ (d * T) *
          ((2 : ℝ) ^ r *
            ∑ S ∈ badSubsets A (fun S ↦ T ≤ (S ∩ B).card), bernWeight A p S) ≤
        (2 : ℝ) ^ (d * T) * 1 := by
      calc
        (2 : ℝ) ^ (d * T) *
            ((2 : ℝ) ^ r *
              ∑ S ∈ badSubsets A (fun S ↦ T ≤ (S ∩ B).card), bernWeight A p S)
          = (2 : ℝ) ^ r *
              ((2 : ℝ) ^ (d * T) *
                ∑ S ∈ badSubsets A (fun S ↦ T ≤ (S ∩ B).card), bernWeight A p S) := by ring
        _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_left hsum_le (le_of_lt h2r_pos)
        _ = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ r := by ring
        _ ≤ (2 : ℝ) ^ (d * T) := hpow_le
        _ = (2 : ℝ) ^ (d * T) * 1 := by ring
    exact le_of_mul_le_mul_left hmul h2dT_pos
  have hcancel : (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  have hmul_half := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r)
  rwa [← mul_assoc, hcancel, one_mul, mul_one] at hmul_half

/-- Probabilistic method existence principle: if the total `bernWeight` of `Bad` subsets of `A`
is strictly less than `1`, there exists `S ⊆ A` satisfying `¬ Bad S`. -/
lemma exists_subset_of_sum_bad_lt_one {α : Type*} [DecidableEq α] (A : Finset α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Bad : Finset α → Prop)
    (hbad : ∑ S ∈ badSubsets A Bad, bernWeight A p S < 1) :
    ∃ S : Finset α, S ⊆ A ∧ ¬ Bad S := by
  have _ := hp0
  have _ := hp1
  by_contra hno
  push Not at hno
  have hall : badSubsets A Bad = A.powerset := by
    ext S
    simp only [mem_badSubsets, Finset.mem_powerset, and_iff_left_iff_imp]
    exact hno S
  rw [hall, sum_bernWeight A p] at hbad
  linarith

/-- Binary union bound helper for `bernWeight` on `A.powerset`. -/
lemma sum_bernWeight_or_bad_le {α : Type*} [DecidableEq α] (A : Finset α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Bad₁ Bad₂ : Finset α → Prop) :
    ∑ S ∈ badSubsets A (fun S ↦ Bad₁ S ∨ Bad₂ S), bernWeight A p S ≤
      ∑ S ∈ badSubsets A Bad₁, bernWeight A p S +
        ∑ S ∈ badSubsets A Bad₂, bernWeight A p S := by
  let F₁ := badSubsets A Bad₁
  let F₂ := badSubsets A Bad₂
  have hsub : badSubsets A (fun S ↦ Bad₁ S ∨ Bad₂ S) = F₁ ∪ F₂ := by
    ext S
    simp [F₁, F₂, Finset.mem_union, and_or_left]
  rw [hsub]
  have hu := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := bernWeight A p)
  have hinter_nn : 0 ≤ ∑ S ∈ F₁ ∩ F₂, bernWeight A p S :=
    Finset.sum_nonneg fun S _ ↦ bernWeight_nonneg A hp0 hp1 S
  linarith

/-- Union bound helper for `bernWeight` over an indexed family of bad events on `A.powerset`. -/
lemma sum_bernWeight_biUnion_bad_le {α ι : Type*} [DecidableEq α] [DecidableEq ι] (A : Finset α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset ι) (Bad : ι → Finset α → Prop) :
    ∑ S ∈ badSubsets A (fun S ↦ ∃ i ∈ I, Bad i S), bernWeight A p S ≤
      ∑ i ∈ I, ∑ S ∈ badSubsets A (Bad i), bernWeight A p S := by
  induction I using Finset.induction_on with
  | empty =>
    have hempty : badSubsets A (fun S ↦ ∃ i ∈ (∅ : Finset ι), Bad i S) = ∅ := by
      ext S
      simp
    rw [hempty]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq :
        badSubsets A (fun S ↦ ∃ i ∈ insert a s, Bad i S) =
          badSubsets A (fun S ↦ Bad a S ∨ ∃ i ∈ s, Bad i S) := by
      ext S
      simp
    rw [heq]
    have hor := sum_bernWeight_or_bad_le A hp0 hp1 (Bad a) (fun S ↦ ∃ i ∈ s, Bad i S)
    exact hor.trans (add_le_add le_rfl ih)

/-- Cardinality bound `(powersetCard v univ).card < 2 ^ ((k + 1) * v)` for `1 ≤ v` and
`n = Fintype.card V < 2 ^ (k + 1)`. -/
lemma card_powersetCard_univ_lt {V : Type*} [Fintype V] {k v : ℕ}
    (hn : Fintype.card V < 2 ^ (k + 1)) (hv : 1 ≤ v) :
    (Finset.powersetCard v (Finset.univ : Finset V)).card < 2 ^ ((k + 1) * v) := by
  rw [Finset.card_powersetCard, Finset.card_univ]
  have hchoose : (Fintype.card V).choose v ≤ (Fintype.card V) ^ v := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow (Fintype.card V) v)
  have hlt : (Fintype.card V) ^ v < (2 ^ (k + 1)) ^ v :=
    Nat.pow_lt_pow_left hn (by omega)
  rw [← Nat.pow_mul] at hlt
  exact lt_of_le_of_lt hchoose hlt

/-- Linear-vs-exponential helper: for `8 ≤ m`, `8 * m + 32 ≤ 2 ^ m`. -/
lemma eight_mul_add_le_two_pow {m : ℕ} (hm : 8 ≤ m) : 8 * m + 32 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    omega

/-- Geometric series bound `∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 5) ≤ 1 / 16`. -/
lemma sum_range_half_pow_add_five_le (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 5) ≤ 1 / 16 := by
  suffices h : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 - (1 / 2 : ℝ) ^ m by
    have hpull : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 5) =
        (1 / 16 : ℝ) * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show i + 5 = 4 + (i + 1) by omega, pow_add]
      norm_num
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    rw [hpull]
    linarith
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hpow : (1 / 2 : ℝ) ^ (d + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d := by
      rw [pow_succ']
    linarith

/- Section 2: Sparse Cut-Dense Slice Sampling, Fair-Coin Split, and Cycle Decomposition -/

open scoped Classical in
/-- Spanning subgraph of `G` retaining only edges in `E`. -/
noncomputable def graphOfEdges {V : Type*} (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    SimpleGraph V where
  Adj a b := G.Adj a b ∧ s(a, b) ∈ E
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun a h ↦ G.loopless.irrefl a h.1⟩

@[simp]
lemma graphOfEdges_adj {V : Type*} (G : SimpleGraph V) (E : Finset (Sym2 V)) (a b : V) :
    (graphOfEdges G E).Adj a b ↔ G.Adj a b ∧ s(a, b) ∈ E := Iff.rfl

lemma graphOfEdges_le {V : Type*} (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    graphOfEdges G E ≤ G :=
  fun _ _ h ↦ h.1

open scoped Classical in
lemma edgeFinset_graphOfEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) :
    (graphOfEdges G E).edgeFinset = E := by
  ext e
  induction e with
  | h a b =>
    rw [mem_edgeFinset, mem_edgeSet, graphOfEdges_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_edgeFinset.mp (hE h), h⟩⟩

open scoped Classical in
/-- Unordered edges of `G` with both endpoints in `X`. -/
noncomputable def inducedEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ X)

open scoped Classical in
lemma card_inducedEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    (inducedEdges G X).card = inducedEdgeCount G X := rfl

open scoped Classical in
lemma two_mul_card_inducedEdges_le {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    2 * (inducedEdges G X).card ≤ X.card * X.card := by
  let f1 : Sym2 V → V × V := Quot.out
  let f2 : Sym2 V → V × V := fun e ↦ (Quot.out e).swap
  have hout : ∀ e : Sym2 V, s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq
  have hinj1 : Function.Injective f1 := by
    intro e₁ e₂ hEq
    change Quot.out e₁ = Quot.out e₂ at hEq
    rw [← hout e₁, ← hout e₂, hEq]
  have hinj2 : Function.Injective f2 := by
    intro e₁ e₂ hEq
    have hsw : Quot.out e₁ = Quot.out e₂ := Prod.swap_inj.mp hEq
    exact hinj1 hsw
  let I1 := (inducedEdges G X).image f1
  let I2 := (inducedEdges G X).image f2
  have hdisj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp hp2
    have he12 : e₁ = e₂ := by
      rw [← hout e₁, ← hout e₂]
      have h1 : (f1 e₁).1 = (Quot.out e₂).2 := congrArg Prod.fst heq.symm
      have h2 : (f1 e₁).2 = (Quot.out e₂).1 := congrArg Prod.snd heq.symm
      change s((f1 e₁).1, (f1 e₁).2) = _
      rw [h1, h2, Sym2.eq_swap]
    subst he12
    have hadj : G.Adj (Quot.out e₁).1 (Quot.out e₁).2 := by
      rw [← G.mem_edgeSet, hout e₁]
      exact mem_edgeFinset.mp (Finset.filter_subset _ _ he₁)
    have hsame : (Quot.out e₁).1 = (Quot.out e₁).2 := congrArg Prod.fst heq.symm
    exact hadj.ne hsame
  have hsub : I1 ∪ I2 ⊆ X ×ˢ X := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp1
      have hmem := (Finset.mem_filter.mp he).2
      have hm1 : (Quot.out e).1 ∈ e := by
        have h0 := Sym2.mem_mk_left (Quot.out e).1 (Quot.out e).2
        rwa [hout e] at h0
      have hm2 : (Quot.out e).2 ∈ e := by
        have h0 := Sym2.mem_mk_right (Quot.out e).1 (Quot.out e).2
        rwa [hout e] at h0
      exact Finset.mem_product.mpr ⟨hmem _ hm1, hmem _ hm2⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp2
      have hmem := (Finset.mem_filter.mp he).2
      have hm1 : (Quot.out e).1 ∈ e := by
        have h0 := Sym2.mem_mk_left (Quot.out e).1 (Quot.out e).2
        rwa [hout e] at h0
      have hm2 : (Quot.out e).2 ∈ e := by
        have h0 := Sym2.mem_mk_right (Quot.out e).1 (Quot.out e).2
        rwa [hout e] at h0
      exact Finset.mem_product.mpr ⟨hmem _ hm2, hmem _ hm1⟩
  have hcard_u : (I1 ∪ I2).card = 2 * (inducedEdges G X).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2]
    ring
  calc
    2 * (inducedEdges G X).card = (I1 ∪ I2).card := hcard_u.symm
    _ ≤ (X ×ˢ X).card := Finset.card_le_card hsub
    _ = X.card * X.card := Finset.card_product X X

open scoped Classical in
lemma inducedEdgeCount_graphOfEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) (X : Finset V) :
    inducedEdgeCount (graphOfEdges G E) X = (E ∩ inducedEdges G X).card := by
  unfold inducedEdgeCount inducedEdges
  have heq : (graphOfEdges G E).edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ X) =
      E ∩ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ X) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter, edgeFinset_graphOfEdges hE]
    exact ⟨fun ⟨he, hx⟩ ↦ ⟨he, hE he, hx⟩, fun ⟨he, _, hx⟩ ↦ ⟨he, hx⟩⟩
  rw [heq]

open scoped Classical in
/-- Unordered edges of `G` with one endpoint in `X` and the other outside `X`. -/
noncomputable def cutEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ (∃ x ∈ X, x ∈ e) ∧ (∃ y ∉ X, y ∈ e))

open scoped Classical in
lemma card_cutEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    (cutEdges G X).card = cutEdgeCount G X := by
  symm
  unfold cutEdgeCount cutEdges
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    exact ⟨hp.2, ⟨p.1, hp.1.1, Sym2.mem_mk_left _ _⟩, ⟨p.2, hp.1.2, Sym2.mem_mk_right _ _⟩⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact False.elim (hp₂.1.2 (h1 ▸ hp₁.1.1))
  · intro e he
    simp only [Finset.mem_filter, mem_edgeFinset] at he
    rcases he with ⟨heG, ⟨x, hxX, hxe⟩, ⟨y, hyX, hye⟩⟩
    induction e with
    | h a b =>
      rw [mem_edgeSet] at heG
      by_cases haX : a ∈ X
      · have hbX : b ∉ X := by
          rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact False.elim (hyX haX)
          · exact hyX
        refine ⟨(a, b), ?_, rfl⟩
        simp [haX, hbX, heG]
      · have hbX : b ∈ X := by
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact False.elim (haX hxX)
          · exact hxX
        refine ⟨(b, a), ?_, Sym2.eq_swap⟩
        simp [haX, hbX, heG.symm]

open scoped Classical in
lemma cutEdgeCount_graphOfEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) (X : Finset V) :
    cutEdgeCount (graphOfEdges G E) X = (E ∩ cutEdges G X).card := by
  rw [← card_cutEdges]
  unfold cutEdges
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_inter, edgeFinset_graphOfEdges hE]
  exact ⟨fun ⟨he, hx⟩ ↦ ⟨he, hE he, hx⟩, fun ⟨he, _, hx⟩ ↦ ⟨he, hx⟩⟩

open scoped Classical in
lemma cutEdgeCount_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    cutEdgeCount G (Finset.univ \ X) = cutEdgeCount G X := by
  rw [← card_cutEdges, ← card_cutEdges]
  congr 1
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    not_not]
  tauto

/-- Fair-coin complement symmetry: `S ↦ A \ S` preserves `bernWeight A (1 / 2)` on `A.powerset`. -/
lemma sum_bernWeight_half_compl_bad {α : Type*} [DecidableEq α]
    (A : Finset α) (Bad : Finset α → Prop) :
    ∑ S ∈ badSubsets A (fun S ↦ Bad (A \ S)), bernWeight A (1 / 2) S =
      ∑ T ∈ badSubsets A Bad, bernWeight A (1 / 2) T := by
  refine Finset.sum_bij (fun S _ ↦ A \ S) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_badSubsets, Finset.mem_powerset] at hS ⊢
    exact ⟨Finset.sdiff_subset, hS.2⟩
  · intro S₁ hS₁ S₂ hS₂ hEq
    have h1 : S₁ ⊆ A := Finset.mem_powerset.mp (mem_badSubsets.mp hS₁).1
    have h2 : S₂ ⊆ A := Finset.mem_powerset.mp (mem_badSubsets.mp hS₂).1
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, hEq]
  · intro T hT
    have hTA : T ⊆ A := Finset.mem_powerset.mp (mem_badSubsets.mp hT).1
    refine ⟨A \ T, ?_, Finset.sdiff_sdiff_eq_self hTA⟩
    simp only [mem_badSubsets, Finset.mem_powerset]
    rw [Finset.sdiff_sdiff_eq_self hTA]
    exact ⟨Finset.sdiff_subset, (mem_badSubsets.mp hT).2⟩
  · intro S hS
    have hSA : S ⊆ A := Finset.mem_powerset.mp (mem_badSubsets.mp hS).1
    have hcard : (A \ S).card = A.card - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSA]
    have hle : S.card ≤ A.card := Finset.card_le_card hSA
    have hsub : A.card - (A.card - S.card) = S.card := by omega
    simp only [bernWeight, hcard, hsub]
    norm_num
    rw [← pow_add, ← pow_add]
    congr 1
    omega

open scoped Classical in
/-- Layered union bound over `i ∈ range M` and `X ∈ powersetCard (i + 1) univ`. -/
lemma sum_bernWeight_layers_le {V α : Type*} [Fintype V] [DecidableEq α]
    (A : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (hn_lt_pow : Fintype.card V < 2 ^ (k + 1))
    (M : ℕ) (BadX : Finset V → Finset α → Prop)
    (hbound : ∀ i < M, ∀ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
      ∑ E ∈ badSubsets A (BadX X), bernWeight A p E ≤
        (1 / 2 : ℝ) ^ ((k + 2) * (i + 1) + 4)) :
    ∑ E ∈ badSubsets A (fun E ↦
        ∃ i ∈ Finset.range M, ∃ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
          BadX X E),
      bernWeight A p E ≤ 1 / 16 := by
  have h1 := sum_bernWeight_biUnion_bad_le A hp0 hp1 (Finset.range M)
    (fun i E ↦ ∃ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V), BadX X E)
  have h2 : ∑ i ∈ Finset.range M,
      ∑ E ∈ badSubsets A
        (fun E ↦ ∃ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V), BadX X E),
        bernWeight A p E ≤
      ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i + 5) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < M := Finset.mem_range.mp hi
    have hbi := sum_bernWeight_biUnion_bad_le A hp0 hp1
      (Finset.powersetCard (i + 1) (Finset.univ : Finset V)) BadX
    have hcard_lt := card_powersetCard_univ_lt hn_lt_pow (v := i + 1) (by omega)
    have hcard_r : ((Finset.powersetCard (i + 1) (Finset.univ : Finset V)).card : ℝ) ≤
        (2 : ℝ) ^ ((k + 1) * (i + 1)) := by
      exact_mod_cast le_of_lt hcard_lt
    have hsum_X : ∑ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
        ∑ E ∈ badSubsets A (BadX X), bernWeight A p E ≤
        ((Finset.powersetCard (i + 1) (Finset.univ : Finset V)).card : ℝ) *
          (1 / 2 : ℝ) ^ ((k + 2) * (i + 1) + 4) := by
      calc
        ∑ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
            ∑ E ∈ badSubsets A (BadX X), bernWeight A p E
          ≤ ∑ _X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
              (1 / 2 : ℝ) ^ ((k + 2) * (i + 1) + 4) :=
            Finset.sum_le_sum fun X hX ↦ hbound i hi_lt X hX
        _ = ((Finset.powersetCard (i + 1) (Finset.univ : Finset V)).card : ℝ) *
              (1 / 2 : ℝ) ^ ((k + 2) * (i + 1) + 4) := by simp
    have hpow_cancel : (2 : ℝ) ^ ((k + 1) * (i + 1)) * (1 / 2 : ℝ) ^ ((k + 2) * (i + 1) + 4) =
        (1 / 2 : ℝ) ^ (i + 5) := by
      have hsplit : (k + 2) * (i + 1) + 4 = (k + 1) * (i + 1) + (i + 5) := by ring
      rw [hsplit, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    exact hbi.trans (hsum_X.trans ((mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans
      (le_of_eq hpow_cancel)))
  exact h1.trans (h2.trans (sum_range_half_pow_add_five_le M))

open scoped Classical in
/-- **Step A**: Sample a sparse, cut-dense subgraph `Γ ≤ G` using edge probability `1 / 2 ^ (k / 64)`. -/
lemma exists_sparse_cutDense_slice {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      X.card * (Fintype.card V - X.card) ≤
        2 ^ (Nat.log 2 (Fintype.card V) / 32) * cutEdgeCount G X) :
    ∃ Γ : SimpleGraph V, Γ ≤ G ∧
      (∀ X : Finset V, 1 ≤ X.card →
        inducedEdgeCount Γ X ≤
          256 * (X.card * X.card / 2 ^ (Nat.log 2 X.card / 64)) + 256 * X.card) ∧
      (∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
        2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
              Nat.log 2 (Fintype.card V) / 64 - 2) * X.card ≤ cutEdgeCount Γ X) := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  have hn_pos : 0 < n := by
    by_contra h0
    have hz : n = 0 := by omega
    simp [k, hz] at hk
  have hn_ge_pow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_pow : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  let A := G.edgeFinset
  let p : ℝ := 1 / (2 : ℝ) ^ (k / 64)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  let T_sp : ℕ → ℕ := fun v ↦ 256 * (v * v / 2 ^ (Nat.log 2 v / 64)) + 256 * v + 1
  let BadSpX : Finset V → Finset (Sym2 V) → Prop := fun X E ↦
    T_sp X.card ≤ (E ∩ inducedEdges G X).card
  let T_cut : ℕ → ℕ := fun v ↦ 2 ^ (k - k / 32 - k / 64 - 2) * v
  let BadCutX : Finset V → Finset (Sym2 V) → Prop := fun X E ↦
    (E ∩ cutEdges G X).card ≤ T_cut X.card
  let BadSp : Finset (Sym2 V) → Prop := fun E ↦
    ∃ i ∈ Finset.range n, ∃ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V), BadSpX X E
  let BadCut : Finset (Sym2 V) → Prop := fun E ↦
    ∃ i ∈ Finset.range (n / 2), ∃ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
      BadCutX X E
  -- Bound weight of `BadSpX X` for each `X` of size `v = i + 1`.
  have hBadSpX_le : ∀ (i : ℕ), i < n → ∀ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
      ∑ E ∈ badSubsets A (BadSpX X), bernWeight A p E ≤
        (1 / 2 : ℝ) ^ ((k + 2) * (i + 1) + 4) := by
    intro i hi X hX
    set v := i + 1
    have hv_card : X.card = v := (Finset.mem_powersetCard.mp hX).2
    have hv1 : 1 ≤ v := by omega
    have hvn : v ≤ n := by omega
    set j := Nat.log 2 v
    have hj_le_k : j ≤ k := Nat.log_mono_right hvn
    let d := k / 64 - j / 64 + 1
    have hd1 : 1 ≤ d := by omega
    let q_v := v * v / 2 ^ (j / 64)
    let m := q_v + 1
    let r := (k + 2) * v + 4
    have hBA : inducedEdges G X ⊆ A := Finset.filter_subset _ _
    have hm_bound :
        ((2 : ℝ) ^ d - 1) * p * ((inducedEdges G X).card : ℝ) ≤ (m : ℝ) := by
      have h2B : 2 * (inducedEdges G X).card ≤ v * v := by
        simpa [hv_card] using two_mul_card_inducedEdges_le G X
      have h2B_r : ((inducedEdges G X).card : ℝ) ≤ ((v * v : ℕ) : ℝ) / 2 := by
        have : (2 : ℝ) * ((inducedEdges G X).card : ℝ) ≤ ((v * v : ℕ) : ℝ) := by exact_mod_cast h2B
        linarith
      have hjk : j / 64 ≤ k / 64 := Nat.div_le_div_right hj_le_k
      have hd_eq : (2 : ℝ) ^ d * p = 2 / (2 : ℝ) ^ (j / 64) := by
        dsimp [d, p]
        have hsplit : (2 : ℝ) ^ (k / 64) = (2 : ℝ) ^ (k / 64 - j / 64) * (2 : ℝ) ^ (j / 64) := by
          rw [← pow_add, Nat.sub_add_cancel hjk]
        rw [pow_succ, hsplit]
        field_simp
      have hle1 : ((2 : ℝ) ^ d - 1) * p * ((inducedEdges G X).card : ℝ) ≤
          (2 : ℝ) ^ d * p * (((v * v : ℕ) : ℝ) / 2) := by
        have h1 : ((2 : ℝ) ^ d - 1) * p ≤ (2 : ℝ) ^ d * p := by nlinarith
        have h2 : 0 ≤ ((2 : ℝ) ^ d - 1) * p := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          nlinarith
        exact mul_le_mul h1 h2B_r (Nat.cast_nonneg _) (by positivity)
      have hle2 : (2 : ℝ) ^ d * p * (((v * v : ℕ) : ℝ) / 2) =
          ((v * v : ℕ) : ℝ) / (2 : ℝ) ^ (j / 64) := by
        rw [hd_eq]
        ring
      have hdiv_le : ((v * v : ℕ) : ℝ) / (2 : ℝ) ^ (j / 64) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hnat : v * v < (q_v + 1) * 2 ^ (j / 64) := by
          have hmod := Nat.div_add_mod (v * v) (2 ^ (j / 64))
          have hlt := Nat.mod_lt (v * v) (by positivity : 0 < 2 ^ (j / 64))
          dsimp [q_v]
          nlinarith
        exact_mod_cast le_of_lt hnat
      linarith
    have hr_bound : 2 * m + r ≤ d * T_sp v := by
      change 2 * (q_v + 1) + ((k + 2) * v + 4) ≤ d * (256 * q_v + 256 * v + 1)
      by_cases hj_half : j ≤ k / 2
      · have hj64 : j / 64 ≤ k / 128 := by omega
        have hd_ge : k / 128 + 1 ≤ d := by omega
        have hk256 : k + 6 ≤ (k / 128 + 1) * 256 := by omega
        have hdv : (k + 6) * v ≤ d * (256 * v) := by
          calc
            (k + 6) * v ≤ ((k / 128 + 1) * 256) * v := Nat.mul_le_mul_right v hk256
            _ = (k / 128 + 1) * (256 * v) := by ring
            _ ≤ d * (256 * v) := Nat.mul_le_mul_right _ hd_ge
        have hdq : 2 * q_v ≤ d * (256 * q_v) := by
          calc
            2 * q_v ≤ 1 * (256 * q_v) := by omega
            _ ≤ d * (256 * q_v) := Nat.mul_le_mul_right _ hd1
        nlinarith
      · have hj_gt : k / 2 < j := by omega
        have hv_pow : 2 ^ j ≤ v := Nat.pow_log_le_self 2 (by omega)
        have hm8 : 8 ≤ j - j / 64 := by omega
        have hexp_k : k + 10 ≤ 2 ^ (j - j / 64) := by
          have h8 := eight_mul_add_le_two_pow hm8
          have hk_le : k + 10 ≤ 8 * (j - j / 64) + 32 := by omega
          exact hk_le.trans h8
        have hq_ge : (k + 10) * v ≤ q_v := by
          have hsplit : 2 ^ j = 2 ^ (j - j / 64) * 2 ^ (j / 64) := by
            rw [← pow_add]
            congr 1
            omega
          have hv_mul : (k + 10) * 2 ^ (j / 64) ≤ v := by
            calc
              (k + 10) * 2 ^ (j / 64) ≤ 2 ^ (j - j / 64) * 2 ^ (j / 64) :=
                Nat.mul_le_mul_right _ hexp_k
              _ = 2 ^ j := hsplit.symm
              _ ≤ v := hv_pow
          have hvv : ((k + 10) * v) * 2 ^ (j / 64) ≤ v * v := by
            calc
              ((k + 10) * v) * 2 ^ (j / 64) = v * ((k + 10) * 2 ^ (j / 64)) := by ring
              _ ≤ v * v := Nat.mul_le_mul_left v hv_mul
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr hvv
        have h1T : 256 * q_v + 256 * v + 1 ≤ d * (256 * q_v + 256 * v + 1) :=
          Nat.le_mul_of_pos_left _ hd1
        have hkv6 : (k + 2) * v + 6 ≤ q_v := by
          have h8v : 8 ≤ 8 * v := by omega
          have hlin : (k + 2) * v + 6 ≤ (k + 10) * v := by
            have : (k + 10) * v = (k + 2) * v + 8 * v := by ring
            omega
          exact hlin.trans hq_ge
        have hstep1 : 2 * (q_v + 1) + ((k + 2) * v + 4) ≤ 256 * q_v + 256 * v + 1 := by
          generalize q_v = Q at hkv6 ⊢
          omega
        exact hstep1.trans h1T
    have hch := chernoff_upper_tail_dyadic hBA hp0 hp1 hd1 hm_bound hr_bound
    simpa [BadSpX, hv_card, v, r] using hch
  -- Bound weight of `BadCutX X` for each `X` of size `v = i + 1 ≤ n / 2`.
  have hBadCutX_le : ∀ (i : ℕ), i < n / 2 →
      ∀ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
        ∑ E ∈ badSubsets A (BadCutX X), bernWeight A p E ≤
          (1 / 2 : ℝ) ^ ((k + 2) * (i + 1) + 4) := by
    intro i hi X hX
    set v := i + 1
    have hv_card : X.card = v := (Finset.mem_powersetCard.mp hX).2
    have h2v : 2 * v ≤ n := by omega
    have hBA : cutEdges G X ⊆ A := Finset.filter_subset _ _
    have hcut_G : 2 ^ (k - 1 - k / 32) * v ≤ (cutEdges G X).card := by
      rw [card_cutEdges]
      have hc := hcut X (hv_card ▸ h2v)
      rw [hv_card] at hc
      have hnx : 2 ^ (k - 1) ≤ n - v := by
        have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
          rw [← pow_succ']
          congr 1
          omega
        omega
      have hprod : 2 ^ (k / 32) * (2 ^ (k - 1 - k / 32) * v) ≤ v * (n - v) := by
        have hpow : 2 ^ (k / 32) * 2 ^ (k - 1 - k / 32) = 2 ^ (k - 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          2 ^ (k / 32) * (2 ^ (k - 1 - k / 32) * v)
            = (2 ^ (k / 32) * 2 ^ (k - 1 - k / 32)) * v := by ring
          _ = 2 ^ (k - 1) * v := by rw [hpow]
          _ = v * 2 ^ (k - 1) := by ring
          _ ≤ v * (n - v) := Nat.mul_le_mul_left v hnx
      have hle_mul := hprod.trans hc
      exact Nat.le_of_mul_le_mul_left hle_mul (by positivity)
    have hμ_ge : ((2 ^ (k - 1 - k / 32 - k / 64) * v : ℕ) : ℝ) ≤ p * ((cutEdges G X).card : ℝ) := by
      dsimp [p]
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hnat : (2 ^ (k - 1 - k / 32 - k / 64) * v) * 2 ^ (k / 64) ≤ (cutEdges G X).card := by
        have hpow : 2 ^ (k - 1 - k / 32 - k / 64) * 2 ^ (k / 64) = 2 ^ (k - 1 - k / 32) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          (2 ^ (k - 1 - k / 32 - k / 64) * v) * 2 ^ (k / 64)
            = (2 ^ (k - 1 - k / 32 - k / 64) * 2 ^ (k / 64)) * v := by ring
          _ = 2 ^ (k - 1 - k / 32) * v := by rw [hpow]
          _ ≤ (cutEdges G X).card := hcut_G
      exact_mod_cast hnat
    have hT_le : ((T_cut v : ℕ) : ℝ) ≤ p * ((cutEdges G X).card : ℝ) / 2 := by
      have h2T : 2 * T_cut v = 2 ^ (k - 1 - k / 32 - k / 64) * v := by
        dsimp [T_cut]
        have hpow : 2 * 2 ^ (k - k / 32 - k / 64 - 2) = 2 ^ (k - 1 - k / 32 - k / 64) := by
          rw [← pow_succ']
          congr 1
          omega
        calc
          2 * (2 ^ (k - k / 32 - k / 64 - 2) * v)
            = (2 * 2 ^ (k - k / 32 - k / 64 - 2)) * v := by ring
          _ = 2 ^ (k - 1 - k / 32 - k / 64) * v := by rw [hpow]
      have h2T_r : (2 : ℝ) * (T_cut v : ℝ) ≤ p * ((cutEdges G X).card : ℝ) := by
        have : ((2 * T_cut v : ℕ) : ℝ) ≤ p * ((cutEdges G X).card : ℝ) := by rwa [h2T]
        push_cast at this
        exact this
      linarith
    have hr_le : (((k + 2) * v + 4 : ℕ) : ℝ) ≤ p * ((cutEdges G X).card : ℝ) / 8 := by
      have h8r : 8 * ((k + 2) * v + 4) ≤ 2 ^ (k - 1 - k / 32 - k / 64) * v := by
        have hm8 : 8 ≤ k - 4 - k / 32 - k / 64 := by omega
        have hexp := eight_mul_add_le_two_pow hm8
        have hk6 : k + 6 ≤ 2 ^ (k - 4 - k / 32 - k / 64) := by
          have : k + 6 ≤ 8 * (k - 4 - k / 32 - k / 64) + 32 := by omega
          exact this.trans hexp
        have hpow8 : 8 * 2 ^ (k - 4 - k / 32 - k / 64) = 2 ^ (k - 1 - k / 32 - k / 64) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
          congr 1
          omega
        have hv1 : 1 ≤ v := by omega
        calc
          8 * ((k + 2) * v + 4) ≤ 8 * ((k + 6) * v) := by nlinarith
          _ ≤ 8 * (2 ^ (k - 4 - k / 32 - k / 64) * v) :=
              Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right v hk6)
          _ = (8 * 2 ^ (k - 4 - k / 32 - k / 64)) * v := by ring
          _ = 2 ^ (k - 1 - k / 32 - k / 64) * v := by rw [hpow8]
      have h8r_real : (8 : ℝ) * (((k + 2) * v + 4 : ℕ) : ℝ) ≤ p * ((cutEdges G X).card : ℝ) := by
        have hnat_r : ((8 * ((k + 2) * v + 4) : ℕ) : ℝ) ≤
            ((2 ^ (k - 1 - k / 32 - k / 64) * v : ℕ) : ℝ) := by exact_mod_cast h8r
        have hcast : (8 : ℝ) * (((k + 2) * v + 4 : ℕ) : ℝ) =
            ((8 * ((k + 2) * v + 4) : ℕ) : ℝ) := by push_cast; ring
        exact (le_of_eq hcast).trans (hnat_r.trans hμ_ge)
      linarith
    have hch := chernoff_lower_tail hBA hp0 hp1 hT_le hr_le
    simpa [BadCutX, hv_card, v] using hch
  have hSp_tot : ∑ E ∈ badSubsets A BadSp, bernWeight A p E ≤ 1 / 16 :=
    sum_bernWeight_layers_le A hp0 hp1 hn_lt_pow n BadSpX hBadSpX_le
  have hCut_tot : ∑ E ∈ badSubsets A BadCut, bernWeight A p E ≤ 1 / 16 :=
    sum_bernWeight_layers_le A hp0 hp1 hn_lt_pow (n / 2) BadCutX hBadCutX_le
  have htot_lt : ∑ E ∈ badSubsets A (fun E ↦ BadSp E ∨ BadCut E), bernWeight A p E < 1 := by
    have hor := sum_bernWeight_or_bad_le A hp0 hp1 BadSp BadCut
    linarith
  obtain ⟨E, hEA, hgood⟩ := exists_subset_of_sum_bad_lt_one A hp0 hp1
    (fun E ↦ BadSp E ∨ BadCut E) htot_lt
  push Not at hgood
  rcases hgood with ⟨hnoSp, hnoCut⟩
  refine ⟨graphOfEdges G E, graphOfEdges_le G E, ?_, ?_⟩
  · intro X hX1
    rw [inducedEdgeCount_graphOfEdges hEA]
    have hXn : X.card ≤ n := by
      simpa [n] using Finset.card_le_univ X
    have hi_mem : X.card - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hX_mem : X ∈ Finset.powersetCard (X.card - 1 + 1) (Finset.univ : Finset V) := by
      rw [Nat.sub_add_cancel hX1]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩
    have hnot : ¬ BadSpX X E := fun hb ↦ hnoSp ⟨X.card - 1, hi_mem, X, hX_mem, hb⟩
    dsimp [BadSpX, T_sp] at hnot
    omega
  · intro X h2X
    by_cases hX0 : X.card = 0
    · simp [hX0]
    · have hX1 : 1 ≤ X.card := by omega
      rw [cutEdgeCount_graphOfEdges hEA]
      have hi_mem : X.card - 1 ∈ Finset.range (n / 2) := Finset.mem_range.mpr (by omega)
      have hX_mem : X ∈ Finset.powersetCard (X.card - 1 + 1) (Finset.univ : Finset V) := by
        rw [Nat.sub_add_cancel hX1]
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩
      have hnot : ¬ BadCutX X E := fun hb ↦ hnoCut ⟨X.card - 1, hi_mem, X, hX_mem, hb⟩
      dsimp [BadCutX, T_cut] at hnot
      omega

open scoped Classical in
/-- **Step B**: Split `Γ = Γ₁ ⊔ Γ₂` edge-disjointly by a fair coin `1 / 2` on `Γ.edgeFinset`
preserving cut density `s * |X|` in BOTH halves. -/
lemma split_cutDense_slice {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcutΓ : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
            Nat.log 2 (Fintype.card V) / 64 - 2) * X.card ≤ cutEdgeCount Γ X) :
    ∃ Γ₁ Γ₂ : SimpleGraph V,
      Disjoint Γ₁ Γ₂ ∧ Γ₁ ⊔ Γ₂ = Γ ∧
      (∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
        2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
              Nat.log 2 (Fintype.card V) / 64 - 4) * X.card ≤ cutEdgeCount Γ₁ X) ∧
      (∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
        2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
              Nat.log 2 (Fintype.card V) / 64 - 4) * X.card ≤ cutEdgeCount Γ₂ X) := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  have hn_lt_pow : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  let A := Γ.edgeFinset
  let s := 2 ^ (k - k / 32 - k / 64 - 4)
  let Bad1X : Finset V → Finset (Sym2 V) → Prop := fun X E ↦
    (E ∩ cutEdges Γ X).card ≤ s * X.card
  let Bad1 : Finset (Sym2 V) → Prop := fun E ↦
    ∃ i ∈ Finset.range (n / 2), ∃ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
      Bad1X X E
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hBad1X_le : ∀ (i : ℕ), i < n / 2 →
      ∀ X ∈ Finset.powersetCard (i + 1) (Finset.univ : Finset V),
        ∑ E ∈ badSubsets A (Bad1X X), bernWeight A (1 / 2) E ≤
          (1 / 2 : ℝ) ^ ((k + 2) * (i + 1) + 4) := by
    intro i hi X hX
    set v := i + 1
    have hv_card : X.card = v := (Finset.mem_powersetCard.mp hX).2
    have h2v : 2 * v ≤ n := by omega
    have hBA : cutEdges Γ X ⊆ A := Finset.filter_subset _ _
    have hB_ge : 4 * (s * v) ≤ (cutEdges Γ X).card := by
      rw [card_cutEdges]
      have hc := hcutΓ X (hv_card ▸ h2v)
      rw [hv_card] at hc
      have h4s : 4 * s = 2 ^ (k - k / 32 - k / 64 - 2) := by
        dsimp [s]
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        congr 1
        omega
      calc
        4 * (s * v) = (4 * s) * v := by ring
        _ = 2 ^ (k - k / 32 - k / 64 - 2) * v := by rw [h4s]
        _ ≤ cutEdgeCount Γ X := hc
    have hT_le : ((s * v : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * ((cutEdges Γ X).card : ℝ) / 2 := by
      have : (4 : ℝ) * ((s * v : ℕ) : ℝ) ≤ ((cutEdges Γ X).card : ℝ) := by exact_mod_cast hB_ge
      linarith
    have hr_le : (((k + 2) * v + 4 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * ((cutEdges Γ X).card : ℝ) / 8 := by
      have h16 : 16 * ((k + 2) * v + 4) ≤ 4 * (s * v) := by
        have hm8 : 8 ≤ k - k / 32 - k / 64 - 6 := by omega
        have hexp := eight_mul_add_le_two_pow hm8
        have hk6 : k + 6 ≤ 2 ^ (k - k / 32 - k / 64 - 6) := by
          have : k + 6 ≤ 8 * (k - k / 32 - k / 64 - 6) + 32 := by omega
          exact this.trans hexp
        have hpow4 : 4 * 2 ^ (k - k / 32 - k / 64 - 6) = s := by
          dsimp [s]
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
          congr 1
          omega
        have hv1 : 1 ≤ v := by omega
        calc
          16 * ((k + 2) * v + 4) ≤ 16 * ((k + 6) * v) := by nlinarith
          _ ≤ 16 * (2 ^ (k - k / 32 - k / 64 - 6) * v) :=
              Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right v hk6)
          _ = 4 * ((4 * 2 ^ (k - k / 32 - k / 64 - 6)) * v) := by ring
          _ = 4 * (s * v) := by rw [hpow4]
      have hreal : (16 : ℝ) * (((k + 2) * v + 4 : ℕ) : ℝ) ≤ ((cutEdges Γ X).card : ℝ) := by
        exact_mod_cast h16.trans hB_ge
      linarith
    have hch := chernoff_lower_tail hBA hp0 hp1 hT_le hr_le
    simpa [Bad1X, hv_card, v] using hch
  have hBad1_tot : ∑ E ∈ badSubsets A Bad1, bernWeight A (1 / 2) E ≤ 1 / 16 :=
    sum_bernWeight_layers_le A hp0 hp1 hn_lt_pow (n / 2) Bad1X hBad1X_le
  have hBad2_tot : ∑ E ∈ badSubsets A (fun E ↦ Bad1 (A \ E)), bernWeight A (1 / 2) E ≤ 1 / 16 := by
    rw [sum_bernWeight_half_compl_bad A Bad1]
    exact hBad1_tot
  have htot_lt : ∑ E ∈ badSubsets A (fun E ↦ Bad1 E ∨ Bad1 (A \ E)),
      bernWeight A (1 / 2) E < 1 := by
    have hor := sum_bernWeight_or_bad_le A hp0 hp1 Bad1 (fun E ↦ Bad1 (A \ E))
    linarith
  obtain ⟨E₁, hE₁A, hgood⟩ := exists_subset_of_sum_bad_lt_one A hp0 hp1
    (fun E ↦ Bad1 E ∨ Bad1 (A \ E)) htot_lt
  push Not at hgood
  rcases hgood with ⟨hno1, hno2⟩
  let E₂ := A \ E₁
  have hE₂A : E₂ ⊆ A := Finset.sdiff_subset
  refine ⟨graphOfEdges Γ E₁, graphOfEdges Γ E₂, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    intro a b ⟨h1, h2⟩
    rw [graphOfEdges_adj] at h1 h2
    exact (Finset.mem_sdiff.mp h2.2).2 h1.2
  · ext a b
    simp only [sup_adj, graphOfEdges_adj]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases he : s(a, b) ∈ E₁
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨h, Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr h, he⟩⟩
  · intro X h2X
    by_cases hX0 : X.card = 0
    · simp [hX0]
    · have hX1 : 1 ≤ X.card := by omega
      rw [cutEdgeCount_graphOfEdges hE₁A]
      have hi_mem : X.card - 1 ∈ Finset.range (n / 2) := Finset.mem_range.mpr (by omega)
      have hX_mem : X ∈ Finset.powersetCard (X.card - 1 + 1) (Finset.univ : Finset V) := by
        rw [Nat.sub_add_cancel hX1]
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩
      have hnot : ¬ Bad1X X E₁ := fun hb ↦ hno1 ⟨X.card - 1, hi_mem, X, hX_mem, hb⟩
      dsimp [Bad1X, s] at hnot
      omega
  · intro X h2X
    by_cases hX0 : X.card = 0
    · simp [hX0]
    · have hX1 : 1 ≤ X.card := by omega
      rw [cutEdgeCount_graphOfEdges hE₂A]
      have hi_mem : X.card - 1 ∈ Finset.range (n / 2) := Finset.mem_range.mpr (by omega)
      have hX_mem : X ∈ Finset.powersetCard (X.card - 1 + 1) (Finset.univ : Finset V) := by
        rw [Nat.sub_add_cancel hX1]
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩
      have hnot : ¬ Bad1X X E₂ := fun hb ↦ hno2 ⟨X.card - 1, hi_mem, X, hX_mem, hb⟩
      dsimp [Bad1X, s] at hnot
      omega

open scoped Classical in
/-- **Step C.1**: At dyadic scale `i ≥ 3`, any subgraph `H ≤ Γ` with more than `2^i * 2048 * |V|`
edges contains a simple cycle of length at least `2^(i - 2 + i / 64)`. -/
lemma sparse_slice_cycle_at_scale {V : Type*} [Fintype V] {Γ H : SimpleGraph V}
    (hHΓ : H ≤ Γ)
    (hsparse : ∀ X : Finset V, 1 ≤ X.card →
      inducedEdgeCount Γ X ≤
        256 * (X.card * X.card / 2 ^ (Nat.log 2 X.card / 64)) + 256 * X.card)
    {i : ℕ} (hi : 3 ≤ i)
    (hgt : 2 ^ i * 2048 * Fintype.card V < H.edgeFinset.card) :
    ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ 2 ^ (i - 2 + i / 64) ≤ c.length := by
  let d := 2 ^ i * 2048
  let k₀ := 2 ^ (i - 1 + i / 64)
  let t := (k₀ + 1) / 2
  have hk₀_ge_four : 4 ≤ k₀ := by
    dsimp [k₀]
    have : 2 ≤ i - 1 + i / 64 := by omega
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (i - 1 + i / 64) := Nat.pow_le_pow_right (by omega) this
  have hk₀_pos : 1 ≤ k₀ := by omega
  have ht2 : 2 ≤ t := by omega
  have hLi_le : 2 ^ (i - 2 + i / 64) ≤ t + 1 := by
    have h2 : 2 * 2 ^ (i - 2 + i / 64) = k₀ := by
      dsimp [k₀]
      rw [← pow_succ']
      congr 1
      omega
    omega
  -- Contradiction helper: no nonempty set `S` of size `< 2 * k₀` has `512 * 2^i * |S| ≤ e_Γ(S)`.
  have hnot_dense : ∀ S : Finset V, 1 ≤ S.card → S.card < 2 * k₀ →
      ¬ (512 * 2 ^ i * S.card ≤ inducedEdgeCount Γ S) := by
    intro S hS1 hSlt hdense
    set u := S.card
    set j := Nat.log 2 u
    have h2k0 : 2 * k₀ = 2 ^ (i + i / 64) := by
      dsimp [k₀]
      rw [← pow_succ']
      congr 1
      omega
    have hu_lt : u < 2 ^ (i + i / 64) := h2k0 ▸ hSlt
    have hsp := hsparse S hS1
    change inducedEdgeCount Γ S ≤ 256 * (u * u / 2 ^ (j / 64)) + 256 * u at hsp
    have h2i_ge : 8 ≤ 2 ^ i := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
    by_cases hui : u < 2 ^ i
    · have hq_le : u * u / 2 ^ (j / 64) ≤ (2 ^ i - 1) * u := by
        have h1 : u * u / 2 ^ (j / 64) ≤ u * u := Nat.div_le_self _ _
        have h2 : u * u ≤ (2 ^ i - 1) * u := Nat.mul_le_mul_right u (by omega)
        exact h1.trans h2
      have hmul : 256 * (u * u / 2 ^ (j / 64)) + 256 * u ≤ 256 * 2 ^ i * u := by
        have hdist : 256 * ((2 ^ i - 1) * u) + 256 * u = 256 * 2 ^ i * u := by
          have hsub : (2 ^ i - 1) + 1 = 2 ^ i := by omega
          calc
            256 * ((2 ^ i - 1) * u) + 256 * u = 256 * (((2 ^ i - 1) + 1) * u) := by ring
            _ = 256 * 2 ^ i * u := by rw [hsub]; ring
        have hle := Nat.add_le_add_right (Nat.mul_le_mul_left 256 hq_le) (256 * u)
        omega
      have h512 : 256 * 2 ^ i * u < 512 * 2 ^ i * u := by nlinarith
      omega
    · have hui_ge : 2 ^ i ≤ u := by omega
      have hij : i ≤ j := Nat.le_log_of_pow_le (by norm_num) hui_ge
      have hij64 : i / 64 ≤ j / 64 := Nat.div_le_div_right hij
      have hpow_le : 2 ^ (i / 64) ≤ 2 ^ (j / 64) := Nat.pow_le_pow_right (by omega) hij64
      have hq_lt : u * u / 2 ^ (j / 64) < 2 ^ i * u := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hsplit : 2 ^ (i + i / 64) = 2 ^ i * 2 ^ (i / 64) := by rw [pow_add]
        calc
          u * u < 2 ^ (i + i / 64) * u := Nat.mul_lt_mul_of_pos_right hu_lt (by omega)
          _ = (2 ^ i * u) * 2 ^ (i / 64) := by rw [hsplit]; ring
          _ ≤ (2 ^ i * u) * 2 ^ (j / 64) := Nat.mul_le_mul_left _ hpow_le
      have h256u : 256 * u ≤ 128 * 2 ^ i * u := by nlinarith
      have h256q : 256 * (u * u / 2 ^ (j / 64)) ≤ 256 * (2 ^ i * u) :=
        Nat.mul_le_mul_left 256 (le_of_lt hq_lt)
      nlinarith
  have hnot_deg : ¬ H.IsDegenerate d := by
    intro hdeg
    have hle := card_edgeFinset_le_of_isDegenerate hdeg
    dsimp [d] at hle
    omega
  unfold IsDegenerate at hnot_deg
  push Not at hnot_deg
  obtain ⟨C, hC_ne, hC_min⟩ := hnot_deg
  let K : SimpleGraph ↥C := H.induce (C : Set V)
  have hmono_edges : ∀ S : Finset V, inducedEdgeCount H S ≤ inducedEdgeCount Γ S := by
    intro S
    unfold inducedEdgeCount
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
    exact ⟨mem_edgeFinset.mp (edgeFinset_mono hHΓ (mem_edgeFinset.mpr he.1)), he.2⟩
  have hK_exp : ∀ W : Finset ↥C, (k₀ + 1) / 2 ≤ W.card → W.card ≤ k₀ →
      t ≤ (extNeighborhood K W).card := by
    intro W hW_lo hW_hi
    by_contra hlt_t
    push Not at hlt_t
    let W_V := W.map (Function.Embedding.subtype (· ∈ C))
    let B_V := (extNeighborhood K W).map (Function.Embedding.subtype (· ∈ C))
    have hdisj_WB : Disjoint W_V B_V := by
      rw [Finset.disjoint_left]
      intro x hxW hxB
      obtain ⟨a, haW, rfl⟩ := Finset.mem_map.mp hxW
      obtain ⟨b, hbB, hEq⟩ := Finset.mem_map.mp hxB
      have hab : a = b := Subtype.ext hEq.symm
      subst hab
      simp only [extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hbB
      exact hbB.1 haW
    let S := W_V ∪ B_V
    have hS_card : S.card = W.card + (extNeighborhood K W).card := by
      rw [Finset.card_union_of_disjoint hdisj_WB, Finset.card_map, Finset.card_map]
    have hS1 : 1 ≤ S.card := by omega
    have hS_lt_2W : S.card < 2 * W.card := by omega
    have hS_lt_2k0 : S.card < 2 * k₀ := by omega
    have hdeg_in_S : ∀ w ∈ W_V, d + 1 ≤ (H.neighborsWithin S w).card := by
      intro w hw
      obtain ⟨a, haW, rfl⟩ := Finset.mem_map.mp hw
      have hsub_nbr : H.neighborsWithin C a.1 ⊆ H.neighborsWithin S a.1 := by
        intro y hy
        simp only [neighborsWithin, Finset.mem_filter] at hy ⊢
        refine ⟨?_, hy.2⟩
        let yC : ↥C := ⟨y, hy.1⟩
        by_cases hyW : yC ∈ W
        · exact Finset.mem_union_left B_V (Finset.mem_map.mpr ⟨yC, hyW, rfl⟩)
        · apply Finset.mem_union_right W_V
          refine Finset.mem_map.mpr ⟨yC, ?_, rfl⟩
          simp only [extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hyW, a, haW, hy.2⟩
      exact le_trans (hC_min a.1 a.2) (Finset.card_le_card hsub_nbr)
    have hsum_d : (d + 1) * W.card ≤ ∑ w ∈ W_V, (H.neighborsWithin S w).card := by
      calc
        (d + 1) * W.card = ∑ _w ∈ W_V, (d + 1) := by simp [W_V, Nat.mul_comm]
        _ ≤ ∑ w ∈ W_V, (H.neighborsWithin S w).card := Finset.sum_le_sum hdeg_in_S
    have hshake := sum_neighborsWithin_le_two_mul_inducedEdgeCount H
      (W := W_V) (S := S) Finset.subset_union_left
    have hdense_S : 512 * 2 ^ i * S.card ≤ inducedEdgeCount Γ S := by
      have h2i_pos : 0 < 2 ^ i := by positivity
      have h1 : 2 * (512 * 2 ^ i * S.card) = 1024 * 2 ^ i * S.card := by ring
      have h2 : 1024 * 2 ^ i * S.card ≤ (d + 1) * W.card := by
        dsimp [d]
        nlinarith
      have h3 := hmono_edges S
      omega
    exact hnot_dense S hS1 hS_lt_2k0 hdense_S
  have hC_gt_k₀ : k₀ < Fintype.card ↥C := by
    by_contra hle_C
    push Not at hle_C
    rw [Fintype.card_coe] at hle_C
    have hC1 : 1 ≤ C.card := Finset.Nonempty.card_pos hC_ne
    have hC_lt : C.card < 2 * k₀ := by omega
    have hsum_C : (d + 1) * C.card ≤ ∑ v ∈ C, (H.neighborsWithin C v).card := by
      calc
        (d + 1) * C.card = ∑ _v ∈ C, (d + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ C, (H.neighborsWithin C v).card := Finset.sum_le_sum hC_min
    have hshake_C := sum_neighborsWithin_le_two_mul_inducedEdgeCount H
      (W := C) (S := C) Finset.Subset.rfl
    have hdense_C : 512 * 2 ^ i * C.card ≤ inducedEdgeCount Γ C := by
      have h3 := hmono_edges C
      dsimp [d] at hsum_C
      nlinarith
    exact hnot_dense C hC1 hC_lt hdense_C
  obtain ⟨u₀, c₀, hc₀_cyc, hc₀_len⟩ := krivelevich_dfs_cycle K hk₀_pos ht2 hC_gt_k₀ hK_exp
  let φ : K →g H := ⟨Subtype.val, fun h ↦ h⟩
  have hφ_inj : Function.Injective φ := Subtype.val_injective
  refine ⟨u₀.1, c₀.map φ, (Walk.isCycle_map_iff_of_injective hφ_inj).mpr hc₀_cyc, ?_⟩
  rw [Walk.length_map]
  omega

/-- Recursive cycle-and-edge budget across dyadic scales `3, ..., 3 + r`. -/
def dyadicBudget (n : ℕ) : ℕ → ℕ
  | 0 => 16384 * n
  | r + 1 => dyadicBudget n r + (8192 * n) / 2 ^ ((r + 3) / 64) + 1

/-- Sum of `n / 2 ^ (b + 1)` over `b ∈ range K` is at most `n`. -/
lemma sum_div_two_pow_succ_le (n K : ℕ) :
    ∑ b ∈ Finset.range K, n / 2 ^ (b + 1) ≤ n := by
  induction K generalizing n with
  | zero => simp
  | succ d ih =>
    have hshift : ∑ b ∈ Finset.range (d + 1), n / 2 ^ (b + 1) =
        n / 2 + ∑ b ∈ Finset.range d, (n / 2) / 2 ^ (b + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, pow_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [hshift]
    have hih := ih (n / 2)
    omega

/-- Total dyadic budget up to scale `3 + r` (`r ≤ n`) is bounded by `2000000 * n`. -/
lemma dyadicBudget_le_sparseSliceConst {n r : ℕ} (hr : r ≤ n) :
    dyadicBudget n r ≤ sparseSliceConst * n := by
  have hrec_eq : ∀ s : ℕ, dyadicBudget n s =
      16384 * n + ∑ j ∈ Finset.range s, ((8192 * n) / 2 ^ ((j + 3) / 64) + 1) := by
    intro s
    induction s with
    | zero => simp [dyadicBudget]
    | succ d ih =>
      simp only [dyadicBudget, Finset.sum_range_succ]
      rw [ih]
      omega
  rw [hrec_eq r]
  have hsplit_ones :
      ∑ j ∈ Finset.range r, ((8192 * n) / 2 ^ ((j + 3) / 64) + 1) =
        (∑ j ∈ Finset.range r, (8192 * n) / 2 ^ ((j + 3) / 64)) + r := by
    rw [Finset.sum_add_distrib]
    simp
  rw [hsplit_ones]
  let f : ℕ → ℕ := fun i ↦ (8192 * n) / 2 ^ (i / 64)
  have hshift_sum : ∑ j ∈ Finset.range r, (8192 * n) / 2 ^ ((j + 3) / 64) ≤
      ∑ i ∈ Finset.range (r + 3), f i := by
    have hadd : ∑ i ∈ Finset.range (3 + r), f i =
        ∑ i ∈ Finset.range 3, f i + ∑ j ∈ Finset.range r, f (3 + j) :=
      Finset.sum_range_add f 3 r
    rw [show r + 3 = 3 + r by omega, hadd]
    have heq_f : ∑ j ∈ Finset.range r, (8192 * n) / 2 ^ ((j + 3) / 64) =
        ∑ j ∈ Finset.range r, f (3 + j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f]
      rw [add_comm 3 j]
    rw [heq_f]
    exact Nat.le_add_left _ _
  have hlow_high : ∑ i ∈ Finset.range (r + 3), f i ≤
      (∑ i ∈ Finset.range 896, f i) +
        ∑ c ∈ Finset.range (r + 3), 64 * (n / 2 ^ (c + 1)) := by
    by_cases hle896 : r + 3 ≤ 896
    · have hsub : Finset.range (r + 3) ⊆ Finset.range 896 := Finset.range_mono hle896
      have h1 : ∑ i ∈ Finset.range (r + 3), f i ≤ ∑ i ∈ Finset.range 896, f i :=
        Finset.sum_le_sum_of_subset hsub
      exact h1.trans (Nat.le_add_right _ _)
    · have hgt : 896 ≤ r + 3 := by omega
      have heq_add : r + 3 = 896 + (r + 3 - 896) := by omega
      rw [heq_add, Finset.sum_range_add]
      rw [← heq_add]
      apply Nat.add_le_add_left
      set m := r + 3 - 896
      have htail : ∀ q : ℕ,
          ∑ x ∈ Finset.range (64 * q), f (896 + x) ≤
            ∑ c ∈ Finset.range q, 64 * (n / 2 ^ (c + 1)) := by
        intro q
        induction q with
        | zero => simp
        | succ c ih =>
          rw [show 64 * (c + 1) = 64 * c + 64 by ring, Finset.sum_range_add,
            Finset.sum_range_succ _ c]
          refine Nat.add_le_add ih ?_
          have hblock : ∀ y ∈ Finset.range 64, f (896 + (64 * c + y)) ≤ n / 2 ^ (c + 1) := by
            intro y hy
            have hy_lt : y < 64 := Finset.mem_range.mp hy
            have hdiv64 : (896 + (64 * c + y)) / 64 = 14 + c := by omega
            dsimp [f]
            rw [hdiv64, show 14 + c = 13 + (c + 1) by omega, pow_add]
            change (8192 * n) / (2 ^ 13 * 2 ^ (c + 1)) ≤ n / 2 ^ (c + 1)
            rw [show (2 ^ 13 : ℕ) = 8192 by norm_num,
              Nat.mul_div_mul_left n (2 ^ (c + 1)) (by positivity)]
          calc
            ∑ y ∈ Finset.range 64, f (896 + (64 * c + y))
              ≤ ∑ _y ∈ Finset.range 64, n / 2 ^ (c + 1) := Finset.sum_le_sum hblock
            _ = 64 * (n / 2 ^ (c + 1)) := by simp
      have hm_le : m ≤ 64 * (r + 3) := by omega
      calc
        ∑ x ∈ Finset.range m, f (896 + x)
          ≤ ∑ x ∈ Finset.range (64 * (r + 3)), f (896 + x) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hm_le)
        _ ≤ ∑ c ∈ Finset.range (r + 3), 64 * (n / 2 ^ (c + 1)) := htail (r + 3)
  have hlow_exact : ∑ i ∈ Finset.range 896, f i ≤ 1048576 * n := by
    have hblocks : ∀ q ≤ 14, ∑ i ∈ Finset.range (64 * q), f i ≤
        (∑ b ∈ Finset.range q, 64 * 2 ^ (13 - b)) * n := by
      intro q hq
      induction q with
      | zero => simp
      | succ b ih =>
        have hb14 : b ≤ 14 := by omega
        have hb13 : b ≤ 13 := by omega
        rw [show 64 * (b + 1) = 64 * b + 64 by ring, Finset.sum_range_add,
          Finset.sum_range_succ _ b, Nat.add_mul]
        refine Nat.add_le_add (ih hb14) ?_
        have hterm : ∀ y ∈ Finset.range 64, f (64 * b + y) ≤ 2 ^ (13 - b) * n := by
          intro y hy
          have hy_lt : y < 64 := Finset.mem_range.mp hy
          have hdiv : (64 * b + y) / 64 = b := by omega
          dsimp [f]
          rw [hdiv]
          have h8192 : 8192 = 2 ^ b * 2 ^ (13 - b) := by
            rw [← pow_add, show b + (13 - b) = 13 by omega]
            norm_num
          rw [h8192, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
        calc
          ∑ y ∈ Finset.range 64, f (64 * b + y)
            ≤ ∑ _y ∈ Finset.range 64, 2 ^ (13 - b) * n := Finset.sum_le_sum hterm
          _ = 64 * 2 ^ (13 - b) * n := by simp [mul_assoc]
    have h14 := hblocks 14 le_rfl
    have hsum14 : ∑ b ∈ Finset.range 14, 64 * 2 ^ (13 - b) ≤ 1048576 := by decide
    have h896 : 64 * 14 = 896 := by norm_num
    rw [h896] at h14
    exact h14.trans (Nat.mul_le_mul_right n hsum14)
  have hhigh_bound : ∑ c ∈ Finset.range (r + 3), 64 * (n / 2 ^ (c + 1)) ≤ 64 * n := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left 64 (sum_div_two_pow_succ_le n (r + 3))
  dsimp [sparseSliceConst]
  omega

open scoped Classical in
/-- **Step C**: Every subgraph `H ≤ Γ` of a sparse slice `Γ` decomposes into at most
`sparseSliceConst * Fintype.card V = 2000000 * Fintype.card V` cycles and single edges. -/
lemma hasCycleEdgeDecomp_of_sparse_slice {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hsparse : ∀ X : Finset V, 1 ≤ X.card →
      inducedEdgeCount Γ X ≤
        256 * (X.card * X.card / 2 ^ (Nat.log 2 X.card / 64)) + 256 * X.card) :
    ∀ H : SimpleGraph V, H ≤ Γ → HasCycleEdgeDecomp H (sparseSliceConst * Fintype.card V) := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hz : n = 0 := by omega
    simp [k, hz] at hk
  have hn_lt_pow : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  -- Prove by induction on `r` that `m ≤ 2^(r + 3) * 2048 * n` gives `dyadicBudget n r`.
  have hscale : ∀ (r : ℕ) (H : SimpleGraph V), H ≤ Γ →
      H.edgeFinset.card ≤ 2 ^ (r + 3) * 2048 * n →
      HasCycleEdgeDecomp H (dyadicBudget n r) := by
    intro r
    induction r with
    | zero =>
      intro H _ hcard
      have h8 : 2 ^ (0 + 3) * 2048 * n = 16384 * n := by ring
      rw [h8] at hcard
      exact (HasCycleEdgeDecomp.of_card_edgeFinset H).mono hcard
    | succ r ih =>
      -- Strong induction on `m = H.edgeFinset.card` at level `i = r + 3 ≥ 3`.
      let i := r + 3
      have hi3 : 3 ≤ i := by omega
      let M_i := 2 ^ i * 2048 * n
      let L_i := 2 ^ (i - 2 + i / 64)
      have hLi_pos : 0 < L_i := by positivity
      have hpeel_level : ∀ (m : ℕ) (H : SimpleGraph V), H ≤ Γ → H.edgeFinset.card = m →
          HasCycleEdgeDecomp H
            (dyadicBudget n r + (if m ≤ M_i then 0 else (m - M_i - 1) / L_i + 1)) := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro H hHΓ hm_eq
          by_cases hle_M : m ≤ M_i
          · simp only [hle_M, ↓reduceIte, Nat.add_zero]
            exact ih H hHΓ (hm_eq ▸ hle_M)
          · simp only [hle_M, ↓reduceIte]
            have hgt : M_i < H.edgeFinset.card := by omega
            obtain ⟨u, c, hc_cyc, hc_len⟩ := sparse_slice_cycle_at_scale hHΓ hsparse hi3 hgt
            let H' := H \ c.toSubgraph.spanningCoe
            have hH'Γ : H' ≤ Γ := le_trans sdiff_le hHΓ
            set m' := H'.edgeFinset.card
            have hcard_eq : ∀ (inst : Fintype H'.edgeSet),
                (@edgeFinset V H' inst).card = m' := by
              intro inst
              congr 2
              exact Subsingleton.elim _ _
            have hedge_eq : m' + c.length = m := by
              rw [← hm_eq, ← hcard_eq _]
              exact card_edgeFinset_sdiff_cycle hc_cyc
            have hc_pos : 3 ≤ c.length := hc_cyc.three_le_length
            have hm'_lt : m' < m := by omega
            have hrem := ihm m' hm'_lt H' hH'Γ (hcard_eq _)
            have hpeel := HasCycleEdgeDecomp.peel_cycle hc_cyc hrem
            refine hpeel.mono ?_
            by_cases hm'_le : m' ≤ M_i
            · simp only [hm'_le, ↓reduceIte, Nat.add_zero]
              exact Nat.add_le_add_left (Nat.le_add_left 1 _) _
            · simp only [hm'_le, ↓reduceIte]
              have hstep_div : (m' - M_i - 1) / L_i + 1 ≤ (m - M_i - 1) / L_i := by
                have hadd_le : (m' - M_i - 1) + L_i ≤ m - M_i - 1 := by omega
                calc
                  (m' - M_i - 1) / L_i + 1 = ((m' - M_i - 1) + L_i) / L_i :=
                    (Nat.add_div_right _ hLi_pos).symm
                  _ ≤ (m - M_i - 1) / L_i := Nat.div_le_div_right hadd_le
              omega
      intro H hHΓ hcard_hi
      have hraw := hpeel_level H.edgeFinset.card H hHΓ rfl
      refine hraw.mono ?_
      simp only [dyadicBudget]
      by_cases hle_M : H.edgeFinset.card ≤ M_i
      · simp only [hle_M, ↓reduceIte, Nat.add_zero]
        exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · simp only [hle_M, ↓reduceIte]
        have hM_diff : H.edgeFinset.card - M_i - 1 < M_i := by
          have h2M : 2 ^ (r + 1 + 3) * 2048 * n = 2 * M_i := by
            dsimp [M_i, i]
            rw [show r + 1 + 3 = (r + 3) + 1 by omega, pow_succ]
            ring
          rw [h2M] at hcard_hi
          omega
        have hdiv_le : (H.edgeFinset.card - M_i - 1) / L_i ≤ (8192 * n) / 2 ^ ((r + 3) / 64) := by
          have h1 : (H.edgeFinset.card - M_i - 1) / L_i ≤ M_i / L_i :=
            Nat.div_le_div_right (le_of_lt hM_diff)
          have h2 : M_i / L_i = (8192 * n) / 2 ^ ((r + 3) / 64) := by
            dsimp [M_i, L_i, i]
            have hnum : 2 ^ (r + 3) * 2048 * n = 2 ^ (r + 1) * (8192 * n) := by
              rw [show r + 3 = (r + 1) + 2 by omega, pow_add]
              ring
            have hden : 2 ^ (r + 3 - 2 + (r + 3) / 64) = 2 ^ (r + 1) * 2 ^ ((r + 3) / 64) := by
              rw [show r + 3 - 2 = r + 1 by omega, pow_add]
            rw [hnum, hden, Nat.mul_div_mul_left _ _ (by positivity)]
          exact h2 ▸ h1
        omega
  intro H hHΓ
  have hH_edges : H.edgeFinset.card ≤ 2 ^ (k + 3) * 2048 * n := by
    have h2 : 2 * H.edgeFinset.card ≤ n * n := by
      have heq : H.edgeFinset = inducedEdges H Finset.univ := by
        ext e
        simp [inducedEdges]
      rw [heq]
      simpa [n] using two_mul_card_inducedEdges_le H Finset.univ
    have hnn : n * n ≤ 2 ^ (k + 1) * n := Nat.mul_le_mul_right n (le_of_lt hn_lt_pow)
    have hpow : 2 ^ (k + 1) * n ≤ 2 ^ (k + 3) * 2048 * n := by
      have : 2 ^ (k + 1) ≤ 2 ^ (k + 3) * 2048 := by
        have hle : 2 ^ (k + 1) ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact Nat.mul_le_mul_right n this
    omega
  have hk_le_n : k ≤ n := by
    have hlt := Nat.lt_two_pow_self (n := k)
    have hn_ge : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    omega
  exact (hscale k H hHΓ hH_edges).mono (dyadicBudget_le_sparseSliceConst hk_le_n)

/- Section 3: Step D — CFS Ball Expansion, Reservoir Splitting, and Router Proof -/

open scoped Classical in
/-- Cut-edge count of a singleton `{z}` equals the degree of `z` in `G`. -/
lemma cutEdgeCount_singleton {V : Type*} [Fintype V] (G : SimpleGraph V) (z : V) :
    cutEdgeCount G {z} = (Finset.univ.filter (G.Adj z)).card := by
  unfold cutEdgeCount
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.1.1 ▸ hp.2
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) hEq
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨(z, w), ?_, rfl⟩
    simp [hw, hw.ne.symm]

open scoped Classical in
/-- Fiberwise expansion of `cutEdgeCount G S` over `z ∈ univ \ S`. -/
lemma cutEdgeCount_eq_sum_deg {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    cutEdgeCount G S = ∑ z ∈ Finset.univ \ S, (S.filter (G.Adj z)).card := by
  unfold cutEdgeCount
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [G.adj_comm]

open scoped Classical in
/-- Deterministic CFS frontier of `S`: vertices outside `S` sending at least `s * |S| / (2 * n)`
edges into `S`. -/
noncomputable def cfsFrontierSet {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) (s : ℕ) (S : Finset V) : Finset V :=
  (Finset.univ \ S).filter (fun z ↦
    s * S.card ≤ 2 * Fintype.card V * (S.filter (Γ.Adj z)).card)

open scoped Classical in
/-- Deterministic nested CFS balls around `x`:
`cfsBall Γ s x 0 = {x}`, `cfsBall Γ s x 1 = insert x (N_Γ(x))`, and
`cfsBall Γ s x (i + 2) = cfsBall Γ s x (i + 1) ∪ cfsFrontierSet Γ s (cfsBall Γ s x (i + 1))`. -/
noncomputable def cfsBall {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) (s : ℕ) (x : V) : ℕ → Finset V
  | 0 => {x}
  | 1 => insert x (Finset.univ.filter (Γ.Adj x))
  | i + 2 => cfsBall Γ s x (i + 1) ∪ cfsFrontierSet Γ s (cfsBall Γ s x (i + 1))

open scoped Classical in
lemma cfsFrontierSet_subset_compl {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) (s : ℕ) (S : Finset V) :
    cfsFrontierSet Γ s S ⊆ Finset.univ \ S :=
  Finset.filter_subset _ _

open scoped Classical in
lemma disjoint_cfsFrontierSet {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) (s : ℕ) (S : Finset V) :
    Disjoint S (cfsFrontierSet Γ s S) :=
  disjoint_sdiff_self_right.mono_right (cfsFrontierSet_subset_compl Γ s S)

open scoped Classical in
lemma cfsBall_succ_eq {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) (s : ℕ) (x : V) {i : ℕ} (hi : 1 ≤ i) :
    cfsBall Γ s x (i + 1) = cfsBall Γ s x i ∪ cfsFrontierSet Γ s (cfsBall Γ s x i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

open scoped Classical in
lemma cfsBall_mono {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) (s : ℕ) (x : V) {i j : ℕ} (hij : i ≤ j) :
    cfsBall Γ s x i ⊆ cfsBall Γ s x j := by
  induction j, hij using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ m hm ih =>
    refine ih.trans ?_
    cases m with
    | zero =>
      intro z hz
      rw [cfsBall, Finset.mem_singleton] at hz
      rw [hz]
      exact Finset.mem_insert_self x _
    | succ m' =>
      exact Finset.subset_union_left

open scoped Classical in
lemma mem_cfsBall_zero {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) (s : ℕ) (x : V) :
    x ∈ cfsBall Γ s x 0 :=
  Finset.mem_singleton_self x

open scoped Classical in
lemma card_cfsBall_one_ge {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} {s : ℕ} (hn2 : 2 ≤ Fintype.card V)
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V → s * X.card ≤ cutEdgeCount Γ X)
    (x : V) :
    s + 1 ≤ (cfsBall Γ s x 1).card := by
  have hx_not : x ∉ Finset.univ.filter (Γ.Adj x) := by
    simp
  rw [cfsBall, Finset.card_insert_of_notMem hx_not, ← cutEdgeCount_singleton]
  have h1 : s * ({x} : Finset V).card ≤ cutEdgeCount Γ {x} :=
    hcut {x} (by simpa using hn2)
  simpa using Nat.add_le_add_right h1 1

open scoped Classical in
/-- Single-step frontier growth in Regime 1 (`2 * |S| ≤ n`, `1 ≤ |S|`): `|M| ≥ s / 2`. -/
lemma cfsFrontierSet_card_regime1 {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} {s : ℕ}
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V → s * X.card ≤ cutEdgeCount Γ X)
    {S : Finset V} (hS1 : 1 ≤ S.card) (hS_half : 2 * S.card ≤ Fintype.card V) :
    s / 2 ≤ (cfsFrontierSet Γ s S).card := by
  set n := Fintype.card V
  have hn_pos : 0 < n := by omega
  set Y := Finset.univ \ S
  set M := cfsFrontierSet Γ s S
  have hMY : M ⊆ Y := cfsFrontierSet_subset_compl Γ s S
  have hpart : Y = M ∪ (Y \ M) := (Finset.union_sdiff_of_subset hMY).symm
  have hdisj : Disjoint M (Y \ M) := Finset.disjoint_sdiff
  have hsum_cut : 2 * n * cutEdgeCount Γ S =
      ∑ z ∈ M, 2 * n * (S.filter (Γ.Adj z)).card +
        ∑ z ∈ Y \ M, 2 * n * (S.filter (Γ.Adj z)).card := by
    rw [cutEdgeCount_eq_sum_deg, Finset.mul_sum, ← Finset.sum_union hdisj, ← hpart]
  have hsum_M : ∑ z ∈ M, 2 * n * (S.filter (Γ.Adj z)).card ≤ M.card * (2 * n * S.card) := by
    calc
      ∑ z ∈ M, 2 * n * (S.filter (Γ.Adj z)).card
        ≤ ∑ _z ∈ M, 2 * n * S.card := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          exact Nat.mul_le_mul_left (2 * n) (Finset.card_le_card (Finset.filter_subset _ _))
      _ = M.card * (2 * n * S.card) := by simp
  have hsum_YM : ∑ z ∈ Y \ M, 2 * n * (S.filter (Γ.Adj z)).card ≤ n * (s * S.card) := by
    have hYM_le : (Y \ M).card ≤ n := by
      simpa [n] using Finset.card_le_univ (Y \ M)
    calc
      ∑ z ∈ Y \ M, 2 * n * (S.filter (Γ.Adj z)).card
        ≤ ∑ _z ∈ Y \ M, s * S.card := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzY : z ∈ Y := (Finset.mem_sdiff.mp hz).1
          have hzM : z ∉ M := (Finset.mem_sdiff.mp hz).2
          have hnot : ¬ (s * S.card ≤ 2 * n * (S.filter (Γ.Adj z)).card) := by
            intro hge
            exact hzM (Finset.mem_filter.mpr ⟨hzY, hge⟩)
          omega
      _ = (Y \ M).card * (s * S.card) := by simp
      _ ≤ n * (s * S.card) := Nat.mul_le_mul_right _ hYM_le
  have hlow : 2 * n * (s * S.card) ≤ 2 * n * cutEdgeCount Γ S :=
    Nat.mul_le_mul_left (2 * n) (hcut S hS_half)
  have h2M : s ≤ 2 * M.card := by
    have hcomb : (n * S.card) * s ≤ (n * S.card) * (2 * M.card) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos hn_pos hS1)
  omega

open scoped Classical in
/-- Single-step frontier growth in Regime 2 (`n < 2 * |S|`, `1 ≤ |univ \ S|`):
`|M| ≥ |univ \ S| / B + 1` whenever `2 * n < B * s` and `1 ≤ s`. -/
lemma cfsFrontierSet_card_regime2 {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} {s B : ℕ} (hs_pos : 1 ≤ s) (hBs : 2 * Fintype.card V < B * s)
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V → s * X.card ≤ cutEdgeCount Γ X)
    {S : Finset V} (hS_gt : Fintype.card V < 2 * S.card)
    (hY_pos : 1 ≤ (Finset.univ \ S).card) :
    (Finset.univ \ S).card / B + 1 ≤ (cfsFrontierSet Γ s S).card := by
  set n := Fintype.card V
  set Y := Finset.univ \ S
  set M := cfsFrontierSet Γ s S
  have hSY_card : S.card + Y.card = n := by
    have hcard_Y : Y.card = n - S.card := by
      dsimp [Y, n]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
    have hSn : S.card ≤ n := by simpa [n] using Finset.card_le_univ S
    omega
  have hn_pos : 0 < n := by omega
  have h2Y : 2 * Y.card ≤ n := by omega
  have hcutY : s * Y.card ≤ cutEdgeCount Γ S := by
    rw [← cutEdgeCount_symm Γ S]
    exact hcut Y h2Y
  have hMY : M ⊆ Y := cfsFrontierSet_subset_compl Γ s S
  have hpart : Y = M ∪ (Y \ M) := (Finset.union_sdiff_of_subset hMY).symm
  have hdisj : Disjoint M (Y \ M) := Finset.disjoint_sdiff
  have hsum_cut : 2 * n * cutEdgeCount Γ S =
      ∑ z ∈ M, 2 * n * (S.filter (Γ.Adj z)).card +
        ∑ z ∈ Y \ M, 2 * n * (S.filter (Γ.Adj z)).card := by
    rw [cutEdgeCount_eq_sum_deg, Finset.mul_sum, ← Finset.sum_union hdisj, ← hpart]
  have hSn : S.card ≤ n := by omega
  have hsum_M : ∑ z ∈ M, 2 * n * (S.filter (Γ.Adj z)).card ≤ M.card * (2 * n * n) := by
    calc
      ∑ z ∈ M, 2 * n * (S.filter (Γ.Adj z)).card
        ≤ ∑ _z ∈ M, 2 * n * n := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have hdeg : (S.filter (Γ.Adj z)).card ≤ n :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans hSn
          exact Nat.mul_le_mul_left (2 * n) hdeg
      _ = M.card * (2 * n * n) := by simp
  have hsum_YM : ∑ z ∈ Y \ M, 2 * n * (S.filter (Γ.Adj z)).card ≤ Y.card * (s * n) := by
    have hYM_le : (Y \ M).card ≤ Y.card := Finset.card_le_card Finset.sdiff_subset
    calc
      ∑ z ∈ Y \ M, 2 * n * (S.filter (Γ.Adj z)).card
        ≤ ∑ _z ∈ Y \ M, s * n := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzY : z ∈ Y := (Finset.mem_sdiff.mp hz).1
          have hzM : z ∉ M := (Finset.mem_sdiff.mp hz).2
          have hnot : ¬ (s * S.card ≤ 2 * n * (S.filter (Γ.Adj z)).card) := by
            intro hge
            exact hzM (Finset.mem_filter.mpr ⟨hzY, hge⟩)
          have hlt : 2 * n * (S.filter (Γ.Adj z)).card ≤ s * S.card := by omega
          exact hlt.trans (Nat.mul_le_mul_left s hSn)
      _ = (Y \ M).card * (s * n) := by simp
      _ ≤ Y.card * (s * n) := Nat.mul_le_mul_right _ hYM_le
  have hlow : 2 * n * (s * Y.card) ≤ 2 * n * cutEdgeCount Γ S :=
    Nat.mul_le_mul_left (2 * n) hcutY
  have hsY_le : s * Y.card ≤ 2 * n * M.card := by
    have hcomb : n * (s * Y.card) ≤ n * (2 * n * M.card) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hcomb hn_pos
  have hM_pos : 1 ≤ M.card := by
    by_contra hM0
    have hz : M.card = 0 := by omega
    rw [hz, Nat.mul_zero] at hsY_le
    have hpos : 0 < s * Y.card := Nat.mul_pos hs_pos hY_pos
    omega
  have hlt_Bs : s * Y.card < s * (B * M.card) := by
    calc
      s * Y.card ≤ (2 * n) * M.card := hsY_le
      _ < (B * s) * M.card := Nat.mul_lt_mul_of_pos_right hBs hM_pos
      _ = s * (B * M.card) := by ring
  have hY_lt : Y.card < M.card * B := by
    rw [mul_comm]
    exact Nat.lt_of_mul_lt_mul_left hlt_Bs
  have hB_pos : 0 < B := by
    by_contra hB0
    have hz : B = 0 := by omega
    simp [hz] at hBs
  have hdiv_lt : Y.card / B < M.card := (Nat.div_lt_iff_lt_mul hB_pos).mpr hY_lt
  omega

open scoped Classical in
/-- Within `L_max = 1 + (k + 2) * (2 * B)` steps (`B = 2 ^ (k / 32 + k / 64 + 6)`), the CFS ball
around any vertex `x` covers all of `Finset.univ`. -/
lemma cfsBall_eq_univ {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
            Nat.log 2 (Fintype.card V) / 64 - 4) * X.card ≤ cutEdgeCount Γ X)
    (x : V) :
    let k := Nat.log 2 (Fintype.card V)
    let s := 2 ^ (k - k / 32 - k / 64 - 4)
    let B := 2 ^ (k / 32 + k / 64 + 6)
    cfsBall Γ s x (1 + (k + 2) * (2 * B)) = Finset.univ := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  let s_exp := k - k / 32 - k / 64 - 4
  let s := 2 ^ s_exp
  let B := 2 ^ (k / 32 + k / 64 + 6)
  change cfsBall Γ s x (1 + (k + 2) * (2 * B)) = Finset.univ
  have hn_pos : 0 < n := by
    by_contra h0
    have hz : n = 0 := by omega
    simp [k, hz] at hk
  have hn_lt_pow : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hs_exp_ge : 1 ≤ s_exp := by omega
  have hs_pos : 1 ≤ s := Nat.one_le_pow _ 2 (by norm_num)
  have hB_pos : 1 ≤ B := Nat.one_le_pow _ 2 (by norm_num)
  have hBs_eq : B * s = 2 ^ (k + 2) := by
    dsimp [B, s, s_exp]
    rw [← pow_add]
    congr 1
    omega
  have hBs_gt : 2 * n < B * s := by
    rw [hBs_eq, show k + 2 = (k + 1) + 1 by omega, pow_succ']
    omega
  -- Phase 1: After `1 + 2 * B` steps, `n < 2 * (cfsBall Γ s x (1 + 2 * B)).card`.
  let i₀ := 1 + 2 * B
  have hPhase1 : n < 2 * (cfsBall Γ s x i₀).card := by
    by_contra hle
    have hle' : 2 * (cfsBall Γ s x i₀).card ≤ n := by omega
    have hgrow : ∀ j ≤ 2 * B, j * (s / 2) ≤ (cfsBall Γ s x (1 + j)).card := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_le : j ≤ 2 * B := by omega
        have hsub : cfsBall Γ s x (1 + j) ⊆ cfsBall Γ s x i₀ :=
          cfsBall_mono Γ s x (by dsimp [i₀]; omega)
        have h2S : 2 * (cfsBall Γ s x (1 + j)).card ≤ n :=
          (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hle'
        have hS1 : 1 ≤ (cfsBall Γ s x (1 + j)).card := by
          have hx_mem : x ∈ cfsBall Γ s x (1 + j) :=
            cfsBall_mono Γ s x (Nat.zero_le _) (mem_cfsBall_zero Γ s x)
          exact Finset.card_pos.mpr ⟨x, hx_mem⟩
        have hM := cfsFrontierSet_card_regime1 hcut hS1 h2S
        have hsucc : cfsBall Γ s x (1 + (j + 1)) =
            cfsBall Γ s x (1 + j) ∪ cfsFrontierSet Γ s (cfsBall Γ s x (1 + j)) := by
          rw [show 1 + (j + 1) = (1 + j) + 1 by omega]
          exact cfsBall_succ_eq Γ s x (by omega)
        rw [hsucc, Finset.card_union_of_disjoint (disjoint_cfsFrontierSet Γ s _)]
        have ihj := ih hj_le
        calc
          (j + 1) * (s / 2) = j * (s / 2) + s / 2 := by ring
          _ ≤ (cfsBall Γ s x (1 + j)).card +
                (cfsFrontierSet Γ s (cfsBall Γ s x (1 + j))).card := add_le_add ihj hM
    have htop := hgrow (2 * B) le_rfl
    have h2s : 2 * (s / 2) = s := by
      dsimp [s]
      have hsplit : 2 ^ s_exp = 2 * 2 ^ (s_exp - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hsplit, Nat.mul_div_cancel_left _ (by norm_num)]
    have hBs_le : B * s ≤ (cfsBall Γ s x i₀).card := by
      have : (2 * B) * (s / 2) = B * (2 * (s / 2)) := by ring
      rw [h2s] at this
      exact this ▸ htop
    have hcard_le_n : (cfsBall Γ s x i₀).card ≤ n := by
      simpa [n] using Finset.card_le_univ (cfsBall Γ s x i₀)
    omega
  -- Phase 2: From `i₀` onward, `(univ \ cfsBall Γ s x i).card` halves every `2 * B` steps.
  let y : ℕ → ℕ := fun i ↦ (Finset.univ \ cfsBall Γ s x i).card
  have hy_anti : ∀ {a b : ℕ}, a ≤ b → y b ≤ y a := by
    intro a b hab
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl (cfsBall_mono Γ s x hab))
  have hy_step : ∀ i, i₀ ≤ i → 1 ≤ y i → y (i + 1) + (y i / B + 1) ≤ y i := by
    intro i hi hy_pos
    have hS_gt : n < 2 * (cfsBall Γ s x i).card :=
      lt_of_lt_of_le hPhase1 (Nat.mul_le_mul_left 2 (Finset.card_le_card (cfsBall_mono Γ s x hi)))
    have hM : y i / B + 1 ≤ (cfsFrontierSet Γ s (cfsBall Γ s x i)).card :=
      cfsFrontierSet_card_regime2 hs_pos hBs_gt hcut hS_gt hy_pos
    have hsucc : cfsBall Γ s x (i + 1) =
        cfsBall Γ s x i ∪ cfsFrontierSet Γ s (cfsBall Γ s x i) :=
      cfsBall_succ_eq Γ s x (by dsimp [i₀] at hi; omega)
    have hsdiff_eq : Finset.univ \ cfsBall Γ s x (i + 1) =
        (Finset.univ \ cfsBall Γ s x i) \ cfsFrontierSet Γ s (cfsBall Γ s x i) := by
      ext w
      simp [hsucc]
    have hcard_next : y (i + 1) = y i - (cfsFrontierSet Γ s (cfsBall Γ s x i)).card := by
      dsimp [y]
      rw [hsdiff_eq, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (cfsFrontierSet_subset_compl Γ s _)]
    have hM_le_y : (cfsFrontierSet Γ s (cfsBall Γ s x i)).card ≤ y i :=
      Finset.card_le_card (cfsFrontierSet_subset_compl Γ s _)
    rw [hcard_next]
    omega
  have hy_halve : ∀ i, i₀ ≤ i → y (i + 2 * B) ≤ y i / 2 := by
    intro i hi
    by_contra hgt
    have hgt' : y i / 2 < y (i + 2 * B) := by omega
    let step := (y i / 2) / B + 1
    have hlin : ∀ t ≤ 2 * B, y (i + t) + t * step ≤ y i := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have ht_le : t ≤ 2 * B := by omega
        have hyt_gt : y i / 2 < y (i + t) :=
          lt_of_lt_of_le hgt' (hy_anti (by omega))
        have hyt_pos : 1 ≤ y (i + t) := by omega
        have hdiv_le : (y i / 2) / B ≤ y (i + t) / B :=
          Nat.div_le_div_right (le_of_lt hyt_gt)
        have hst := hy_step (i + t) (by omega) hyt_pos
        have iht := ih ht_le
        have hstep_le : step ≤ y (i + t) / B + 1 := by
          dsimp [step]
          omega
        rw [show i + (t + 1) = (i + t) + 1 by omega]
        calc
          y ((i + t) + 1) + (t + 1) * step
            = y ((i + t) + 1) + step + t * step := by ring
          _ ≤ y ((i + t) + 1) + (y (i + t) / B + 1) + t * step := by omega
          _ ≤ y (i + t) + t * step := Nat.add_le_add_right hst _
          _ ≤ y i := iht
    have htop := hlin (2 * B) le_rfl
    have hmul_gt : y i < (2 * B) * step := by
      dsimp [step]
      have hmod : (y i / 2) % B < B := Nat.mod_lt _ hB_pos
      have hdiv_mod := Nat.div_add_mod (y i / 2) B
      have hy_half : y i ≤ 2 * (y i / 2) + 1 := by omega
      nlinarith
    omega
  have hy_iter : ∀ r, y (i₀ + r * (2 * B)) ≤ y i₀ / 2 ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have h1 : i₀ + (r + 1) * (2 * B) = (i₀ + r * (2 * B)) + 2 * B := by ring
      rw [h1]
      have h2 := hy_halve (i₀ + r * (2 * B)) (by omega)
      calc
        y ((i₀ + r * (2 * B)) + 2 * B) ≤ y (i₀ + r * (2 * B)) / 2 := h2
        _ ≤ (y i₀ / 2 ^ r) / 2 := Nat.div_le_div_right ih
        _ = y i₀ / (2 ^ r * 2) := Nat.div_div_eq_div_mul _ _ _
        _ = y i₀ / 2 ^ (r + 1) := by rw [pow_succ]
  have hy_end : y (1 + (k + 2) * (2 * B)) = 0 := by
    have heq_idx : 1 + (k + 2) * (2 * B) = i₀ + (k + 1) * (2 * B) := by
      dsimp [i₀]
      ring
    rw [heq_idx]
    have hle := hy_iter (k + 1)
    have hy0_lt : y i₀ < 2 ^ (k + 1) := by
      have hy0_n : y i₀ ≤ n := by simpa [y, n] using Finset.card_le_univ _
      omega
    have hdiv0 : y i₀ / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt hy0_lt
    omega
  have hsdiff_empty : Finset.univ \ cfsBall Γ s x (1 + (k + 2) * (2 * B)) = ∅ :=
    Finset.card_eq_zero.mp hy_end
  ext z
  simp only [Finset.mem_univ, iff_true]
  by_contra hnot
  have hmem : z ∈ Finset.univ \ cfsBall Γ s x (1 + (k + 2) * (2 * B)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩
  rw [hsdiff_empty] at hmem
  exact Finset.notMem_empty z hmem

/-- Maximum number of CFS ball expansion steps `1 + (k + 2) * (2 * 2 ^ (k / 32 + k / 64 + 6))`. -/
def cfsMaxSteps (k : ℕ) : ℕ :=
  1 + (k + 2) * (2 * 2 ^ (k / 32 + k / 64 + 6))

lemma cfsMaxSteps_pos (k : ℕ) : 1 ≤ cfsMaxSteps k := by
  unfold cfsMaxSteps
  omega

lemma cfsMaxSteps_le_pow {k : ℕ} (hk : 400 ≤ k) :
    cfsMaxSteps k ≤ 2 ^ (k / 16 + 13) := by
  have hm8 : 8 ≤ k / 64 + 2 := by omega
  have hexp8 := eight_mul_add_le_two_pow hm8
  have hk3 : k + 3 ≤ 2 ^ (k / 64 + 5) := by
    have hlin : k + 3 ≤ 8 * (8 * (k / 64 + 2) + 32) := by omega
    have hpow : 8 * 2 ^ (k / 64 + 2) = 2 ^ (k / 64 + 5) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      congr 1
      omega
    exact hlin.trans ((Nat.mul_le_mul_left 8 hexp8).trans (le_of_eq hpow))
  have h1 : cfsMaxSteps k ≤ (k + 3) * 2 ^ (k / 32 + k / 64 + 7) := by
    unfold cfsMaxSteps
    have h2 : 2 * 2 ^ (k / 32 + k / 64 + 6) = 2 ^ (k / 32 + k / 64 + 7) := by
      rw [← pow_succ']
    rw [h2]
    have hpos : 1 ≤ 2 ^ (k / 32 + k / 64 + 7) := Nat.one_le_pow _ 2 (by norm_num)
    nlinarith
  have hprod : (k + 3) * 2 ^ (k / 32 + k / 64 + 7) ≤
      2 ^ (k / 64 + 5 + (k / 32 + k / 64 + 7)) := by
    rw [Nat.pow_add 2 (k / 64 + 5) (k / 32 + k / 64 + 7)]
    exact Nat.mul_le_mul_right _ hk3
  have hexp_le : k / 64 + 5 + (k / 32 + k / 64 + 7) ≤ k / 16 + 13 := by omega
  exact h1.trans (hprod.trans (Nat.pow_le_pow_right (by norm_num) hexp_le))

lemma cfsMaxSteps_add_two_le {k : ℕ} (hk : 400 ≤ k) :
    cfsMaxSteps k + 2 ≤ 2 ^ (k / 16 + 15) := by
  have h1 := cfsMaxSteps_le_pow hk
  have h2 : 2 ^ (k / 16 + 13) + 2 ≤ 2 ^ (k / 16 + 15) := by
    have hge : 1 ≤ 2 ^ (k / 16 + 13) := Nat.one_le_pow _ 2 (by norm_num)
    have hmul : 2 ^ (k / 16 + 15) = 4 * 2 ^ (k / 16 + 13) := by
      rw [show k / 16 + 15 = 2 + (k / 16 + 13) by omega, pow_add]
      norm_num
    omega
  omega

open scoped Classical in
/-- Pre-sampling degree lower bounds in `Γ` for `Finset.univ` and every CFS frontier vertex. -/
lemma cfs_base_deg_bounds {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
            Nat.log 2 (Fintype.card V) / 64 - 4) * X.card ≤ cutEdgeCount Γ X) :
    let k := Nat.log 2 (Fintype.card V)
    let s_exp := k - k / 32 - k / 64 - 4
    let s := 2 ^ s_exp
    (∀ z : V, 2 ^ (2 * s_exp - k - 2) ≤ (Finset.univ.filter (Γ.Adj z)).card) ∧
    (∀ (x : V) (i : ℕ), 1 ≤ i → ∀ z ∈ cfsFrontierSet Γ s (cfsBall Γ s x i),
      2 ^ (2 * s_exp - k - 2) ≤ ((cfsBall Γ s x i).filter (Γ.Adj z)).card) := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  let s_exp := k - k / 32 - k / 64 - 4
  let s := 2 ^ s_exp
  have hn_pos : 0 < n := by
    by_contra h0
    have hz : n = 0 := by omega
    simp [k, hz] at hk
  have hn_ge_pow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn2 : 2 ≤ n := by
    have h400 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn_lt_pow : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  refine ⟨?_, ?_⟩
  · intro z
    have h1 : s * ({z} : Finset V).card ≤ cutEdgeCount Γ {z} := hcut {z} (by simpa using hn2)
    rw [cutEdgeCount_singleton, Finset.card_singleton, mul_one] at h1
    have hpow : 2 ^ (2 * s_exp - k - 2) ≤ s :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [s_exp]; omega)
    exact hpow.trans h1
  · intro x i hi z hz
    have hball_ge : s ≤ (cfsBall Γ s x i).card := by
      have h1 : s + 1 ≤ (cfsBall Γ s x 1).card := card_cfsBall_one_ge hn2 hcut x
      have hsub := Finset.card_le_card (cfsBall_mono Γ s x hi)
      omega
    have hfront : s * (cfsBall Γ s x i).card ≤
        2 * n * ((cfsBall Γ s x i).filter (Γ.Adj z)).card :=
      (Finset.mem_filter.mp hz).2
    have hss : 2 ^ (k + 2) * 2 ^ (2 * s_exp - k - 2) = s * s := by
      dsimp [s, s_exp]
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have h2n : 2 * n ≤ 2 ^ (k + 2) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
      omega
    have hmul : 2 ^ (k + 2) * 2 ^ (2 * s_exp - k - 2) ≤
        2 ^ (k + 2) * ((cfsBall Γ s x i).filter (Γ.Adj z)).card := by
      calc
        2 ^ (k + 2) * 2 ^ (2 * s_exp - k - 2) = s * s := hss
        _ ≤ s * (cfsBall Γ s x i).card := Nat.mul_le_mul_left s hball_ge
        _ ≤ (2 * n) * ((cfsBall Γ s x i).filter (Γ.Adj z)).card := hfront
        _ ≤ 2 ^ (k + 2) * ((cfsBall Γ s x i).filter (Γ.Adj z)).card :=
            Nat.mul_le_mul_right _ h2n
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

open scoped Classical in
/-- Deterministic sufficient condition on `U ⊆ V` ensuring `IsReservoirRouter Γ U`. -/
def IsGoodReservoir {V : Type*} [Fintype V] (Γ : SimpleGraph V) (U : Finset V) : Prop :=
  let k := Nat.log 2 (Fintype.card V)
  let s_exp := k - k / 32 - k / 64 - 4
  let s := 2 ^ s_exp
  let deg_exp := 2 * s_exp - k - 5 - k / 16
  (∀ z : V, 2 ^ deg_exp ≤ (U ∩ Finset.univ.filter (Γ.Adj z)).card) ∧
  (∀ (x : V) (j : ℕ), j < cfsMaxSteps k →
    ∀ z ∈ cfsFrontierSet Γ s (cfsBall Γ s x (j + 1)),
      2 ^ deg_exp ≤ (U ∩ (cfsBall Γ s x (j + 1)).filter (Γ.Adj z)).card)

open scoped Classical in
/-- Pre-split reservoir density condition (factor `4` slack before the fair-coin split). -/
private def IsPreGoodReservoir {V : Type*} [Fintype V] (Γ : SimpleGraph V) (U : Finset V) : Prop :=
  let k := Nat.log 2 (Fintype.card V)
  let s_exp := k - k / 32 - k / 64 - 4
  let s := 2 ^ s_exp
  let deg_exp := 2 * s_exp - k - 5 - k / 16
  (∀ z : V, 4 * 2 ^ deg_exp ≤ (U ∩ Finset.univ.filter (Γ.Adj z)).card) ∧
  (∀ (x : V) (j : ℕ), j < cfsMaxSteps k →
    ∀ z ∈ cfsFrontierSet Γ s (cfsBall Γ s x (j + 1)),
      4 * 2 ^ deg_exp ≤ (U ∩ (cfsBall Γ s x (j + 1)).filter (Γ.Adj z)).card)

open scoped Classical in
private lemma sum_bad_not_preGood_le {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
            Nat.log 2 (Fintype.card V) / 64 - 4) * X.card ≤ cutEdgeCount Γ X) :
    ∑ U ∈ badSubsets (Finset.univ : Finset V) (fun U ↦ ¬ IsPreGoodReservoir Γ U),
      bernWeight (Finset.univ : Finset V)
        (1 / (2 : ℝ) ^ (Nat.log 2 (Fintype.card V) / 16)) U ≤ 1 / 32 := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  have hn_lt_pow : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  let s_exp := k - k / 32 - k / 64 - 4
  let s := 2 ^ s_exp
  let deg_exp := 2 * s_exp - k - 5 - k / 16
  obtain ⟨hdeg_univ, hdeg_front⟩ := cfs_base_deg_bounds hk hcut
  let A : Finset V := Finset.univ
  let p : ℝ := 1 / (2 : ℝ) ^ (k / 16)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  let r_tail := 3 * k + 9
  have hr_le_deg2 : r_tail ≤ 2 ^ (deg_exp - 2) := by
    have hm8 : 8 ≤ deg_exp - 2 := by
      dsimp [deg_exp, s_exp]
      omega
    have hexp := eight_mul_add_le_two_pow hm8
    have hlin : r_tail ≤ 8 * (deg_exp - 2) + 32 := by
      dsimp [r_tail, deg_exp, s_exp]
      omega
    exact hlin.trans hexp
  have htail_B : ∀ B : Finset V, 2 ^ (2 * s_exp - k - 2) ≤ B.card →
      ∑ U ∈ badSubsets A (fun U ↦ (U ∩ B).card ≤ 4 * 2 ^ deg_exp), bernWeight A p U ≤
        (1 / 2 : ℝ) ^ r_tail := by
    intro B hB
    have hBA : B ⊆ A := Finset.subset_univ B
    have hμ_ge : ((8 * 2 ^ deg_exp : ℕ) : ℝ) ≤ p * (B.card : ℝ) := by
      dsimp [p]
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hnat : (8 * 2 ^ deg_exp) * 2 ^ (k / 16) ≤ B.card := by
        have hpow : (8 * 2 ^ deg_exp) * 2 ^ (k / 16) = 2 ^ (2 * s_exp - k - 2) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]
          congr 1
          dsimp [deg_exp, s_exp]
          omega
        exact hpow.symm ▸ hB
      exact_mod_cast hnat
    have hT_le : ((4 * 2 ^ deg_exp : ℕ) : ℝ) ≤ p * (B.card : ℝ) / 2 := by
      have : (2 : ℝ) * ((4 * 2 ^ deg_exp : ℕ) : ℝ) = ((8 * 2 ^ deg_exp : ℕ) : ℝ) := by
        push_cast
        ring
      linarith
    have hr_le : (r_tail : ℝ) ≤ p * (B.card : ℝ) / 8 := by
      have hr_nat : 8 * r_tail ≤ 8 * 2 ^ deg_exp := by
        have hle : 2 ^ (deg_exp - 2) ≤ 2 ^ deg_exp :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.mul_le_mul_left 8 (hr_le_deg2.trans hle)
      have hr_r : (8 : ℝ) * (r_tail : ℝ) ≤ p * (B.card : ℝ) := by
        calc
          (8 : ℝ) * (r_tail : ℝ) = ((8 * r_tail : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((8 * 2 ^ deg_exp : ℕ) : ℝ) := by exact_mod_cast hr_nat
          _ ≤ p * (B.card : ℝ) := hμ_ge
      linarith
    exact chernoff_lower_tail hBA hp0 hp1 hT_le hr_le
  let I₂ := (Finset.univ : Finset V) ×ˢ Finset.range (cfsMaxSteps k) ×ˢ (Finset.univ : Finset V)
  have hcard_I₂ : I₂.card ≤ 2 ^ (3 * k + 3) := by
    have h1 : I₂.card = n * (cfsMaxSteps k * n) := by
      simp [I₂, Finset.card_product, n]
    have hL : cfsMaxSteps k ≤ 2 ^ k :=
      (cfsMaxSteps_le_pow hk).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hn1 : n ≤ 2 ^ (k + 1) := le_of_lt hn_lt_pow
    rw [h1]
    calc
      n * (cfsMaxSteps k * n) ≤ 2 ^ (k + 1) * (2 ^ k * 2 ^ (k + 1)) :=
        Nat.mul_le_mul hn1 (Nat.mul_le_mul hL hn1)
      _ = 2 ^ (3 * k + 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (3 * k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let BadUnivZ : V → Finset V → Prop := fun z U ↦
    (U ∩ Finset.univ.filter (Γ.Adj z)).card ≤ 4 * 2 ^ deg_exp
  let BadFrontT : V × ℕ × V → Finset V → Prop := fun t U ↦
    t.2.2 ∈ cfsFrontierSet Γ s (cfsBall Γ s t.1 (t.2.1 + 1)) ∧
      (U ∩ (cfsBall Γ s t.1 (t.2.1 + 1)).filter (Γ.Adj t.2.2)).card ≤ 4 * 2 ^ deg_exp
  let BadPre : Finset V → Prop := fun U ↦
    (∃ z ∈ (Finset.univ : Finset V), BadUnivZ z U) ∨ (∃ t ∈ I₂, BadFrontT t U)
  have hsum_UnivZ : ∑ U ∈ badSubsets A (fun U ↦ ∃ z ∈ (Finset.univ : Finset V), BadUnivZ z U),
      bernWeight A p U ≤ 1 / 64 := by
    have hbi := sum_bernWeight_biUnion_bad_le A hp0 hp1 (Finset.univ : Finset V) BadUnivZ
    have hle : ∑ z ∈ (Finset.univ : Finset V), ∑ U ∈ badSubsets A (BadUnivZ z), bernWeight A p U ≤
        (n : ℝ) * (1 / 2 : ℝ) ^ r_tail := by
      calc
        ∑ z ∈ (Finset.univ : Finset V), ∑ U ∈ badSubsets A (BadUnivZ z), bernWeight A p U
          ≤ ∑ _z ∈ (Finset.univ : Finset V), (1 / 2 : ℝ) ^ r_tail :=
            Finset.sum_le_sum fun z _ ↦ htail_B _ (hdeg_univ z)
        _ = (n : ℝ) * (1 / 2 : ℝ) ^ r_tail := by simp [n]
    have hn_r : (n : ℝ) ≤ (2 : ℝ) ^ (3 * k + 3) := by
      have : n ≤ 2 ^ (3 * k + 3) :=
        (le_of_lt hn_lt_pow).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have hcancel : (2 : ℝ) ^ (3 * k + 3) * (1 / 2 : ℝ) ^ r_tail = 1 / 64 := by
      dsimp [r_tail]
      rw [show 3 * k + 9 = (3 * k + 3) + 6 by omega, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
      norm_num
    exact hbi.trans (hle.trans ((mul_le_mul_of_nonneg_right hn_r (by positivity)).trans
      (le_of_eq hcancel)))
  have hsum_FrontT : ∑ U ∈ badSubsets A (fun U ↦ ∃ t ∈ I₂, BadFrontT t U),
      bernWeight A p U ≤ 1 / 64 := by
    have hbi := sum_bernWeight_biUnion_bad_le A hp0 hp1 I₂ BadFrontT
    have hle : ∑ t ∈ I₂, ∑ U ∈ badSubsets A (BadFrontT t), bernWeight A p U ≤
        (I₂.card : ℝ) * (1 / 2 : ℝ) ^ r_tail := by
      calc
        ∑ t ∈ I₂, ∑ U ∈ badSubsets A (BadFrontT t), bernWeight A p U
          ≤ ∑ _t ∈ I₂, (1 / 2 : ℝ) ^ r_tail := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            by_cases hmem : t.2.2 ∈ cfsFrontierSet Γ s (cfsBall Γ s t.1 (t.2.1 + 1))
            · have hsub : badSubsets A (BadFrontT t) ⊆
                  badSubsets A (fun U ↦
                    (U ∩ (cfsBall Γ s t.1 (t.2.1 + 1)).filter (Γ.Adj t.2.2)).card ≤
                      4 * 2 ^ deg_exp) := by
                intro U hU
                simp only [mem_badSubsets] at hU ⊢
                exact ⟨hU.1, hU.2.2⟩
              have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun U _ _ ↦ bernWeight_nonneg A hp0 hp1 U)
              exact hsum_sub.trans (htail_B _ (hdeg_front t.1 (t.2.1 + 1) (by omega) t.2.2 hmem))
            · have hempty : badSubsets A (BadFrontT t) = ∅ := by
                ext U
                simp [BadFrontT, hmem]
              rw [hempty, Finset.sum_empty]
              positivity
        _ = (I₂.card : ℝ) * (1 / 2 : ℝ) ^ r_tail := by simp
    have hcard_r : (I₂.card : ℝ) ≤ (2 : ℝ) ^ (3 * k + 3) := by exact_mod_cast hcard_I₂
    have hcancel : (2 : ℝ) ^ (3 * k + 3) * (1 / 2 : ℝ) ^ r_tail = 1 / 64 := by
      dsimp [r_tail]
      rw [show 3 * k + 9 = (3 * k + 3) + 6 by omega, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
      norm_num
    exact hbi.trans (hle.trans ((mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans
      (le_of_eq hcancel)))
  have hBadPre_le : ∑ U ∈ badSubsets A BadPre, bernWeight A p U ≤ 1 / 32 := by
    have hor := sum_bernWeight_or_bad_le A hp0 hp1
      (fun U ↦ ∃ z ∈ (Finset.univ : Finset V), BadUnivZ z U)
      (fun U ↦ ∃ t ∈ I₂, BadFrontT t U)
    linarith
  have hsub_pre : badSubsets A (fun U ↦ ¬ IsPreGoodReservoir Γ U) ⊆ badSubsets A BadPre := by
    intro U hU
    simp only [mem_badSubsets] at hU ⊢
    refine ⟨hU.1, ?_⟩
    by_contra hnot
    apply hU.2
    dsimp [BadPre] at hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2⟩
    change (∀ z : V, 4 * 2 ^ deg_exp ≤ (U ∩ Finset.univ.filter (Γ.Adj z)).card) ∧
      (∀ (x : V) (j : ℕ), j < cfsMaxSteps k →
        ∀ z ∈ cfsFrontierSet Γ s (cfsBall Γ s x (j + 1)),
          4 * 2 ^ deg_exp ≤ (U ∩ (cfsBall Γ s x (j + 1)).filter (Γ.Adj z)).card)
    refine ⟨fun z ↦ ?_, fun x j hj z hz_mem ↦ ?_⟩
    · have hz := h1 z (Finset.mem_univ z)
      dsimp [BadUnivZ] at hz
      omega
    · have ht_mem : (x, j, z) ∈ I₂ := by simp [I₂, hj]
      by_contra hlt
      exact h2 (x, j, z) ht_mem ⟨hz_mem, by dsimp only; omega⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_pre
    (fun U _ _ ↦ bernWeight_nonneg A hp0 hp1 U)).trans hBadPre_le

open scoped Classical in
private lemma sum_bad_split_not_good_le {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (U_12 : Finset V) (hpre : IsPreGoodReservoir Γ U_12) :
    ∑ U ∈ badSubsets U_12 (fun U ↦ ¬ IsGoodReservoir Γ U),
      bernWeight U_12 (1 / 2) U ≤ 1 / 32 := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  have hn_lt_pow : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  let s_exp := k - k / 32 - k / 64 - 4
  let s := 2 ^ s_exp
  let deg_exp := 2 * s_exp - k - 5 - k / 16
  let r_tail := 3 * k + 9
  have hr_le_deg2 : r_tail ≤ 2 ^ (deg_exp - 2) := by
    have hm8 : 8 ≤ deg_exp - 2 := by
      dsimp [deg_exp, s_exp]
      omega
    have hexp := eight_mul_add_le_two_pow hm8
    have hlin : r_tail ≤ 8 * (deg_exp - 2) + 32 := by
      dsimp [r_tail, deg_exp, s_exp]
      omega
    exact hlin.trans hexp
  let I₂ := (Finset.univ : Finset V) ×ˢ Finset.range (cfsMaxSteps k) ×ˢ (Finset.univ : Finset V)
  have hcard_I₂ : I₂.card ≤ 2 ^ (3 * k + 3) := by
    have h1 : I₂.card = n * (cfsMaxSteps k * n) := by
      simp [I₂, Finset.card_product, n]
    have hL : cfsMaxSteps k ≤ 2 ^ k :=
      (cfsMaxSteps_le_pow hk).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hn1 : n ≤ 2 ^ (k + 1) := le_of_lt hn_lt_pow
    rw [h1]
    calc
      n * (cfsMaxSteps k * n) ≤ 2 ^ (k + 1) * (2 ^ k * 2 ^ (k + 1)) :=
        Nat.mul_le_mul hn1 (Nat.mul_le_mul hL hn1)
      _ = 2 ^ (3 * k + 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (3 * k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp0' : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1' : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit_B : ∀ B : Finset V, 4 * 2 ^ deg_exp ≤ (U_12 ∩ B).card →
      ∑ U ∈ badSubsets U_12 (fun U ↦ (U ∩ (U_12 ∩ B)).card ≤ 2 ^ deg_exp),
        bernWeight U_12 (1 / 2) U ≤ (1 / 2 : ℝ) ^ r_tail := by
    intro B hB
    have hBA : U_12 ∩ B ⊆ U_12 := Finset.inter_subset_left
    have hT_le : ((2 ^ deg_exp : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * ((U_12 ∩ B).card : ℝ) / 2 := by
      have h4r : (4 : ℝ) * ((2 ^ deg_exp : ℕ) : ℝ) ≤ ((U_12 ∩ B).card : ℝ) := by
        calc
          (4 : ℝ) * ((2 ^ deg_exp : ℕ) : ℝ) = ((4 * 2 ^ deg_exp : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((U_12 ∩ B).card : ℝ) := by exact_mod_cast hB
      linarith
    have hr_le : (r_tail : ℝ) ≤ (1 / 2 : ℝ) * ((U_12 ∩ B).card : ℝ) / 8 := by
      have h16 : 16 * r_tail ≤ 4 * 2 ^ deg_exp := by
        have hpow4 : 4 * 2 ^ (deg_exp - 2) = 2 ^ deg_exp := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
          congr 1
          dsimp [deg_exp, s_exp]
          omega
        calc
          16 * r_tail ≤ 16 * 2 ^ (deg_exp - 2) := Nat.mul_le_mul_left 16 hr_le_deg2
          _ = 4 * (4 * 2 ^ (deg_exp - 2)) := by ring
          _ = 4 * 2 ^ deg_exp := by rw [hpow4]
      have h16_r : (16 : ℝ) * (r_tail : ℝ) ≤ ((U_12 ∩ B).card : ℝ) := by
        have : ((16 * r_tail : ℕ) : ℝ) ≤ ((U_12 ∩ B).card : ℝ) := by
          exact_mod_cast (h16.trans hB)
        push_cast at this
        exact this
      linarith
    exact chernoff_lower_tail hBA hp0' hp1' hT_le hr_le
  let BadSpUnivZ : V → Finset V → Prop := fun z U ↦
    (U ∩ (U_12 ∩ Finset.univ.filter (Γ.Adj z))).card ≤ 2 ^ deg_exp
  let BadSpFrontT : V × ℕ × V → Finset V → Prop := fun t U ↦
    t.2.2 ∈ cfsFrontierSet Γ s (cfsBall Γ s t.1 (t.2.1 + 1)) ∧
      (U ∩ (U_12 ∩ (cfsBall Γ s t.1 (t.2.1 + 1)).filter (Γ.Adj t.2.2))).card ≤ 2 ^ deg_exp
  let BadSp : Finset V → Prop := fun U ↦
    (∃ z ∈ (Finset.univ : Finset V), BadSpUnivZ z U) ∨ (∃ t ∈ I₂, BadSpFrontT t U)
  have hsum_SpUnivZ : ∑ U ∈ badSubsets U_12 (fun U ↦ ∃ z ∈ (Finset.univ : Finset V), BadSpUnivZ z U),
      bernWeight U_12 (1 / 2) U ≤ 1 / 64 := by
    have hbi := sum_bernWeight_biUnion_bad_le U_12 hp0' hp1' (Finset.univ : Finset V) BadSpUnivZ
    have hle : ∑ z ∈ (Finset.univ : Finset V),
        ∑ U ∈ badSubsets U_12 (BadSpUnivZ z), bernWeight U_12 (1 / 2) U ≤
        (n : ℝ) * (1 / 2 : ℝ) ^ r_tail := by
      calc
        ∑ z ∈ (Finset.univ : Finset V),
            ∑ U ∈ badSubsets U_12 (BadSpUnivZ z), bernWeight U_12 (1 / 2) U
          ≤ ∑ _z ∈ (Finset.univ : Finset V), (1 / 2 : ℝ) ^ r_tail :=
            Finset.sum_le_sum fun z _ ↦ hsplit_B _ (hpre.1 z)
        _ = (n : ℝ) * (1 / 2 : ℝ) ^ r_tail := by simp [n]
    have hn_r : (n : ℝ) ≤ (2 : ℝ) ^ (3 * k + 3) := by
      have : n ≤ 2 ^ (3 * k + 3) :=
        (le_of_lt hn_lt_pow).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have hcancel : (2 : ℝ) ^ (3 * k + 3) * (1 / 2 : ℝ) ^ r_tail = 1 / 64 := by
      dsimp [r_tail]
      rw [show 3 * k + 9 = (3 * k + 3) + 6 by omega, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
      norm_num
    exact hbi.trans (hle.trans ((mul_le_mul_of_nonneg_right hn_r (by positivity)).trans
      (le_of_eq hcancel)))
  have hsum_SpFrontT : ∑ U ∈ badSubsets U_12 (fun U ↦ ∃ t ∈ I₂, BadSpFrontT t U),
      bernWeight U_12 (1 / 2) U ≤ 1 / 64 := by
    have hbi := sum_bernWeight_biUnion_bad_le U_12 hp0' hp1' I₂ BadSpFrontT
    have hle : ∑ t ∈ I₂, ∑ U ∈ badSubsets U_12 (BadSpFrontT t), bernWeight U_12 (1 / 2) U ≤
        (I₂.card : ℝ) * (1 / 2 : ℝ) ^ r_tail := by
      calc
        ∑ t ∈ I₂, ∑ U ∈ badSubsets U_12 (BadSpFrontT t), bernWeight U_12 (1 / 2) U
          ≤ ∑ _t ∈ I₂, (1 / 2 : ℝ) ^ r_tail := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            by_cases hmem : t.2.2 ∈ cfsFrontierSet Γ s (cfsBall Γ s t.1 (t.2.1 + 1))
            · have hsub : badSubsets U_12 (BadSpFrontT t) ⊆
                  badSubsets U_12 (fun U ↦
                    (U ∩ (U_12 ∩ (cfsBall Γ s t.1 (t.2.1 + 1)).filter (Γ.Adj t.2.2))).card ≤
                      2 ^ deg_exp) := by
                intro U hU
                simp only [mem_badSubsets] at hU ⊢
                exact ⟨hU.1, hU.2.2⟩
              have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun U _ _ ↦ bernWeight_nonneg U_12 hp0' hp1' U)
              have hj_lt : t.2.1 < cfsMaxSteps k := by
                simp only [I₂, Finset.mem_product, Finset.mem_range] at ht
                exact ht.2.1
              exact hsum_sub.trans (hsplit_B _ (hpre.2 t.1 t.2.1 hj_lt t.2.2 hmem))
            · have hempty : badSubsets U_12 (BadSpFrontT t) = ∅ := by
                ext U
                simp [BadSpFrontT, hmem]
              rw [hempty, Finset.sum_empty]
              positivity
        _ = (I₂.card : ℝ) * (1 / 2 : ℝ) ^ r_tail := by simp
    have hcard_r : (I₂.card : ℝ) ≤ (2 : ℝ) ^ (3 * k + 3) := by exact_mod_cast hcard_I₂
    have hcancel : (2 : ℝ) ^ (3 * k + 3) * (1 / 2 : ℝ) ^ r_tail = 1 / 64 := by
      dsimp [r_tail]
      rw [show 3 * k + 9 = (3 * k + 3) + 6 by omega, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
      norm_num
    exact hbi.trans (hle.trans ((mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans
      (le_of_eq hcancel)))
  have hBadSp_le : ∑ U ∈ badSubsets U_12 BadSp, bernWeight U_12 (1 / 2) U ≤ 1 / 32 := by
    have hor := sum_bernWeight_or_bad_le U_12 hp0' hp1'
      (fun U ↦ ∃ z ∈ (Finset.univ : Finset V), BadSpUnivZ z U)
      (fun U ↦ ∃ t ∈ I₂, BadSpFrontT t U)
    linarith
  have hsub_sp : badSubsets U_12 (fun U ↦ ¬ IsGoodReservoir Γ U) ⊆ badSubsets U_12 BadSp := by
    intro U hU
    simp only [mem_badSubsets] at hU ⊢
    have hU_sub : U ⊆ U_12 := Finset.mem_powerset.mp hU.1
    refine ⟨hU.1, ?_⟩
    by_contra hno
    apply hU.2
    dsimp [BadSp] at hno
    push Not at hno
    rcases hno with ⟨h1, h2⟩
    change (∀ z : V, 2 ^ deg_exp ≤ (U ∩ Finset.univ.filter (Γ.Adj z)).card) ∧
      (∀ (x : V) (j : ℕ), j < cfsMaxSteps k →
        ∀ z ∈ cfsFrontierSet Γ s (cfsBall Γ s x (j + 1)),
          2 ^ deg_exp ≤ (U ∩ (cfsBall Γ s x (j + 1)).filter (Γ.Adj z)).card)
    refine ⟨?_, ?_⟩
    · intro z
      have hz := h1 z (Finset.mem_univ z)
      dsimp [BadSpUnivZ] at hz
      have hinter : U ∩ (U_12 ∩ Finset.univ.filter (Γ.Adj z)) =
          U ∩ Finset.univ.filter (Γ.Adj z) := by
        rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hU_sub]
      rw [hinter] at hz
      omega
    · intro x j hj z hz_mem
      have ht_mem : (x, j, z) ∈ I₂ := by simp [I₂, hj]
      have hinter : U ∩ (U_12 ∩ (cfsBall Γ s x (j + 1)).filter (Γ.Adj z)) =
          U ∩ (cfsBall Γ s x (j + 1)).filter (Γ.Adj z) := by
        rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hU_sub]
      by_contra hlt
      exact h2 (x, j, z) ht_mem ⟨hz_mem, by rw [hinter]; omega⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_sp
    (fun U _ _ ↦ bernWeight_nonneg U_12 hp0' hp1' U)).trans hBadSp_le

open scoped Classical in
/-- Sample `U_12` at `p = 1 / 2 ^ (k / 16)` and split `U_12 = U₁ ⊔ U₂` by a fair coin `1 / 2`,
obtaining two disjoint reservoirs simultaneously satisfying `IsGoodReservoir` for both `Γ₁` and
`Γ₂`. -/
lemma exists_good_reservoir_pair_two {V : Type*} [Fintype V] (Γ₁ Γ₂ : SimpleGraph V)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcut₁ : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
            Nat.log 2 (Fintype.card V) / 64 - 4) * X.card ≤ cutEdgeCount Γ₁ X)
    (hcut₂ : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
            Nat.log 2 (Fintype.card V) / 64 - 4) * X.card ≤ cutEdgeCount Γ₂ X) :
    ∃ U₁ U₂ : Finset V,
      Disjoint U₁ U₂ ∧
      (U₁ ∪ U₂).card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      U₁.card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      U₂.card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      IsGoodReservoir Γ₁ U₁ ∧
      IsGoodReservoir Γ₁ U₂ ∧
      IsGoodReservoir Γ₂ U₁ ∧
      IsGoodReservoir Γ₂ U₂ := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  have hn_pos : 0 < n := by
    by_contra h0
    have hz : n = 0 := by omega
    simp [k, hz] at hk
  have hn_ge_pow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  let A : Finset V := Finset.univ
  let p : ℝ := 1 / (2 : ℝ) ^ (k / 16)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  let q_n := n / 2 ^ (k / 16)
  have hqn_ge : 7 ≤ q_n := by
    have hpow : 7 * 2 ^ (k / 16) ≤ 2 ^ k := by
      have h8 : 7 * 2 ^ (k / 16) ≤ 2 ^ 3 * 2 ^ (k / 16) :=
        Nat.mul_le_mul_right _ (by norm_num)
      rw [← pow_add] at h8
      exact h8.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (hpow.trans hn_ge_pow)
  let BadSize : Finset V → Prop := fun U ↦ 3 * q_n ≤ (U ∩ A).card
  have hBadSize_le : ∑ U ∈ badSubsets A BadSize, bernWeight A p U ≤ 1 / 32 := by
    have hm : ((2 : ℝ) ^ 1 - 1) * p * (A.card : ℝ) ≤ ((q_n + 1 : ℕ) : ℝ) := by
      have hcardA : A.card = n := Finset.card_univ
      rw [hcardA]
      dsimp [p]
      rw [show (2 : ℝ) ^ 1 - 1 = 1 by norm_num, one_mul, one_div_mul_eq_div,
        div_le_iff₀ (by positivity)]
      have hdiv_lt : n < (q_n + 1) * 2 ^ (k / 16) := by
        have hmod : n % 2 ^ (k / 16) < 2 ^ (k / 16) := Nat.mod_lt n (by positivity)
        have hdm := Nat.div_add_mod n (2 ^ (k / 16))
        dsimp [q_n]
        nlinarith
      exact_mod_cast le_of_lt hdiv_lt
    have hr : 2 * (q_n + 1) + 5 ≤ 1 * (3 * q_n) := by omega
    have hch := chernoff_upper_tail_dyadic Finset.Subset.rfl hp0 hp1 (by omega : 1 ≤ 1) hm hr
    simpa [BadSize] using hch.trans (by norm_num : (1 / 2 : ℝ) ^ 5 ≤ 1 / 32)
  have hPre₁_le := sum_bad_not_preGood_le Γ₁ hk hcut₁
  have hPre₂_le := sum_bad_not_preGood_le Γ₂ hk hcut₂
  let Bad12 : Finset V → Prop := fun U ↦
    BadSize U ∨ (¬ IsPreGoodReservoir Γ₁ U ∨ ¬ IsPreGoodReservoir Γ₂ U)
  have hBad12_lt : ∑ U ∈ badSubsets A Bad12, bernWeight A p U < 1 := by
    have hor1 := sum_bernWeight_or_bad_le A hp0 hp1 BadSize
      (fun U ↦ ¬ IsPreGoodReservoir Γ₁ U ∨ ¬ IsPreGoodReservoir Γ₂ U)
    have hor2 := sum_bernWeight_or_bad_le A hp0 hp1
      (fun U ↦ ¬ IsPreGoodReservoir Γ₁ U) (fun U ↦ ¬ IsPreGoodReservoir Γ₂ U)
    linarith
  obtain ⟨U_12, _, hgood12⟩ := exists_subset_of_sum_bad_lt_one A hp0 hp1 Bad12 hBad12_lt
  dsimp [Bad12] at hgood12
  push Not at hgood12
  rcases hgood12 with ⟨hnoSize, hpre₁, hpre₂⟩
  have hU12_card : U_12.card ≤ 3 * n / 2 ^ (k / 16) := by
    have hlt : U_12.card < 3 * q_n := by
      dsimp [BadSize, A] at hnoSize
      rw [Finset.inter_univ] at hnoSize
      omega
    have h3q : 3 * q_n ≤ 3 * n / 2 ^ (k / 16) := by
      have hmul : (3 * q_n) * 2 ^ (k / 16) ≤ 3 * n := by
        have h1 : q_n * 2 ^ (k / 16) ≤ n := Nat.div_mul_le_self n _
        nlinarith
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul
    omega
  have hp0' : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1' : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hSp₁ := sum_bad_split_not_good_le Γ₁ hk U_12 hpre₁
  have hSp₁_c : ∑ U ∈ badSubsets U_12 (fun U ↦ ¬ IsGoodReservoir Γ₁ (U_12 \ U)),
      bernWeight U_12 (1 / 2) U ≤ 1 / 32 := by
    rw [sum_bernWeight_half_compl_bad (Bad := fun U ↦ ¬ IsGoodReservoir Γ₁ U)]
    exact hSp₁
  have hSp₂ := sum_bad_split_not_good_le Γ₂ hk U_12 hpre₂
  have hSp₂_c : ∑ U ∈ badSubsets U_12 (fun U ↦ ¬ IsGoodReservoir Γ₂ (U_12 \ U)),
      bernWeight U_12 (1 / 2) U ≤ 1 / 32 := by
    rw [sum_bernWeight_half_compl_bad (Bad := fun U ↦ ¬ IsGoodReservoir Γ₂ U)]
    exact hSp₂
  let B₁ : Finset V → Prop := fun U ↦ ¬ IsGoodReservoir Γ₁ U ∨ ¬ IsGoodReservoir Γ₁ (U_12 \ U)
  let B₂ : Finset V → Prop := fun U ↦ ¬ IsGoodReservoir Γ₂ U ∨ ¬ IsGoodReservoir Γ₂ (U_12 \ U)
  have htot_lt : ∑ U ∈ badSubsets U_12 (fun U ↦ B₁ U ∨ B₂ U), bernWeight U_12 (1 / 2) U < 1 := by
    have hor0 := sum_bernWeight_or_bad_le U_12 hp0' hp1' B₁ B₂
    have hor1 := sum_bernWeight_or_bad_le U_12 hp0' hp1'
      (fun U ↦ ¬ IsGoodReservoir Γ₁ U) (fun U ↦ ¬ IsGoodReservoir Γ₁ (U_12 \ U))
    have hor2 := sum_bernWeight_or_bad_le U_12 hp0' hp1'
      (fun U ↦ ¬ IsGoodReservoir Γ₂ U) (fun U ↦ ¬ IsGoodReservoir Γ₂ (U_12 \ U))
    linarith
  obtain ⟨U₁, hU₁_sub, hgoodSp⟩ := exists_subset_of_sum_bad_lt_one U_12 hp0' hp1'
    (fun U ↦ B₁ U ∨ B₂ U) htot_lt
  dsimp [B₁, B₂] at hgoodSp
  push Not at hgoodSp
  rcases hgoodSp with ⟨⟨hg₁₁, hg₁₂⟩, ⟨hg₂₁, hg₂₂⟩⟩
  let U₂ := U_12 \ U₁
  have hU₂_sub : U₂ ⊆ U_12 := Finset.sdiff_subset
  have hunion : U₁ ∪ U₂ = U_12 := Finset.union_sdiff_of_subset hU₁_sub
  exact ⟨U₁, U₂, disjoint_sdiff_self_right,
    hunion.symm ▸ hU12_card,
    (Finset.card_le_card hU₁_sub).trans hU12_card,
    (Finset.card_le_card hU₂_sub).trans hU12_card,
    hg₁₁, hg₁₂, hg₂₁, hg₂₂⟩

open scoped Classical in
/-- Single-graph specialization of `exists_good_reservoir_pair_two`. -/
lemma exists_good_reservoir_pair {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
            Nat.log 2 (Fintype.card V) / 64 - 4) * X.card ≤ cutEdgeCount Γ X) :
    ∃ U₁ U₂ : Finset V,
      Disjoint U₁ U₂ ∧
      U₁.card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      U₂.card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      IsGoodReservoir Γ U₁ ∧
      IsGoodReservoir Γ U₂ := by
  obtain ⟨U₁, U₂, hdisj, _, hc₁, hc₂, hg₁, hg₂, _, _⟩ :=
    exists_good_reservoir_pair_two Γ Γ hk hcut hcut
  exact ⟨U₁, U₂, hdisj, hc₁, hc₂, hg₁, hg₂⟩

/- Step D.3: Deterministic Greedy Routing from `IsGoodReservoir` -/

open scoped Classical in
/-- Degree-sum bound inside `U`: `∑ u ∈ U, |N_E(u) ∩ U| ≤ 2 * |E|`. -/
lemma sum_deg_subset_le_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (E : SimpleGraph V) (U : Finset V) :
    ∑ u ∈ U, (U.filter (E.Adj u)).card ≤ 2 * E.edgeFinset.card := by
  have hprod : ∑ u ∈ U, (U.filter (E.Adj u)).card =
      ((U ×ˢ U).filter (fun p ↦ E.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  rw [hprod]
  let I1 := E.edgeFinset.image (fun e ↦ ((Quot.out e).1, (Quot.out e).2))
  let I2 := E.edgeFinset.image (fun e ↦ ((Quot.out e).2, (Quot.out e).1))
  have hsub : (U ×ˢ U).filter (fun p ↦ E.Adj p.1 p.2) ⊆ I1 ∪ I2 := by
    intro p hp
    have hadj : E.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    let e : Sym2 V := s(p.1, p.2)
    have he : e ∈ E.edgeFinset := mem_edgeFinset.mpr hadj
    have hout : s((Quot.out e).1, (Quot.out e).2) = s(p.1, p.2) := Quot.out_eq e
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, Prod.ext h1 h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, Prod.ext h2 h1⟩)
  calc
    ((U ×ˢ U).filter (fun p ↦ E.Adj p.1 p.2)).card ≤ (I1 ∪ I2).card := Finset.card_le_card hsub
    _ ≤ I1.card + I2.card := Finset.card_union_le I1 I2
    _ ≤ E.edgeFinset.card + E.edgeFinset.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * E.edgeFinset.card := by ring

/-- Append a single element `x` to the end of a non-empty `R`-chain `l`. -/
lemma isChain_snoc {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (hl : l ≠ []) (x : α),
      l.IsChain R → R (l.getLast hl) x → (l ++ [x]).IsChain R
  | [], hl, _, _, _ => False.elim (hl rfl)
  | [a], _, x, _, hax => by simpa using hax
  | a :: b :: rest, _, x, hch, hlast => by
    rw [List.isChain_cons_cons] at hch
    simp only [List.cons_append, List.isChain_cons_cons]
    exact ⟨hch.1, isChain_snoc (b :: rest) (List.cons_ne_nil b rest) x hch.2 hlast⟩

open scoped Classical in
/-- Every reservoir `U` satisfying `IsGoodReservoir Γ U` on a cut-dense `Γ` satisfies
`IsReservoirRouter Γ U`. -/
lemma isReservoirRouter_of_isGoodReservoir {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    {U : Finset V}
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      2 ^ (Nat.log 2 (Fintype.card V) - Nat.log 2 (Fintype.card V) / 32 -
            Nat.log 2 (Fintype.card V) / 64 - 4) * X.card ≤ cutEdgeCount Γ X)
    (hgood : IsGoodReservoir Γ U) :
    IsReservoirRouter Γ U := by
  unfold IsReservoirRouter IsGoodReservoir at *
  dsimp only at *
  set n := Fintype.card V
  set k := Nat.log 2 n
  let s_exp := k - k / 32 - k / 64 - 4
  let s := 2 ^ s_exp
  let deg_exp := 2 * s_exp - k - 5 - k / 16
  let D := 2 ^ (deg_exp - 2)
  have hD_pos : 1 ≤ D := Nat.one_le_pow _ 2 (by norm_num)
  have h4D : 4 * D = 2 ^ deg_exp := by
    dsimp [D, deg_exp, s_exp]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  obtain ⟨hdeg_univ, hdeg_front⟩ := hgood
  intro x y hne hx hy W_forbid hWsub hWcard E_used hE_in_U hEcard
  -- Heavy-degree vertices in `E_used`.
  let R := U.filter (fun u ↦ D ≤ (U.filter (E_used.Adj u)).card)
  have hR_card : R.card ≤ D := by
    have hsum_R : D * R.card ≤ ∑ u ∈ U, (U.filter (E_used.Adj u)).card := by
      calc
        D * R.card = ∑ _u ∈ R, D := by simp [mul_comm]
        _ ≤ ∑ u ∈ R, (U.filter (E_used.Adj u)).card :=
            Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
        _ ≤ ∑ u ∈ U, (U.filter (E_used.Adj u)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
    have h2E : ∑ u ∈ U, (U.filter (E_used.Adj u)).card ≤ D * D := by
      have h1 := sum_deg_subset_le_two_mul_card_edgeFinset E_used U
      have h2 : 2 * E_used.edgeFinset.card ≤ 2 ^ (25 * k / 16 + 16) := by
        rw [show 25 * k / 16 + 16 = (25 * k / 16 + 15) + 1 by omega, pow_succ']
        exact Nat.mul_le_mul_left 2 hEcard
      have h3 : 2 ^ (25 * k / 16 + 16) ≤ D * D := by
        dsimp [D]
        rw [← pow_add]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        dsimp [deg_exp, s_exp]
        omega
      exact h1.trans (h2.trans h3)
    exact Nat.le_of_mul_le_mul_left (hsum_R.trans h2E) hD_pos
  have hW_le_D : W_forbid.card ≤ D := by
    refine hWcard.trans ?_
    dsimp [D, deg_exp, s_exp]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  let U_good := U \ (W_forbid ∪ R)
  -- Inductive backward chain inside `U_good` from `cfsBall Γ s x (m + 1)` to `N_Γ(x)`.
  have hchain : ∀ m < cfsMaxSteps k, ∀ u ∈ U_good, u ∈ cfsBall Γ s x (m + 1) →
      ∃ l : List V,
        1 ≤ l.length ∧
        l.length ≤ m + 1 ∧
        (∀ hne_l : l ≠ [], l.head hne_l = u ∧ Γ.Adj x (l.getLast hne_l)) ∧
        (∀ w ∈ l, w ∈ U_good ∧ w ∈ cfsBall Γ s x (m + 1)) ∧
        l.Nodup ∧
        l.IsChain (fun a b ↦ (Γ \ E_used).Adj a b) := by
    intro m
    induction m with
    | zero =>
      intro _ u hu_good hu_ball1
      have hu_U : u ∈ U := (Finset.mem_sdiff.mp hu_good).1
      have hux : u ≠ x := fun hEq ↦ hx (hEq ▸ hu_U)
      have hadj_xu : Γ.Adj x u := by
        rw [cfsBall, Finset.mem_insert] at hu_ball1
        rcases hu_ball1 with rfl | hmem
        · exact False.elim (hux rfl)
        · exact (Finset.mem_filter.mp hmem).2
      refine ⟨[u], by simp, by simp, ?_, ?_, List.nodup_singleton u, List.isChain_singleton u⟩
      · intro _
        exact ⟨rfl, hadj_xu⟩
      · intro w hw
        rw [List.mem_singleton] at hw
        subst hw
        exact ⟨hu_good, hu_ball1⟩
    | succ m ih =>
      intro hm_lt u hu_good hu_ball
      by_cases hu_prev : u ∈ cfsBall Γ s x (m + 1)
      · obtain ⟨l, hl1, hllen, hhend, hlmem, hlnd, hlch⟩ :=
          ih (by omega) u hu_good hu_prev
        refine ⟨l, hl1, by omega, hhend, ?_, hlnd, hlch⟩
        intro w hw
        obtain ⟨hwg, hwb⟩ := hlmem w hw
        exact ⟨hwg, cfsBall_mono Γ s x (by omega) hwb⟩
      · have hsucc := cfsBall_succ_eq Γ s x (i := m + 1) (by omega)
        rw [hsucc, Finset.mem_union] at hu_ball
        have hu_front : u ∈ cfsFrontierSet Γ s (cfsBall Γ s x (m + 1)) := by
          rcases hu_ball with hprev | hfr
          · exact False.elim (hu_prev hprev)
          · exact hfr
        let B := (cfsBall Γ s x (m + 1)).filter (Γ.Adj u)
        have hUB_card : 4 * D ≤ (U ∩ B).card := by
          rw [h4D]
          exact hdeg_front x m (by omega) u hu_front
        let Eu := U.filter (E_used.Adj u)
        have hEu_lt : Eu.card < D := by
          have hu_not_R : u ∉ R := by
            have hnot := (Finset.mem_sdiff.mp hu_good).2
            exact fun hR ↦ hnot (Finset.mem_union_right _ hR)
          have hu_U : u ∈ U := (Finset.mem_sdiff.mp hu_good).1
          by_contra hge
          have hge' : D ≤ Eu.card := by omega
          exact hu_not_R (Finset.mem_filter.mpr ⟨hu_U, hge'⟩)
        let Avoid := W_forbid ∪ R ∪ Eu
        have hAvoid_lt : Avoid.card < (U ∩ B).card := by
          have h1 : Avoid.card ≤ (W_forbid ∪ R).card + Eu.card := Finset.card_union_le _ _
          have h2 : (W_forbid ∪ R).card ≤ W_forbid.card + R.card := Finset.card_union_le _ _
          omega
        have hnonempty : ((U ∩ B) \ Avoid).Nonempty := by
          apply Finset.card_pos.mp
          have hle_inter : ((U ∩ B) ∩ Avoid).card ≤ Avoid.card :=
            Finset.card_le_card Finset.inter_subset_right
          rw [Finset.card_sdiff, Finset.inter_comm Avoid (U ∩ B)]
          omega
        obtain ⟨u', hu'_mem⟩ := hnonempty
        rw [Finset.mem_sdiff, Finset.mem_inter] at hu'_mem
        rcases hu'_mem with ⟨⟨hu'_U, hu'_B⟩, hu'_not_avoid⟩
        have hu'_good : u' ∈ U_good := by
          refine Finset.mem_sdiff.mpr ⟨hu'_U, fun hWR ↦ ?_⟩
          exact hu'_not_avoid (Finset.mem_union_left _ hWR)
        have hu'_ball : u' ∈ cfsBall Γ s x (m + 1) := (Finset.mem_filter.mp hu'_B).1
        have hadj_uu' : Γ.Adj u u' := (Finset.mem_filter.mp hu'_B).2
        have hnot_E_uu' : ¬ E_used.Adj u u' := by
          intro hE
          have hmem_Eu : u' ∈ Eu := Finset.mem_filter.mpr ⟨hu'_U, hE⟩
          exact hu'_not_avoid (Finset.mem_union_right _ hmem_Eu)
        have hadj_sdiff_uu' : (Γ \ E_used).Adj u u' := by
          rw [sdiff_adj]
          exact ⟨hadj_uu', hnot_E_uu'⟩
        obtain ⟨l', hl'1, hl'len, hl'end, hl'mem, hl'nd, hl'ch⟩ :=
          ih (by omega) u' hu'_good hu'_ball
        have hl'_ne : l' ≠ [] := by
          intro hnil
          simp [hnil] at hl'1
        refine ⟨u :: l', by simp, by simp; omega, ?_, ?_, ?_, ?_⟩
        · intro _
          refine ⟨rfl, ?_⟩
          rw [List.getLast_cons hl'_ne]
          exact (hl'end hl'_ne).2
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hwl'
          · exact ⟨hu_good, hsucc ▸ Finset.mem_union_right _ hu_front⟩
          · obtain ⟨hwg, hwb⟩ := hl'mem w hwl'
            exact ⟨hwg, cfsBall_mono Γ s x (by omega) hwb⟩
        · rw [List.nodup_cons]
          refine ⟨fun hul' ↦ hu_prev (hl'mem u hul').2, hl'nd⟩
        · rcases hl'_eq : l' with _ | ⟨w₀, l'_tail⟩
          · exact False.elim (hl'_ne hl'_eq)
          · have hw₀ : w₀ = u' := by
              have hh := (hl'end hl'_ne).1
              simpa [hl'_eq] using hh
            subst hw₀
            rw [List.isChain_cons_cons]
            exact ⟨hadj_sdiff_uu', hl'_eq ▸ hl'ch⟩
  -- Step 1 from `y` into `U_good`.
  let B_y := Finset.univ.filter (Γ.Adj y)
  have hUBy_card : 4 * D ≤ (U ∩ B_y).card := by
    rw [h4D]
    exact hdeg_univ y
  have hWR_lt : (W_forbid ∪ R).card < (U ∩ B_y).card := by
    have h1 : (W_forbid ∪ R).card ≤ W_forbid.card + R.card := Finset.card_union_le _ _
    omega
  have hy1_nonempty : ((U ∩ B_y) \ (W_forbid ∪ R)).Nonempty := by
    apply Finset.card_pos.mp
    have hle_inter : ((U ∩ B_y) ∩ (W_forbid ∪ R)).card ≤ (W_forbid ∪ R).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_sdiff, Finset.inter_comm (W_forbid ∪ R) (U ∩ B_y)]
    omega
  obtain ⟨y₁, hy₁_mem⟩ := hy1_nonempty
  rw [Finset.mem_sdiff, Finset.mem_inter] at hy₁_mem
  rcases hy₁_mem with ⟨⟨hy₁_U, hy₁_By⟩, hy₁_not_WR⟩
  have hy₁_good : y₁ ∈ U_good := Finset.mem_sdiff.mpr ⟨hy₁_U, hy₁_not_WR⟩
  have hadj_yy₁ : (Γ \ E_used).Adj y y₁ := by
    rw [sdiff_adj]
    refine ⟨(Finset.mem_filter.mp hy₁_By).2, fun hE ↦ hy (hE_in_U y y₁ hE).1⟩
  -- Apply `hchain` at `m = cfsMaxSteps k - 1`.
  have hL_pos : 1 ≤ cfsMaxSteps k := cfsMaxSteps_pos k
  have hy₁_top : y₁ ∈ cfsBall Γ s x ((cfsMaxSteps k - 1) + 1) := by
    rw [Nat.sub_add_cancel hL_pos]
    have huniv : cfsBall Γ s x (cfsMaxSteps k) = Finset.univ := cfsBall_eq_univ hk hcut x
    rw [huniv]
    exact Finset.mem_univ y₁
  obtain ⟨l, hl1, hllen, hlend, hlmem, hlnd, hlch⟩ :=
    hchain (cfsMaxSteps k - 1) (by omega) y₁ hy₁_good hy₁_top
  have hl_ne : l ≠ [] := by
    intro hnil
    simp [hnil] at hl1
  have hadj_last_x : (Γ \ E_used).Adj (l.getLast hl_ne) x := by
    rw [sdiff_adj]
    refine ⟨((hlend hl_ne).2).symm, fun hE ↦ hx (hE_in_U _ x hE).2⟩
  -- Assemble `L_yx = y :: (l ++ [x])`, build `SimplePath`, and reverse.
  let L_yx : List V := y :: (l ++ [x])
  have hL_len2 : 2 ≤ L_yx.length := by
    simp [L_yx]
  have hy_not_l : y ∉ l := fun hyl ↦ hy (Finset.mem_sdiff.mp (hlmem y hyl).1).1
  have hx_not_l : x ∉ l := fun hxl ↦ hx (Finset.mem_sdiff.mp (hlmem x hxl).1).1
  have hL_nd : L_yx.Nodup := by
    dsimp [L_yx]
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · rw [List.mem_append, List.mem_singleton]
      rintro (hyl | rfl)
      · exact hy_not_l hyl
      · exact hne rfl
    · rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton x, fun a hal b hbx hab ↦ ?_⟩
      rw [List.mem_singleton] at hbx
      subst hbx
      subst hab
      exact hx_not_l hal
  have hL_ch : L_yx.IsChain (fun a b ↦ (Γ \ E_used).Adj a b) := by
    have hsnoc := isChain_snoc l hl_ne x hlch hadj_last_x
    rcases hl_eq : l with _ | ⟨w₀, l_tail⟩
    · exact False.elim (hl_ne hl_eq)
    · have hw₀ : w₀ = y₁ := by
        have hh := (hlend hl_ne).1
        simpa [hl_eq] using hh
      subst hw₀
      dsimp [L_yx]
      rw [hl_eq] at hsnoc ⊢
      simp only [List.cons_append, List.isChain_cons_cons] at hsnoc ⊢
      exact ⟨hadj_yy₁, hsnoc⟩
  let Q_yx := SimplePath.ofList L_yx hL_len2 hL_nd hL_ch
  let Q := Q_yx.reverse
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Q, Q_yx, L_yx]
  · simp [Q, Q_yx, L_yx]
  · have hsup_len : Q_yx.walk.length + 1 = L_yx.length := by
      have h1 := Walk.length_support Q_yx.walk
      rw [SimplePath.ofList_support] at h1
      omega
    have hrev_len : Q.walk.length = Q_yx.walk.length := by
      simp [Q, SimplePath.reverse]
    have hL_ge3 : 3 ≤ L_yx.length := by
      simp [L_yx]
      omega
    omega
  · have hsup_len : Q_yx.walk.length + 1 = L_yx.length := by
      have h1 := Walk.length_support Q_yx.walk
      rw [SimplePath.ofList_support] at h1
      omega
    have hrev_len : Q.walk.length = Q_yx.walk.length := by
      simp [Q, SimplePath.reverse]
    have hL_ub : L_yx.length ≤ cfsMaxSteps k + 2 := by
      simp [L_yx]
      omega
    have hpow := cfsMaxSteps_add_two_le hk
    omega
  · intro z hz
    rw [SimplePath.mem_support_reverse, SimplePath.ofList_support] at hz
    dsimp [L_yx] at hz
    rcases List.mem_cons.mp hz with rfl | hz_app
    · exact Or.inr (Or.inl rfl)
    · rw [List.mem_append, List.mem_singleton] at hz_app
      rcases hz_app with hzl | rfl
      · right
        right
        have hzg : z ∈ U_good := (hlmem z hzl).1
        rw [Finset.mem_sdiff] at hzg ⊢
        exact ⟨hzg.1, fun hW ↦ hzg.2 (Finset.mem_union_left _ hW)⟩
      · exact Or.inl rfl

/- Main Slice & Reservoir Existence Theorem -/

open scoped Classical in
/-- **Main Existence Theorem**: Any cut-dense graph `G` of size `n` with `400 ≤ Nat.log 2 n`
partitions edge-disjointly into `Γ₁ ⊔ Γ₂ ⊔ G_main = G` such that every subgraph of `Γ₁ ⊔ Γ₂`
decomposes into at most `2000000 * |V|` cycles and single edges, while `Γ₁` and `Γ₂` simultaneously
host two disjoint reservoirs `U₁, U₂` with `(U₁ ∪ U₂).card ≤ 3 * |V| / 2 ^ (k / 16)` satisfying
`IsReservoirRouter`. -/
theorem exists_cutDense_slice_and_reservoirs {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      X.card * (Fintype.card V - X.card) ≤
        2 ^ (Nat.log 2 (Fintype.card V) / 32) * cutEdgeCount G X) :
    ∃ (Γ₁ Γ₂ G_main : SimpleGraph V) (U₁ U₂ : Finset V),
      Disjoint Γ₁ Γ₂ ∧ Disjoint (Γ₁ ⊔ Γ₂) G_main ∧ Γ₁ ⊔ Γ₂ ⊔ G_main = G ∧
      Disjoint U₁ U₂ ∧
      (U₁ ∪ U₂).card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      U₁.card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      U₂.card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      (∀ H : SimpleGraph V, H ≤ Γ₁ ⊔ Γ₂ → HasCycleEdgeDecomp H (2000000 * Fintype.card V)) ∧
      IsReservoirRouter Γ₁ U₁ ∧
      IsReservoirRouter Γ₁ U₂ ∧
      IsReservoirRouter Γ₂ U₁ ∧
      IsReservoirRouter Γ₂ U₂ := by
  obtain ⟨Γ, hΓG, hsparse, hcutΓ⟩ := exists_sparse_cutDense_slice G hk hcut
  obtain ⟨Γ₁, Γ₂, hdisj₁₂, hsup₁₂, hcut₁, hcut₂⟩ := split_cutDense_slice Γ hk hcutΓ
  obtain ⟨U₁, U₂, hdisjU, hU12_card, hU₁_card, hU₂_card, hg₁₁, hg₁₂, hg₂₁, hg₂₂⟩ :=
    exists_good_reservoir_pair_two Γ₁ Γ₂ hk hcut₁ hcut₂
  let G_main := G \ Γ
  have hdisj_main : Disjoint (Γ₁ ⊔ Γ₂) G_main := by
    rw [hsup₁₂]
    exact disjoint_sdiff_self_right
  have hsup_main : Γ₁ ⊔ Γ₂ ⊔ G_main = G := by
    rw [hsup₁₂, sup_comm]
    exact sdiff_sup_cancel hΓG
  have hdecomp : ∀ H : SimpleGraph V, H ≤ Γ₁ ⊔ Γ₂ →
      HasCycleEdgeDecomp H (2000000 * Fintype.card V) := by
    rw [hsup₁₂]
    exact hasCycleEdgeDecomp_of_sparse_slice hk hsparse
  exact ⟨Γ₁, Γ₂, G_main, U₁, U₂, hdisj₁₂, hdisj_main, hsup_main, hdisjU,
    hU12_card, hU₁_card, hU₂_card, hdecomp,
    isReservoirRouter_of_isGoodReservoir hk hcut₁ hg₁₁,
    isReservoirRouter_of_isGoodReservoir hk hcut₁ hg₁₂,
    isReservoirRouter_of_isGoodReservoir hk hcut₂ hg₂₁,
    isReservoirRouter_of_isGoodReservoir hk hcut₂ hg₂₂⟩

/- Section 4: Path-to-Cycle & Batch Daisy-Chain Routing Corollaries -/

lemma map_refl_eq {V : Type*} (H : SimpleGraph V) :
    H.map (Function.Embedding.refl V) = H := by
  ext a b
  simp [SimpleGraph.map_adj]

lemma map_sup_emb {V W : Type*} (H₁ H₂ : SimpleGraph V) (emb : V ↪ W) :
    (H₁ ⊔ H₂).map emb = H₁.map emb ⊔ H₂.map emb := by
  ext a b
  simp only [SimpleGraph.map_adj, sup_adj]
  constructor
  · rintro ⟨x, y, h | h, rfl, rfl⟩
    · exact Or.inl ⟨x, y, h, rfl, rfl⟩
    · exact Or.inr ⟨x, y, h, rfl, rfl⟩
  · rintro (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩)
    · exact ⟨x, y, Or.inl h, rfl, rfl⟩
    · exact ⟨x, y, Or.inr h, rfl, rfl⟩

lemma map_iSup_emb {V W ι : Type*} (H : ι → SimpleGraph V) (emb : V ↪ W) :
    (⨆ i, H i).map emb = ⨆ i, (H i).map emb := by
  ext a b
  simp only [SimpleGraph.map_adj, iSup_adj]
  constructor
  · rintro ⟨x, y, ⟨i, h⟩, rfl, rfl⟩
    exact ⟨i, x, y, h, rfl, rfl⟩
  · rintro ⟨i, x, y, h, rfl, rfl⟩
    exact ⟨x, y, ⟨i, h⟩, rfl, rfl⟩

lemma map_mono_emb {V W : Type*} {H₁ H₂ : SimpleGraph V} (emb : V ↪ W) (hle : H₁ ≤ H₂) :
    H₁.map emb ≤ H₂.map emb := by
  intro a b
  simp only [SimpleGraph.map_adj]
  rintro ⟨x, y, h, rfl, rfl⟩
  exact ⟨x, y, hle h, rfl, rfl⟩

lemma disjoint_map_emb {V W : Type*} {H₁ H₂ : SimpleGraph V} (emb : V ↪ W)
    (hd : Disjoint H₁ H₂) :
    Disjoint (H₁.map emb) (H₂.map emb) := by
  rw [disjoint_iff_inf_le]
  intro a b hab
  simp only [inf_adj, SimpleGraph.map_adj] at hab
  rcases hab with ⟨⟨x₁, y₁, h₁, rfl, rfl⟩, ⟨x₂, y₂, h₂, hx, hy⟩⟩
  have hx' : x₂ = x₁ := emb.injective hx
  have hy' : y₂ = y₁ := emb.injective hy
  subst hx'
  subst hy'
  exact disjoint_iff_inf_le.mp hd ⟨h₁, h₂⟩

open scoped Classical in
/-- The start endpoint `Q.u` of any `SimplePath` has at most `1` neighbor in `Q.graph`. -/
lemma card_filter_graph_adj_u_le_one {V : Type*} [Fintype V] {H : SimpleGraph V}
    (Q : SimplePath H) :
    (Finset.univ.filter (Q.graph.Adj Q.u)).card ≤ 1 := by
  rcases Q with ⟨u, v, hne, w, hw⟩
  dsimp
  cases w with
  | nil => exact False.elim (hne rfl)
  | @cons _ d _ hadj w' =>
    have hu_not : u ∉ w'.support := by
      have hnd := hw.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hsub :
        Finset.univ.filter ((SimplePath.mk u v hne (Walk.cons hadj w') hw).graph.Adj u) ⊆ {d} := by
      intro y hy
      have hadj_uy := (Finset.mem_filter.mp hy).2
      rw [SimplePath.graph_adj_iff_mem_edges, Walk.edges_cons, List.mem_cons] at hadj_uy
      rcases hadj_uy with heq | hmem
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.mem_singleton.mpr h2
        · exact False.elim (hadj.ne h1)
      · exact False.elim (hu_not (Walk.fst_mem_support_of_mem_edges w' hmem))
    exact (Finset.card_le_card hsub).trans (by simp)

open scoped Classical in
/-- The end endpoint `Q.v` of any `SimplePath` has at most `1` neighbor in `Q.graph`. -/
lemma card_filter_graph_adj_v_le_one {V : Type*} [Fintype V] {H : SimpleGraph V}
    (Q : SimplePath H) :
    (Finset.univ.filter (Q.graph.Adj Q.v)).card ≤ 1 := by
  have h := card_filter_graph_adj_u_le_one Q.reverse
  simpa [SimplePath.reverse_graph] using h

/-- A `SimplePath` of length `≥ 2` cannot contain the direct edge between its endpoints. -/
lemma not_graph_adj_endpoints_of_two_le_length {V : Type*} {H : SimpleGraph V}
    (Q : SimplePath H) (hlen : 2 ≤ Q.walk.length) :
    ¬ Q.graph.Adj Q.u Q.v := by
  rcases Q with ⟨u, v, hne, w, hw⟩
  dsimp at hlen ⊢
  cases w with
  | nil => exact False.elim (hne rfl)
  | @cons _ d _ hadj w' =>
    intro hadj_uv
    rw [SimplePath.graph_adj_iff_mem_edges, Walk.edges_cons, List.mem_cons] at hadj_uv
    have hu_not : u ∉ w'.support := by
      have hnd := hw.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rcases hadj_uv with heq | hmem
    · have hdv : v = d := by
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact False.elim (hadj.ne h1)
      subst hdv
      cases w' with
      | nil => simp at hlen
      | cons _ w'' =>
        have hnd' := hw.of_cons.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd'
        exact hnd'.1 (Walk.end_mem_support w'')
    · exact hu_not (Walk.fst_mem_support_of_mem_edges w' hmem)

/-- Cyclic successor `(r + 1) % M` on `Fin M` (`1 ≤ M`). -/
def finNext {M : ℕ} (hM : 1 ≤ M) (r : Fin M) : Fin M :=
  ⟨(r.1 + 1) % M, Nat.mod_lt _ hM⟩

lemma finNext_injective {M : ℕ} (hM : 1 ≤ M) : Function.Injective (finNext hM) := by
  intro r₁ r₂ hEq
  have hval : (r₁.1 + 1) % M = (r₂.1 + 1) % M := congrArg Fin.val hEq
  have h1 : r₁.1 < M := r₁.2
  have h2 : r₂.1 < M := r₂.2
  ext
  by_cases hc1 : r₁.1 + 1 = M
  · rw [hc1, Nat.mod_self] at hval
    by_cases hc2 : r₂.1 + 1 = M
    · omega
    · have hlt2 : r₂.1 + 1 < M := by omega
      rw [Nat.mod_eq_of_lt hlt2] at hval
      omega
  · have hlt1 : r₁.1 + 1 < M := by omega
    rw [Nat.mod_eq_of_lt hlt1] at hval
    by_cases hc2 : r₂.1 + 1 = M
    · rw [hc2, Nat.mod_self] at hval
      omega
    · have hlt2 : r₂.1 + 1 < M := by omega
      rw [Nat.mod_eq_of_lt hlt2] at hval
      omega

open scoped Classical in
/-- Inductively route ALL reservoir link paths `Q j r : SimplePath Γ` across `b` batches
`(m : Fin b → ℕ)`, maintaining pairwise edge-disjointness across all `(j, r)` and pairwise
`U`-vertex-disjointness within each batch `j`. -/
lemma exists_batch_link_paths {V : Type*} [Fintype V] {Γ : SimpleGraph V} {U : Finset V}
    (hR : IsReservoirRouter Γ U)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    {b : ℕ} {m : Fin b → ℕ}
    (hm_pos : ∀ j, 1 ≤ m j)
    (hm_ub : ∀ j, m j ≤ 2 ^ (5 * Nat.log 2 (Fintype.card V) / 8))
    (hsum_m : ∑ j : Fin b, m j ≤ 2 ^ (3 * Nat.log 2 (Fintype.card V) / 2))
    (endU endV : (j : Fin b) → Fin (m j) → V)
    (hend_ne : ∀ (j : Fin b) (r : Fin (m j)), endV j r ≠ endU j (finNext (hm_pos j) r))
    (hendU_not_U : ∀ j r, endU j r ∉ U)
    (hendV_not_U : ∀ j r, endV j r ∉ U)
    (hmult : ∀ v : V,
      (∑ j : Fin b,
        ((Finset.univ : Finset (Fin (m j))).filter (fun r ↦ v = endU j r ∨ v = endV j r)).card) ≤
      2 ^ (3 * Nat.log 2 (Fintype.card V) / 4)) :
    ∃ Q : (j : Fin b) → Fin (m j) → SimplePath Γ,
      (∀ j r, (Q j r).u = endV j r ∧ (Q j r).v = endU j (finNext (hm_pos j) r)) ∧
      (∀ j r, ∀ z ∈ (Q j r).walk.support,
        z = endV j r ∨ z = endU j (finNext (hm_pos j) r) ∨ z ∈ U) ∧
      (∀ (j₁ : Fin b) (r₁ : Fin (m j₁)) (j₂ : Fin b) (r₂ : Fin (m j₂)),
        (⟨j₁, r₁⟩ : Σ j : Fin b, Fin (m j)) ≠ ⟨j₂, r₂⟩ →
        Disjoint (Q j₁ r₁).graph (Q j₂ r₂).graph) ∧
      (∀ (j : Fin b) (r₁ r₂ : Fin (m j)), r₁ ≠ r₂ →
        ∀ u ∈ U, u ∈ (Q j r₁).walk.support → u ∉ (Q j r₂).walk.support) := by
  set k := Nat.log 2 (Fintype.card V)
  let Idx := Σ j : Fin b, Fin (m j)
  have hcard_Idx : Fintype.card Idx = ∑ j : Fin b, m j := by
    simp [Idx]
  -- Helper: any vertex `v` is an endpoint of at most `2 * 2 ^ (3 * k / 4)` link indices.
  have hlink_mult : ∀ v : V,
      ((Finset.univ : Finset Idx).filter
        (fun p ↦ v = endV p.1 p.2 ∨ v = endU p.1 (finNext (hm_pos p.1) p.2))).card ≤
      2 * 2 ^ (3 * k / 4) := by
    intro v
    have hbij_sum :
        ((Finset.univ : Finset Idx).filter
          (fun p ↦ v = endV p.1 p.2 ∨ v = endU p.1 (finNext (hm_pos p.1) p.2))).card =
        ∑ j : Fin b,
          ((Finset.univ : Finset (Fin (m j))).filter
            (fun r ↦ v = endV j r ∨ v = endU j (finNext (hm_pos j) r))).card := by
      have huniv_eq : (Finset.univ : Finset Idx) =
          (Finset.univ : Finset (Fin b)).sigma (fun j ↦ (Finset.univ : Finset (Fin (m j)))) :=
        rfl
      rw [huniv_eq, Finset.filter_sigma, Finset.card_sigma]
    rw [hbij_sum]
    have hper_j : ∀ j : Fin b,
        ((Finset.univ : Finset (Fin (m j))).filter
          (fun r ↦ v = endV j r ∨ v = endU j (finNext (hm_pos j) r))).card ≤
        2 * ((Finset.univ : Finset (Fin (m j))).filter
          (fun r ↦ v = endU j r ∨ v = endV j r)).card := by
      intro j
      let F_base := (Finset.univ : Finset (Fin (m j))).filter
        (fun r ↦ v = endU j r ∨ v = endV j r)
      let F₁ := (Finset.univ : Finset (Fin (m j))).filter (fun r ↦ v = endV j r)
      let F₂ := (Finset.univ : Finset (Fin (m j))).filter
        (fun r ↦ v = endU j (finNext (hm_pos j) r))
      have hunion : (Finset.univ : Finset (Fin (m j))).filter
          (fun r ↦ v = endV j r ∨ v = endU j (finNext (hm_pos j) r)) = F₁ ∪ F₂ := by
        ext r
        simp [F₁, F₂]
      have hF₁ : F₁.card ≤ F_base.card := by
        refine Finset.card_le_card fun r hr ↦ ?_
        simp only [F₁, F_base, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact Or.inr hr
      have hF₂ : F₂.card ≤ F_base.card := by
        have hinj := finNext_injective (hm_pos j)
        rw [← Finset.card_image_of_injective F₂ hinj]
        refine Finset.card_le_card fun r' hr' ↦ ?_
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
        simp only [F₂, F_base, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact Or.inl hr
      rw [hunion]
      calc
        (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
        _ ≤ F_base.card + F_base.card := add_le_add hF₁ hF₂
        _ = 2 * F_base.card := by ring
    calc
      ∑ j : Fin b,
          ((Finset.univ : Finset (Fin (m j))).filter
            (fun r ↦ v = endV j r ∨ v = endU j (finNext (hm_pos j) r))).card
        ≤ ∑ j : Fin b,
            2 * ((Finset.univ : Finset (Fin (m j))).filter
              (fun r ↦ v = endU j r ∨ v = endV j r)).card :=
          Finset.sum_le_sum fun j _ ↦ hper_j j
      _ = 2 * ∑ j : Fin b,
            ((Finset.univ : Finset (Fin (m j))).filter
              (fun r ↦ v = endU j r ∨ v = endV j r)).card := by rw [Finset.mul_sum]
      _ ≤ 2 * 2 ^ (3 * k / 4) := Nat.mul_le_mul_left 2 (hmult v)
  -- Induct over `S : Finset Idx` to construct `Q : (p : Idx) → p ∈ S → SimplePath Γ`.
  suffices hind : ∀ S : Finset Idx,
      ∃ Q : (p : Idx) → p ∈ S → SimplePath Γ,
        (∀ p (hp : p ∈ S),
          (Q p hp).u = endV p.1 p.2 ∧
          (Q p hp).v = endU p.1 (finNext (hm_pos p.1) p.2) ∧
          2 ≤ (Q p hp).walk.length ∧
          (Q p hp).walk.length ≤ 2 ^ (k / 16 + 15) ∧
          (∀ z ∈ (Q p hp).walk.support,
            z = endV p.1 p.2 ∨ z = endU p.1 (finNext (hm_pos p.1) p.2) ∨ z ∈ U)) ∧
        (∀ p₁ (hp₁ : p₁ ∈ S) p₂ (hp₂ : p₂ ∈ S), p₁ ≠ p₂ →
          Disjoint (Q p₁ hp₁).graph (Q p₂ hp₂).graph) ∧
        (∀ (j : Fin b) (r₁ r₂ : Fin (m j)) (h₁ : ⟨j, r₁⟩ ∈ S) (h₂ : ⟨j, r₂⟩ ∈ S),
          r₁ ≠ r₂ → ∀ u ∈ U,
            u ∈ (Q ⟨j, r₁⟩ h₁).walk.support → u ∉ (Q ⟨j, r₂⟩ h₂).walk.support) by
    obtain ⟨Q_all, hprops, hdisj, hbatch⟩ := hind Finset.univ
    refine ⟨fun j r ↦ Q_all ⟨j, r⟩ (Finset.mem_univ _), ?_, ?_, ?_, ?_⟩
    · intro j r
      exact ⟨(hprops ⟨j, r⟩ _).1, (hprops ⟨j, r⟩ _).2.1⟩
    · intro j r
      exact (hprops ⟨j, r⟩ _).2.2.2.2
    · intro j₁ r₁ j₂ r₂ hne
      exact hdisj ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ hne
    · intro j r₁ r₂ hne u hu
      exact hbatch j r₁ r₂ _ _ hne u hu
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ hp ↦ False.elim (Finset.notMem_empty _ hp), ?_, ?_, ?_⟩
    · intro _ hp; exact False.elim (Finset.notMem_empty _ hp)
    · intro _ hp; exact False.elim (Finset.notMem_empty _ hp)
    · intro _ _ _ h₁; exact False.elim (Finset.notMem_empty _ h₁)
  | @insert p₀ S hp₀_not ih =>
    obtain ⟨Q, hQ_props, hQ_disj, hQ_batch⟩ := ih
    let x := endV p₀.1 p₀.2
    let y := endU p₀.1 (finNext (hm_pos p₀.1) p₀.2)
    have hxy_ne : x ≠ y := hend_ne p₀.1 p₀.2
    have hx_not_U : x ∉ U := hendV_not_U p₀.1 p₀.2
    have hy_not_U : y ∉ U := hendU_not_U p₀.1 (finNext (hm_pos p₀.1) p₀.2)
    -- Build `E_used` from all `U`-internal edges of `{Q p | p ∈ S}`.
    let E_set : Finset (Sym2 V) :=
      S.attach.biUnion (fun p ↦
        (Q p.1 p.2).graph.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ U))
    have hE_sub : E_set ⊆ Γ.edgeFinset := by
      intro e he
      obtain ⟨p, -, he_f⟩ := Finset.mem_biUnion.mp he
      have heQ : e ∈ (Q p.1 p.2).graph.edgeFinset := (Finset.mem_filter.mp he_f).1
      induction e with
      | h a c =>
        rw [mem_edgeFinset, mem_edgeSet] at heQ ⊢
        exact (Q p.1 p.2).graph_le heQ
    let E_used := graphOfEdges Γ E_set
    have hE_in_U : ∀ a c, E_used.Adj a c → a ∈ U ∧ c ∈ U := by
      intro a c hadj
      rw [graphOfEdges_adj] at hadj
      obtain ⟨p, -, he_f⟩ := Finset.mem_biUnion.mp hadj.2
      have hall := (Finset.mem_filter.mp he_f).2
      exact ⟨hall a (Sym2.mem_mk_left a c), hall c (Sym2.mem_mk_right a c)⟩
    have hE_card : E_used.edgeFinset.card ≤ 2 ^ (25 * k / 16 + 15) := by
      rw [edgeFinset_graphOfEdges hE_sub]
      have h1 : E_set.card ≤ S.card * 2 ^ (k / 16 + 15) := by
        calc
          E_set.card ≤ ∑ p ∈ S.attach,
              ((Q p.1 p.2).graph.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ U)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ p ∈ S.attach, (Q p.1 p.2).graph.edgeFinset.card :=
            Finset.sum_le_sum fun p _ ↦ Finset.card_le_card (Finset.filter_subset _ _)
          _ = ∑ p ∈ S.attach, (Q p.1 p.2).walk.length := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            exact (Q p.1 p.2).card_edgeFinset_graph
          _ ≤ ∑ _p ∈ S.attach, 2 ^ (k / 16 + 15) :=
            Finset.sum_le_sum fun p _ ↦ (hQ_props p.1 p.2).2.2.2.1
          _ = S.card * 2 ^ (k / 16 + 15) := by simp
      have hS_le : S.card ≤ 2 ^ (3 * k / 2) := by
        have hSu : S.card ≤ Fintype.card Idx := Finset.card_le_univ S
        rw [hcard_Idx] at hSu
        exact hSu.trans hsum_m
      calc
        E_set.card ≤ S.card * 2 ^ (k / 16 + 15) := h1
        _ ≤ 2 ^ (3 * k / 2) * 2 ^ (k / 16 + 15) := Nat.mul_le_mul_right _ hS_le
        _ = 2 ^ (3 * k / 2 + (k / 16 + 15)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (25 * k / 16 + 15) := Nat.pow_le_pow_right (by norm_num) (by omega)
    -- Build `W_forbid = W_end ∪ W_batch ⊆ U`.
    let W_x := S.attach.biUnion (fun p ↦ U.filter ((Q p.1 p.2).graph.Adj x))
    let W_y := S.attach.biUnion (fun p ↦ U.filter ((Q p.1 p.2).graph.Adj y))
    let W_batch := (S.attach.filter (fun p ↦ p.1.1 = p₀.1)).biUnion
      (fun p ↦ (Q p.1 p.2).walk.support.toFinset ∩ U)
    let W_forbid := W_x ∪ W_y ∪ W_batch
    have hW_sub : W_forbid ⊆ U := by
      intro u hu
      rcases Finset.mem_union.mp hu with hxy | hb
      · rcases Finset.mem_union.mp hxy with hx_m | hy_m
        · obtain ⟨_, -, hf⟩ := Finset.mem_biUnion.mp hx_m
          exact (Finset.mem_filter.mp hf).1
        · obtain ⟨_, -, hf⟩ := Finset.mem_biUnion.mp hy_m
          exact (Finset.mem_filter.mp hf).1
      · obtain ⟨_, -, hf⟩ := Finset.mem_biUnion.mp hb
        exact (Finset.mem_inter.mp hf).2
    -- Helper bounding `W_x.card` and `W_y.card` for any `v ∉ U`.
    have hW_end_le : ∀ v : V, v ∉ U →
        (S.attach.biUnion (fun p ↦ U.filter ((Q p.1 p.2).graph.Adj v))).card ≤
          2 * 2 ^ (3 * k / 4) := by
      intro v hv_not_U
      let S_act := S.attach.filter (fun p ↦
        v = endV p.1.1 p.1.2 ∨ v = endU p.1.1 (finNext (hm_pos p.1.1) p.1.2))
      have hbi_eq : S.attach.biUnion (fun p ↦ U.filter ((Q p.1 p.2).graph.Adj v)) =
          S_act.biUnion (fun p ↦ U.filter ((Q p.1 p.2).graph.Adj v)) := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_filter, S_act]
        constructor
        · rintro ⟨p, hp_att, huU, hadj_vu⟩
          have hv_sup : v ∈ (Q p.1 p.2).walk.support :=
            ((Q p.1 p.2).adj_imp_mem_support hadj_vu).1
          have hor := (hQ_props p.1 p.2).2.2.2.2 v hv_sup
          have hend : v = endV p.1.1 p.1.2 ∨ v = endU p.1.1 (finNext (hm_pos p.1.1) p.1.2) := by
            rcases hor with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr h2
            · exact False.elim (hv_not_U h3)
          exact ⟨p, ⟨hp_att, hend⟩, huU, hadj_vu⟩
        · rintro ⟨p, ⟨hp_att, _⟩, huU, hadj_vu⟩
          exact ⟨p, hp_att, huU, hadj_vu⟩
      rw [hbi_eq]
      have hper_p : ∀ p ∈ S_act, (U.filter ((Q p.1 p.2).graph.Adj v)).card ≤ 1 := by
        intro p hp
        have hend := (Finset.mem_filter.mp hp).2
        rcases hend with hvu | hvv
        · have hv_eq : v = (Q p.1 p.2).u := hvu.trans (hQ_props p.1 p.2).1.symm
          rw [hv_eq]
          exact (Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_univ U))).trans
            (card_filter_graph_adj_u_le_one _)
        · have hv_eq : v = (Q p.1 p.2).v := hvv.trans (hQ_props p.1 p.2).2.1.symm
          rw [hv_eq]
          exact (Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_univ U))).trans
            (card_filter_graph_adj_v_le_one _)
      have hact_card : S_act.card ≤ 2 * 2 ^ (3 * k / 4) := by
        have hinj_val : Function.Injective (Subtype.val : {p // p ∈ S} → Idx) :=
          Subtype.val_injective
        rw [← Finset.card_image_of_injective S_act hinj_val]
        refine (Finset.card_le_card ?_).trans (hlink_mult v)
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      calc
        (S_act.biUnion (fun p ↦ U.filter ((Q p.1 p.2).graph.Adj v))).card
          ≤ ∑ p ∈ S_act, (U.filter ((Q p.1 p.2).graph.Adj v)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ S_act, 1 := Finset.sum_le_sum hper_p
        _ = S_act.card := by simp
        _ ≤ 2 * 2 ^ (3 * k / 4) := hact_card
    have hWbatch_le : W_batch.card ≤ 2 ^ (11 * k / 16 + 16) := by
      let S_j₀ := S.attach.filter (fun p ↦ p.1.1 = p₀.1)
      have hSj₀_card : S_j₀.card ≤ m p₀.1 := by
        have hcard_att : S_j₀.attach.card ≤ Fintype.card (Fin (m p₀.1)) := by
          have := Fintype.card_le_of_injective
            (fun (x : {q // q ∈ S_j₀}) ↦
              ((Finset.mem_filter.mp x.2).2 ▸ x.1.1.2 : Fin (m p₀.1)))
            (by
              rintro ⟨⟨⟨j₁, r₁⟩, h₁⟩, hm₁⟩ ⟨⟨⟨j₂, r₂⟩, h₂⟩, hm₂⟩ hEq
              have hj₁ : j₁ = p₀.1 := (Finset.mem_filter.mp hm₁).2
              have hj₂ : j₂ = p₀.1 := (Finset.mem_filter.mp hm₂).2
              subst hj₁
              subst hj₂
              ext
              · rfl
              · exact heq_of_eq hEq)
          simpa using this
        simpa using hcard_att
      have hsup_card : ∀ p ∈ S_j₀,
          ((Q p.1 p.2).walk.support.toFinset ∩ U).card ≤ 2 ^ (k / 16 + 16) := by
        intro p _
        have h1 : ((Q p.1 p.2).walk.support.toFinset ∩ U).card ≤
            (Q p.1 p.2).walk.support.length :=
          (Finset.card_le_card Finset.inter_subset_left).trans (List.toFinset_card_le _)
        rw [Walk.length_support] at h1
        have hlen := (hQ_props p.1 p.2).2.2.2.1
        have hpow : 2 ^ (k / 16 + 15) + 1 ≤ 2 ^ (k / 16 + 16) := by
          have hge : 1 ≤ 2 ^ (k / 16 + 15) := Nat.one_le_pow _ 2 (by norm_num)
          have hmul : 2 ^ (k / 16 + 16) = 2 * 2 ^ (k / 16 + 15) := by
            rw [show k / 16 + 16 = 1 + (k / 16 + 15) by omega, pow_add]
            norm_num
          omega
        omega
      calc
        W_batch.card ≤ ∑ p ∈ S_j₀, ((Q p.1 p.2).walk.support.toFinset ∩ U).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ S_j₀, 2 ^ (k / 16 + 16) := Finset.sum_le_sum hsup_card
        _ = S_j₀.card * 2 ^ (k / 16 + 16) := by simp
        _ ≤ m p₀.1 * 2 ^ (k / 16 + 16) := Nat.mul_le_mul_right _ hSj₀_card
        _ ≤ 2 ^ (5 * k / 8) * 2 ^ (k / 16 + 16) := Nat.mul_le_mul_right _ (hm_ub p₀.1)
        _ = 2 ^ (5 * k / 8 + (k / 16 + 16)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (11 * k / 16 + 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hW_card : W_forbid.card ≤ 2 ^ (3 * k / 4 + 10) := by
      have h1 : W_forbid.card ≤ (W_x ∪ W_y).card + W_batch.card := Finset.card_union_le _ _
      have h2 : (W_x ∪ W_y).card ≤ W_x.card + W_y.card := Finset.card_union_le _ _
      have hx_c := hW_end_le x hx_not_U
      have hy_c := hW_end_le y hy_not_U
      have hb_le : 2 ^ (11 * k / 16 + 16) ≤ 4 * 2 ^ (3 * k / 4) := by
        rw [show 4 * 2 ^ (3 * k / 4) = 2 ^ (3 * k / 4 + 2) by
          rw [show 3 * k / 4 + 2 = 2 + 3 * k / 4 by omega, pow_add]; norm_num]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h8 : 8 * 2 ^ (3 * k / 4) ≤ 2 ^ (3 * k / 4 + 10) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      change W_x.card ≤ _ at hx_c
      change W_y.card ≤ _ at hy_c
      omega
    -- Route `Q_raw` in `Γ \ E_used` via `hR` and lift to `Q₀ : SimplePath Γ`.
    obtain ⟨Q_raw, hQu, hQv, hQ2, hQlen, hQsup⟩ :=
      hR x y hxy_ne hx_not_U hy_not_U W_forbid hW_sub hW_card E_used hE_in_U hE_card
    let Q₀ : SimplePath Γ := Q_raw.mono sdiff_le
    have hQ₀_u : Q₀.u = x := hQu
    have hQ₀_v : Q₀.v = y := hQv
    have hQ₀_len2 : 2 ≤ Q₀.walk.length := by
      simpa [Q₀, SimplePath.mono] using hQ2
    have hQ₀_len_ub : Q₀.walk.length ≤ 2 ^ (k / 16 + 15) := by
      simpa [Q₀, SimplePath.mono] using hQlen
    have hQ₀_sup : ∀ z ∈ Q₀.walk.support, z = x ∨ z = y ∨ z ∈ U \ W_forbid := by
      intro z hz
      rw [SimplePath.mono_support] at hz
      exact hQsup z hz
    -- Key lemma: `Q₀.graph` is edge-disjoint from `(Q p hp).graph` for every `p ∈ S`.
    have hQ₀_disj_S : ∀ p (hp : p ∈ S), Disjoint Q₀.graph (Q p hp).graph := by
      intro p hp
      rw [disjoint_iff_inf_le]
      rintro a c ⟨hQ₀_ac, hQp_ac⟩
      have hraw_ac : (Γ \ E_used).Adj a c := by
        rw [SimplePath.mono_graph] at hQ₀_ac
        exact Q_raw.graph_le hQ₀_ac
      have ⟨ha_sup, hc_sup⟩ := Q₀.adj_imp_mem_support hQ₀_ac
      have ha_cases := hQ₀_sup a ha_sup
      have hc_cases := hQ₀_sup c hc_sup
      -- Cannot have both `a, c ∈ {x, y}` because `Q₀` has length `≥ 2`.
      have hnot_both_end : ¬ ((a = x ∨ a = y) ∧ (c = x ∨ c = y)) := by
        rintro ⟨ha_xy, hc_xy⟩
        have hno_chord := not_graph_adj_endpoints_of_two_le_length Q₀ hQ₀_len2
        rw [hQ₀_u, hQ₀_v] at hno_chord
        rcases ha_xy with rfl | rfl <;> rcases hc_xy with rfl | rfl
        · exact hQ₀_ac.ne rfl
        · exact hno_chord hQ₀_ac
        · exact hno_chord hQ₀_ac.symm
        · exact hQ₀_ac.ne rfl
      -- Cannot have both `a, c ∈ U` because `s(a, c) ∈ E_set`.
      have hnot_both_U : ¬ (a ∈ U ∧ c ∈ U) := by
        rintro ⟨haU, hcU⟩
        have he_mem : s(a, c) ∈ E_set := by
          refine Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, ?_⟩
          refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hQp_ac, fun z hz ↦ ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact haU
          · exact hcU
        have hE_ac : E_used.Adj a c := (graphOfEdges_adj Γ E_set a c).mpr ⟨hraw_ac.1, he_mem⟩
        exact hraw_ac.2 hE_ac
      -- Hence one endpoint is in `{x, y}` and the other is in `U \ W_forbid`, contradicting `W_x ∪ W_y`.
      rcases ha_cases with hax | hay | haUW
      · rcases hc_cases with hcx | hcy | hcUW
        · exact hnot_both_end ⟨Or.inl hax, Or.inl hcx⟩
        · exact hnot_both_end ⟨Or.inl hax, Or.inr hcy⟩
        · rw [Finset.mem_sdiff] at hcUW
          subst hax
          have hc_Wx : c ∈ W_x := Finset.mem_biUnion.mpr
            ⟨⟨p, hp⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨hcUW.1, hQp_ac⟩⟩
          exact hcUW.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hc_Wx))
      · rcases hc_cases with hcx | hcy | hcUW
        · exact hnot_both_end ⟨Or.inr hay, Or.inl hcx⟩
        · exact hnot_both_end ⟨Or.inr hay, Or.inr hcy⟩
        · rw [Finset.mem_sdiff] at hcUW
          subst hay
          have hc_Wy : c ∈ W_y := Finset.mem_biUnion.mpr
            ⟨⟨p, hp⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨hcUW.1, hQp_ac⟩⟩
          exact hcUW.2 (Finset.mem_union_left _ (Finset.mem_union_right _ hc_Wy))
      · rcases hc_cases with hcx | hcy | hcUW
        · rw [Finset.mem_sdiff] at haUW
          subst hcx
          have ha_Wx : a ∈ W_x := Finset.mem_biUnion.mpr
            ⟨⟨p, hp⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨haUW.1, hQp_ac.symm⟩⟩
          exact haUW.2 (Finset.mem_union_left _ (Finset.mem_union_left _ ha_Wx))
        · rw [Finset.mem_sdiff] at haUW
          subst hcy
          have ha_Wy : a ∈ W_y := Finset.mem_biUnion.mpr
            ⟨⟨p, hp⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨haUW.1, hQp_ac.symm⟩⟩
          exact haUW.2 (Finset.mem_union_left _ (Finset.mem_union_right _ ha_Wy))
        · exact hnot_both_U ⟨(Finset.mem_sdiff.mp haUW).1, (Finset.mem_sdiff.mp hcUW).1⟩
    -- Key lemma: `Q₀` is `U`-vertex-disjoint from `Q ⟨p₀.1, r'⟩` for any `⟨p₀.1, r'⟩ ∈ S`.
    have hQ₀_batch_S : ∀ (r' : Fin (m p₀.1)) (hr' : ⟨p₀.1, r'⟩ ∈ S) (u : V),
        u ∈ U → u ∈ Q₀.walk.support → u ∉ (Q ⟨p₀.1, r'⟩ hr').walk.support := by
      intro r' hr' u huU hu_Q₀ hu_Qr'
      rcases hQ₀_sup u hu_Q₀ with rfl | rfl | huUW
      · exact hx_not_U huU
      · exact hy_not_U huU
      · rw [Finset.mem_sdiff] at huUW
        have hu_Wb : u ∈ W_batch := by
          refine Finset.mem_biUnion.mpr ⟨⟨⟨p₀.1, r'⟩, hr'⟩, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩
          · exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hu_Qr', huU⟩
        exact huUW.2 (Finset.mem_union_right _ hu_Wb)
    -- Assemble the extended family `Q'` on `insert p₀ S`.
    let Q' : (p : Idx) → p ∈ insert p₀ S → SimplePath Γ := fun p hp ↦
      if h : p = p₀ then Q₀
      else Q p (by
        rcases Finset.mem_insert.mp hp with hEq | hS
        · exact False.elim (h hEq)
        · exact hS)
    have hQ'_self : ∀ hp : p₀ ∈ insert p₀ S, Q' p₀ hp = Q₀ := fun _ ↦ dif_pos rfl
    have hQ'_other : ∀ p (hpS : p ∈ S) (hp : p ∈ insert p₀ S), Q' p hp = Q p hpS := by
      intro p hpS hp
      have hne : p ≠ p₀ := fun hEq ↦ hp₀_not (hEq ▸ hpS)
      exact dif_neg hne
    refine ⟨Q', ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · rw [hQ'_self hp]
        refine ⟨hQ₀_u, hQ₀_v, hQ₀_len2, hQ₀_len_ub, fun z hz ↦ ?_⟩
        rcases hQ₀_sup z hz with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mp h3).1)
      · rw [hQ'_other p hpS hp]
        exact hQ_props p hpS
    · intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_insert.mp hp₁ with rfl | hp₁S <;>
        rcases Finset.mem_insert.mp hp₂ with rfl | hp₂S
      · exact False.elim (hne rfl)
      · rw [hQ'_self hp₁, hQ'_other p₂ hp₂S hp₂]
        exact hQ₀_disj_S p₂ hp₂S
      · rw [hQ'_other p₁ hp₁S hp₁, hQ'_self hp₂]
        exact (hQ₀_disj_S p₁ hp₁S).symm
      · rw [hQ'_other p₁ hp₁S hp₁, hQ'_other p₂ hp₂S hp₂]
        exact hQ_disj p₁ hp₁S p₂ hp₂S hne
    · intro j r₁ r₂ h₁ h₂ hne_r u huU hu₁ hu₂
      rcases Finset.mem_insert.mp h₁ with hEq₁ | h₁S <;>
        rcases Finset.mem_insert.mp h₂ with hEq₂ | h₂S
      · have : r₁ = r₂ := by
          have h12 : (⟨j, r₁⟩ : Idx) = ⟨j, r₂⟩ := hEq₁.trans hEq₂.symm
          exact eq_of_heq (Sigma.mk.inj_iff.mp h12).2
        exact hne_r this
      · rw [hQ'_other ⟨j, r₂⟩ h₂S h₂] at hu₂
        rcases p₀ with ⟨j₀, r₀⟩
        have hj : j = j₀ := (Sigma.mk.inj_iff.mp hEq₁).1
        subst hj
        have hr : r₁ = r₀ := eq_of_heq (Sigma.mk.inj_iff.mp hEq₁).2
        subst hr
        rw [hQ'_self h₁] at hu₁
        exact hQ₀_batch_S r₂ h₂S u huU hu₁ hu₂
      · rw [hQ'_other ⟨j, r₁⟩ h₁S h₁] at hu₁
        rcases p₀ with ⟨j₀, r₀⟩
        have hj : j = j₀ := (Sigma.mk.inj_iff.mp hEq₂).1
        subst hj
        have hr : r₂ = r₀ := eq_of_heq (Sigma.mk.inj_iff.mp hEq₂).2
        subst hr
        rw [hQ'_self h₂] at hu₂
        exact hQ₀_batch_S r₁ h₁S u huU hu₂ hu₁
      · rw [hQ'_other ⟨j, r₁⟩ h₁S h₁] at hu₁
        rw [hQ'_other ⟨j, r₂⟩ h₂S h₂] at hu₂
        exact hQ_batch j r₁ r₂ h₁S h₂S hne_r u huU hu₁ hu₂

open scoped Classical in
/-- Concatenate `M ≥ 1` pairwise vertex-disjoint paths `P' 0, ..., P' (M - 1)` with `M` link paths
`Q' 0, ..., Q' (M - 1)` into a single simple cycle (`1` piece in `HasCycleEdgeDecomp`). -/
lemma close_single_batch_daisy_chain {W : Type*} [Fintype W] {G_amb : SimpleGraph W}
    {M : ℕ} (hM : 1 ≤ M)
    (P' Q' : Fin M → SimplePath G_amb)
    (hQ_ends : ∀ r : Fin M, (Q' r).u = (P' r).v ∧ (Q' r).v = (P' (finNext hM r)).u)
    (hP_vdisj : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ∀ w, w ∈ (P' r₁).walk.support → w ∉ (P' r₂).walk.support)
    (hPQ_edisj : ∀ r₁ r₂ : Fin M, Disjoint (P' r₁).graph (Q' r₂).graph)
    (hQQ_edisj : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ → Disjoint (Q' r₁).graph (Q' r₂).graph)
    (hPQ_inter : ∀ r₁ r₂ : Fin M, ∀ w,
      w ∈ (P' r₁).walk.support → w ∈ (Q' r₂).walk.support →
      w = (Q' r₂).u ∨ w = (Q' r₂).v)
    (hQQ_inter : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ → ∀ w,
      w ∈ (Q' r₁).walk.support → w ∈ (Q' r₂).walk.support →
      (w = (Q' r₁).u ∨ w = (Q' r₁).v) ∧ (w = (Q' r₂).u ∨ w = (Q' r₂).v)) :
    HasCycleEdgeDecomp ((⨆ r : Fin M, (P' r).graph) ⊔ (⨆ r : Fin M, (Q' r).graph)) 1 := by
  -- Every vertex of `Q' r` that also lies on some `Q' r'` (`r ≠ r'`) or some `P'` lies on `P' r` or `P' (finNext hM r)`.
  have hQ_end_mem : ∀ r : Fin M,
      (Q' r).u ∈ (P' r).walk.support ∧ (Q' r).v ∈ (P' (finNext hM r)).walk.support := by
    intro r
    rw [(hQ_ends r).1, (hQ_ends r).2]
    exact ⟨(P' r).v_mem_support, (P' (finNext hM r)).u_mem_support⟩
  -- Build open daisy chain up to index `s < M`.
  have hchain : ∀ (s : ℕ) (hs : s < M),
      ∃ C : SimplePath G_amb,
        C.u = (P' ⟨0, hM⟩).u ∧
        C.v = (P' ⟨s, hs⟩).v ∧
        C.graph =
          (⨆ r ∈ (Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 ≤ s), (P' r).graph) ⊔
          (⨆ r ∈ (Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 < s), (Q' r).graph) ∧
        (∀ w ∈ C.walk.support,
          (∃ r : Fin M, r.1 ≤ s ∧ w ∈ (P' r).walk.support) ∨
          (∃ r : Fin M, r.1 < s ∧ w ∈ (Q' r).walk.support)) := by
    intro s
    induction s with
    | zero =>
      intro hs0
      refine ⟨P' ⟨0, hM⟩, rfl, rfl, ?_, ?_⟩
      · have hf1 : (Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 ≤ 0) = {⟨0, hM⟩} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        have hf2 : (Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 < 0) = ∅ := by
          ext r
          simp
        rw [hf1, hf2, Finset.iSup_singleton]
        simp
      · intro w hw
        exact Or.inl ⟨⟨0, hM⟩, le_rfl, hw⟩
    | succ s ih =>
      intro hs1
      have hs : s < M := by omega
      obtain ⟨C, hCu, hCv, hCgraph, hCsup⟩ := ih hs
      let r_s : Fin M := ⟨s, hs⟩
      let r_s1 : Fin M := ⟨s + 1, hs1⟩
      have hnext_s : finNext hM r_s = r_s1 := by
        ext
        simp [finNext, r_s, r_s1, Nat.mod_eq_of_lt hs1]
      -- Helper: any vertex in `C.walk.support` that equals `(Q' r_s).u` or `(Q' r_s).v` must be `(Q' r_s).u`.
      have hC_on_P : ∀ w ∈ C.walk.support,
          (w = (Q' r_s).u ∨ w = (Q' r_s).v) → w = (P' r_s).v := by
        intro w hw_C hw_end
        rcases hw_end with hwu | hwv
        · exact hwu.trans (hQ_ends r_s).1
        · exfalso
          have hw_Ps1 : w ∈ (P' r_s1).walk.support := by
            rw [hwv, (hQ_ends r_s).2, hnext_s]
            exact (P' r_s1).u_mem_support
          rcases hCsup w hw_C with ⟨r, hr_le, hw_Pr⟩ | ⟨r, hr_lt, hw_Qr⟩
          · have hr_ne : r ≠ r_s1 := by
              intro hEq
              have : r.1 = s + 1 := congrArg Fin.val hEq
              omega
            exact hP_vdisj r r_s1 hr_ne w hw_Pr hw_Ps1
          · rcases hPQ_inter r_s1 r w hw_Ps1 hw_Qr with hru | hrv
            · have hr_ne : r ≠ r_s1 := by
                intro hEq
                have : r.1 = s + 1 := congrArg Fin.val hEq
                omega
              exact hP_vdisj r r_s1 hr_ne w (hru ▸ (hQ_end_mem r).1) hw_Ps1
            · have hr_next_eq : finNext hM r = ⟨r.1 + 1, by omega⟩ := by
                ext
                simp [finNext, Nat.mod_eq_of_lt (by omega : r.1 + 1 < M)]
              have hr_next_ne : finNext hM r ≠ r_s1 := by
                rw [hr_next_eq]
                intro hEq
                have : r.1 + 1 = s + 1 := congrArg Fin.val hEq
                omega
              exact hP_vdisj (finNext hM r) r_s1 hr_next_ne w (hrv ▸ (hQ_end_mem r).2) hw_Ps1
      -- First concat: `H = C.concat (Q' r_s)`.
      have hjoin1 : C.v = (Q' r_s).u := hCv.trans (hQ_ends r_s).1.symm
      have hinter1 : ∀ w, w ∈ C.walk.support → w ∈ (Q' r_s).walk.support → w = C.v := by
        intro w hwC hwQs
        have hor : w = (Q' r_s).u ∨ w = (Q' r_s).v := by
          rcases hCsup w hwC with ⟨r, _, hwPr⟩ | ⟨r, hr_lt, hwQr⟩
          · exact hPQ_inter r r_s w hwPr hwQs
          · have hr_ne : r ≠ r_s := by
              intro hEq
              have : r.1 = s := congrArg Fin.val hEq
              omega
            exact (hQQ_inter r r_s hr_ne w hwQr hwQs).2
        exact (hC_on_P w hwC hor).trans hCv.symm
      let H := C.concat (Q' r_s) hjoin1 hinter1
      -- Second concat: `C' = H.concat (P' r_s1)`.
      have hjoin2 : H.v = (P' r_s1).u := by
        change (Q' r_s).v = (P' r_s1).u
        rw [(hQ_ends r_s).2, hnext_s]
      have hinter2 : ∀ w, w ∈ H.walk.support → w ∈ (P' r_s1).walk.support → w = H.v := by
        intro w hwH hwPs1
        rw [SimplePath.concat_support_mem] at hwH
        rcases hwH with hwC | hwQs
        · exfalso
          rcases hCsup w hwC with ⟨r, hr_le, hwPr⟩ | ⟨r, hr_lt, hwQr⟩
          · have hr_ne : r ≠ r_s1 := by
              intro hEq
              have : r.1 = s + 1 := congrArg Fin.val hEq
              omega
            exact hP_vdisj r r_s1 hr_ne w hwPr hwPs1
          · rcases hPQ_inter r_s1 r w hwPs1 hwQr with hru | hrv
            · have hr_ne : r ≠ r_s1 := by
                intro hEq
                have : r.1 = s + 1 := congrArg Fin.val hEq
                omega
              exact hP_vdisj r r_s1 hr_ne w (hru ▸ (hQ_end_mem r).1) hwPs1
            · have hr_next_eq : finNext hM r = ⟨r.1 + 1, by omega⟩ := by
                ext
                simp [finNext, Nat.mod_eq_of_lt (by omega : r.1 + 1 < M)]
              have hr_next_ne : finNext hM r ≠ r_s1 := by
                rw [hr_next_eq]
                intro hEq
                have : r.1 + 1 = s + 1 := congrArg Fin.val hEq
                omega
              exact hP_vdisj (finNext hM r) r_s1 hr_next_ne w (hrv ▸ (hQ_end_mem r).2) hwPs1
        · rcases hPQ_inter r_s1 r_s w hwPs1 hwQs with hsu | hsv
          · exfalso
            have hrs_ne : r_s ≠ r_s1 := by
              intro hEq
              have : s = s + 1 := congrArg Fin.val hEq
              omega
            exact hP_vdisj r_s r_s1 hrs_ne w (hsu ▸ (hQ_end_mem r_s).1) hwPs1
          · exact hsv
      let C' := H.concat (P' r_s1) hjoin2 hinter2
      refine ⟨C', hCu, rfl, ?_, ?_⟩
      · have hfP : (Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 ≤ s + 1) =
            insert r_s1 ((Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 ≤ s)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, r_s1]
          omega
        have hfQ : (Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 < s + 1) =
            insert r_s ((Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 < s)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, r_s]
          omega
        rw [hfP, hfQ, Finset.iSup_insert, Finset.iSup_insert]
        dsimp [C', H]
        rw [SimplePath.concat_graph, SimplePath.concat_graph, hCgraph]
        ac_rfl
      · intro w hw
        change w ∈ (H.concat (P' r_s1) hjoin2 hinter2).walk.support at hw
        rw [SimplePath.concat_support_mem] at hw
        rcases hw with hwH | hwPs1
        · change w ∈ (C.concat (Q' r_s) hjoin1 hinter1).walk.support at hwH
          rw [SimplePath.concat_support_mem] at hwH
          rcases hwH with hwC | hwQs
          · rcases hCsup w hwC with ⟨r, hr_le, hwPr⟩ | ⟨r, hr_lt, hwQr⟩
            · exact Or.inl ⟨r, by omega, hwPr⟩
            · exact Or.inr ⟨r, by omega, hwQr⟩
          · exact Or.inr ⟨r_s, by dsimp [r_s]; omega, hwQs⟩
        · exact Or.inl ⟨r_s1, le_rfl, hwPs1⟩
  -- Close `C` at `s = M - 1` with `Q' ⟨M - 1, _⟩`.
  have hlast_lt : M - 1 < M := by omega
  obtain ⟨C, hCu, hCv, hCgraph, hCsup⟩ := hchain (M - 1) hlast_lt
  let r_last : Fin M := ⟨M - 1, hlast_lt⟩
  have hnext_last : finNext hM r_last = ⟨0, hM⟩ := by
    ext
    simp [finNext, r_last, Nat.sub_add_cancel hM]
  have hQu_eq : (Q' r_last).u = C.v := (hQ_ends r_last).1.trans hCv.symm
  have hQv_eq : (Q' r_last).v = C.u := by
    rw [(hQ_ends r_last).2, hnext_last, hCu]
  have hdisj_close : Disjoint C.graph (Q' r_last).graph := by
    rw [hCgraph, disjoint_sup_left]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro a c ⟨h1, h2⟩
      rw [iSup_adj] at h1
      obtain ⟨r, h1'⟩ := h1
      rw [iSup_adj] at h1'
      obtain ⟨-, hPr⟩ := h1'
      exact disjoint_iff_inf_le.mp (hPQ_edisj r r_last) ⟨hPr, h2⟩
    · rw [disjoint_iff_inf_le]
      intro a c ⟨h1, h2⟩
      rw [iSup_adj] at h1
      obtain ⟨r, h1'⟩ := h1
      rw [iSup_adj] at h1'
      obtain ⟨hr_mem, hQr⟩ := h1'
      have hr_lt : r.1 < M - 1 := (Finset.mem_filter.mp hr_mem).2
      have hr_ne : r ≠ r_last := by
        intro hEq
        have : r.1 = M - 1 := congrArg Fin.val hEq
        omega
      exact disjoint_iff_inf_le.mp (hQQ_edisj r r_last hr_ne) ⟨hQr, h2⟩
  have hinter_close : ∀ w, w ∈ C.walk.support → w ∈ (Q' r_last).walk.support →
      w = C.u ∨ w = C.v := by
    intro w hwC hwQlast
    have hor : w = (Q' r_last).u ∨ w = (Q' r_last).v := by
      rcases hCsup w hwC with ⟨r, _, hwPr⟩ | ⟨r, hr_lt, hwQr⟩
      · exact hPQ_inter r r_last w hwPr hwQlast
      · have hr_ne : r ≠ r_last := by
          intro hEq
          have : r.1 = M - 1 := congrArg Fin.val hEq
          omega
        exact (hQQ_inter r r_last hr_ne w hwQr hwQlast).2
    rcases hor with hwu | hwv
    · exact Or.inr (hwu.trans hQu_eq)
    · exact Or.inl (hwv.trans hQv_eq)
  have hcyc := SimplePath.close_cycle C (Q' r_last) hQu_eq hQv_eq hdisj_close hinter_close
  have hgraph_tot : C.graph ⊔ (Q' r_last).graph =
      (⨆ r : Fin M, (P' r).graph) ⊔ (⨆ r : Fin M, (Q' r).graph) := by
    have hfP_all : (Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 ≤ M - 1) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := r.2
      omega
    have hfQ_all : insert r_last ((Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 < M - 1)) =
        Finset.univ := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Fin.ext_iff, r_last]
      have := r.2
      omega
    have hiSupP : (⨆ r ∈ (Finset.univ : Finset (Fin M)), (P' r).graph) =
        ⨆ r : Fin M, (P' r).graph := by
      ext a c
      simp [iSup_adj]
    have hiSupQ : (⨆ r ∈ (Finset.univ : Finset (Fin M)), (Q' r).graph) =
        ⨆ r : Fin M, (Q' r).graph := by
      ext a c
      simp [iSup_adj]
    have hQ_split : (⨆ r : Fin M, (Q' r).graph) =
        (Q' r_last).graph ⊔
          ⨆ r ∈ (Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 < M - 1), (Q' r).graph := by
      calc (⨆ r : Fin M, (Q' r).graph)
          = ⨆ r ∈ (Finset.univ : Finset (Fin M)), (Q' r).graph := hiSupQ.symm
        _ = ⨆ r ∈ insert r_last ((Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 < M - 1)),
              (Q' r).graph := by rw [hfQ_all]
        _ = (Q' r_last).graph ⊔
              ⨆ r ∈ (Finset.univ : Finset (Fin M)).filter (fun r ↦ r.1 < M - 1), (Q' r).graph :=
            Finset.iSup_insert _ _ _
    rw [hCgraph, hfP_all, hiSupP, hQ_split]
    ac_rfl
  exact hcyc.congr_graph hgraph_tot

open scoped Classical in
/-- **Embedded Batch Daisy-Chain Routing (`emb : V ↪ W`)**:
Routes `b` batches `(m : Fin b → ℕ)` of paths `P j r : SimplePath G` in an ambient graph
`G : SimpleGraph W` whose endpoints `emb (endU j r), emb (endV j r)` lie in an embedded cluster
`V ↪ W` hosting `IsReservoirRouter Γ U`, closing each batch into `1` simple cycle (`b` cycles
total) using reservoir edges `Γ_used ≤ Γ`. -/
theorem daisy_chain_batches_to_cycles_emb {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph W} {Γ : SimpleGraph V} {U : Finset V}
    (emb : V ↪ W)
    (hR : IsReservoirRouter Γ U)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    {b : ℕ} {m : Fin b → ℕ}
    (hm_pos : ∀ j, 1 ≤ m j)
    (hm_ub : ∀ j, m j ≤ 2 ^ (Nat.log 2 (Fintype.card V) / 2))
    (hsum_m : ∑ j : Fin b, m j ≤ 2 ^ (3 * Nat.log 2 (Fintype.card V) / 2))
    (P : (j : Fin b) → Fin (m j) → SimplePath G)
    (endU endV : (j : Fin b) → Fin (m j) → V)
    (hendU : ∀ j r, (P j r).u = emb (endU j r))
    (hendV : ∀ j r, (P j r).v = emb (endV j r))
    (hbatch_vdisj : ∀ (j : Fin b) (r₁ r₂ : Fin (m j)), r₁ ≠ r₂ →
      ∀ w, w ∈ (P j r₁).walk.support → w ∉ (P j r₂).walk.support)
    (hP_edisj : ∀ (j₁ : Fin b) (r₁ : Fin (m j₁)) (j₂ : Fin b) (r₂ : Fin (m j₂)),
      (⟨j₁, r₁⟩ : Σ j : Fin b, Fin (m j)) ≠ ⟨j₂, r₂⟩ →
      Disjoint (P j₁ r₁).graph (P j₂ r₂).graph)
    (hP_Γ : ∀ j r, Disjoint (P j r).graph (Γ.map emb))
    (hP_U : ∀ j r, ∀ u ∈ U, emb u ∉ (P j r).walk.support)
    (hmult : ∀ v : V,
      (∑ j : Fin b,
        ((Finset.univ : Finset (Fin (m j))).filter (fun r ↦ v = endU j r ∨ v = endV j r)).card) ≤
      2 ^ (3 * Nat.log 2 (Fintype.card V) / 4)) :
    ∃ Γ_used : SimpleGraph V,
      Γ_used ≤ Γ ∧
      HasCycleEdgeDecomp ((⨆ j : Fin b, ⨆ r : Fin (m j), (P j r).graph) ⊔ Γ_used.map emb) b := by
  have hm_ub' : ∀ j, m j ≤ 2 ^ (5 * Nat.log 2 (Fintype.card V) / 8) := fun j ↦
    (hm_ub j).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hendU_not_U : ∀ j r, endU j r ∉ U := by
    intro j r hu
    have hmem : emb (endU j r) ∈ (P j r).walk.support := hendU j r ▸ (P j r).u_mem_support
    exact hP_U j r (endU j r) hu hmem
  have hendV_not_U : ∀ j r, endV j r ∉ U := by
    intro j r hv
    have hmem : emb (endV j r) ∈ (P j r).walk.support := hendV j r ▸ (P j r).v_mem_support
    exact hP_U j r (endV j r) hv hmem
  have hend_ne : ∀ (j : Fin b) (r : Fin (m j)), endV j r ≠ endU j (finNext (hm_pos j) r) := by
    intro j r hEq
    by_cases hsame : finNext (hm_pos j) r = r
    · rw [hsame] at hEq
      have hne_P := (P j r).ne_endpoints
      rw [hendU j r, hendV j r] at hne_P
      exact hne_P (congrArg emb hEq.symm)
    · have hm1 : emb (endV j r) ∈ (P j r).walk.support := hendV j r ▸ (P j r).v_mem_support
      have hm2 : emb (endV j r) ∈ (P j (finNext (hm_pos j) r)).walk.support := by
        rw [hEq, ← hendU j (finNext (hm_pos j) r)]
        exact (P j (finNext (hm_pos j) r)).u_mem_support
      exact hbatch_vdisj j r (finNext (hm_pos j) r) (Ne.symm hsame) (emb (endV j r)) hm1 hm2
  obtain ⟨Q, hQ_ends, hQ_sup, hQ_edisj, hQ_batchU⟩ :=
    exists_batch_link_paths hR hk hm_pos hm_ub' hsum_m endU endV
      hend_ne hendU_not_U hendV_not_U hmult
  -- Ambient graph `G_amb = G ⊔ Γ.map emb` and homomorphism `φ : Γ →g G_amb`.
  let G_amb : SimpleGraph W := G ⊔ Γ.map emb
  let φ : Γ →g G_amb :=
    { toFun := emb
      map_rel' := fun hadj ↦ Or.inr ((SimpleGraph.map_adj_apply (f := emb)).mpr hadj) }
  let P_amb : (j : Fin b) → Fin (m j) → SimplePath G_amb :=
    fun j r ↦ (P j r).mono le_sup_left
  let Q_amb : (j : Fin b) → Fin (m j) → SimplePath G_amb :=
    fun j r ↦ (Q j r).map φ emb.injective
  have hQ_amb_graph : ∀ j r, (Q_amb j r).graph = (Q j r).graph.map emb := by
    intro j r
    ext a c
    simp [Q_amb, φ, SimplePath.map_graph_adj, SimpleGraph.map_adj]
  -- Close each batch `j : Fin b` into `1` cycle via `close_single_batch_daisy_chain`.
  let BatchGraph : Fin b → SimpleGraph W := fun j ↦
    (⨆ r : Fin (m j), (P j r).graph) ⊔ (⨆ r : Fin (m j), (Q j r).graph.map emb)
  have hbatch_decomp : ∀ j : Fin b, HasCycleEdgeDecomp (BatchGraph j) 1 := by
    intro j
    have h1 := close_single_batch_daisy_chain (hm_pos j) (P_amb j) (Q_amb j)
      (by
        intro r
        simp [P_amb, Q_amb, φ, (hQ_ends j r).1, (hQ_ends j r).2, hendU, hendV])
      (by
        intro r₁ r₂ hne w hw₁ hw₂
        rw [SimplePath.mono_support] at hw₁ hw₂
        exact hbatch_vdisj j r₁ r₂ hne w hw₁ hw₂)
      (by
        intro r₁ r₂
        rw [SimplePath.mono_graph, hQ_amb_graph]
        exact (hP_Γ j r₁).mono_right (map_mono_emb emb (Q j r₂).graph_le))
      (by
        intro r₁ r₂ hne
        rw [hQ_amb_graph, hQ_amb_graph]
        have hne_sig : (⟨j, r₁⟩ : Σ j' : Fin b, Fin (m j')) ≠ ⟨j, r₂⟩ :=
          fun hEq ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)
        exact disjoint_map_emb emb (hQ_edisj j r₁ j r₂ hne_sig))
      (by
        intro r₁ r₂ w hwP hwQ
        rw [SimplePath.mono_support] at hwP
        rw [SimplePath.map_support, List.mem_map] at hwQ
        obtain ⟨z, hzQ, rfl⟩ := hwQ
        rcases hQ_sup j r₂ z hzQ with rfl | rfl | hzU
        · left
          simp [Q_amb, φ, (hQ_ends j r₂).1]
        · right
          simp [Q_amb, φ, (hQ_ends j r₂).2]
        · exact False.elim (hP_U j r₁ z hzU hwP))
      (by
        intro r₁ r₂ hne w hwQ₁ hwQ₂
        rw [SimplePath.map_support, List.mem_map] at hwQ₁ hwQ₂
        obtain ⟨z₁, hz₁, rfl⟩ := hwQ₁
        obtain ⟨z₂, hz₂, hw₂⟩ := hwQ₂
        have hz_eq : z₂ = z₁ := emb.injective hw₂
        rw [hz_eq] at hz₂
        have hc1 := hQ_sup j r₁ z₁ hz₁
        have hc2 := hQ_sup j r₂ z₁ hz₂
        have hnotU : z₁ ∉ U := fun hzU ↦ hQ_batchU j r₁ r₂ hne z₁ hzU hz₁ hz₂
        refine ⟨?_, ?_⟩
        · rcases hc1 with rfl | rfl | hzU
          · left; simp [Q_amb, φ, (hQ_ends j r₁).1]
          · right; simp [Q_amb, φ, (hQ_ends j r₁).2]
          · exact False.elim (hnotU hzU)
        · rcases hc2 with rfl | rfl | hzU
          · left; simp [Q_amb, φ, (hQ_ends j r₂).1]
          · right; simp [Q_amb, φ, (hQ_ends j r₂).2]
          · exact False.elim (hnotU hzU))
    have heq : ((⨆ r : Fin (m j), (P_amb j r).graph) ⊔ (⨆ r : Fin (m j), (Q_amb j r).graph)) =
        BatchGraph j := by
      dsimp [BatchGraph, P_amb]
      congr 1
      · ext a c; simp [iSup_adj]
      · ext a c; simp [iSup_adj, hQ_amb_graph]
    exact h1.congr_graph heq
  -- Pairwise disjointness of `BatchGraph j₁` and `BatchGraph j₂` for `j₁ ≠ j₂`.
  have hbatches_disj : ((Finset.univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint BatchGraph := by
    intro j₁ _ j₂ _ hj_ne
    dsimp [Function.onFun, BatchGraph]
    rw [disjoint_sup_left]
    refine ⟨?_, ?_⟩
    · rw [disjoint_sup_right]
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff_inf_le]
        intro a c ⟨h1, h2⟩
        rw [iSup_adj] at h1 h2
        obtain ⟨r₁, hr₁⟩ := h1
        obtain ⟨r₂, hr₂⟩ := h2
        have hne_sig : (⟨j₁, r₁⟩ : Σ j : Fin b, Fin (m j)) ≠ ⟨j₂, r₂⟩ :=
          fun hEq ↦ hj_ne (Sigma.mk.inj_iff.mp hEq).1
        exact disjoint_iff_inf_le.mp (hP_edisj j₁ r₁ j₂ r₂ hne_sig) ⟨hr₁, hr₂⟩
      · rw [disjoint_iff_inf_le]
        intro a c ⟨h1, h2⟩
        rw [iSup_adj] at h1 h2
        obtain ⟨r₁, hr₁⟩ := h1
        obtain ⟨r₂, hr₂⟩ := h2
        exact disjoint_iff_inf_le.mp
          ((hP_Γ j₁ r₁).mono_right (map_mono_emb emb (Q j₂ r₂).graph_le)) ⟨hr₁, hr₂⟩
    · rw [disjoint_sup_right]
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff_inf_le]
        intro a c ⟨h1, h2⟩
        rw [iSup_adj] at h1 h2
        obtain ⟨r₁, hr₁⟩ := h1
        obtain ⟨r₂, hr₂⟩ := h2
        exact disjoint_iff_inf_le.mp
          (((hP_Γ j₂ r₂).mono_right (map_mono_emb emb (Q j₁ r₁).graph_le)).symm) ⟨hr₁, hr₂⟩
      · rw [disjoint_iff_inf_le]
        intro a c ⟨h1, h2⟩
        rw [iSup_adj] at h1 h2
        obtain ⟨r₁, hr₁⟩ := h1
        obtain ⟨r₂, hr₂⟩ := h2
        have hne_sig : (⟨j₁, r₁⟩ : Σ j : Fin b, Fin (m j)) ≠ ⟨j₂, r₂⟩ :=
          fun hEq ↦ hj_ne (Sigma.mk.inj_iff.mp hEq).1
        exact disjoint_iff_inf_le.mp
          (disjoint_map_emb emb (hQ_edisj j₁ r₁ j₂ r₂ hne_sig)) ⟨hr₁, hr₂⟩
  have hbiSup := HasCycleEdgeDecomp.biSup_disjoint (Finset.univ : Finset (Fin b)) BatchGraph
    (fun _ ↦ 1) hbatches_disj (fun j _ ↦ hbatch_decomp j)
  let Γ_used : SimpleGraph V := ⨆ j : Fin b, ⨆ r : Fin (m j), (Q j r).graph
  have hΓ_used_le : Γ_used ≤ Γ := by
    refine iSup_le fun j ↦ iSup_le fun r ↦ (Q j r).graph_le
  refine ⟨Γ_used, hΓ_used_le, ?_⟩
  have hsum_b : (∑ _j ∈ (Finset.univ : Finset (Fin b)), 1) = b := by simp
  rw [hsum_b] at hbiSup
  refine hbiSup.congr_graph ?_
  ext a c
  simp only [BatchGraph, Γ_used, map_iSup_emb, sup_adj, iSup_adj, Finset.mem_univ, iSup_pos,
    exists_or]

open scoped Classical in
/-- **In-Place Batch Daisy-Chain Routing (`W = V`)**:
Specializes `daisy_chain_batches_to_cycles_emb` to `emb = Function.Embedding.refl V`. -/
theorem daisy_chain_batches_to_cycles {V : Type*} [Fintype V]
    {G Γ : SimpleGraph V} {U : Finset V}
    (hR : IsReservoirRouter Γ U)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    {b : ℕ} {m : Fin b → ℕ}
    (hm_pos : ∀ j, 1 ≤ m j)
    (hm_ub : ∀ j, m j ≤ 2 ^ (Nat.log 2 (Fintype.card V) / 2))
    (hsum_m : ∑ j : Fin b, m j ≤ 2 ^ (3 * Nat.log 2 (Fintype.card V) / 2))
    (P : (j : Fin b) → Fin (m j) → SimplePath G)
    (hbatch_vdisj : ∀ (j : Fin b) (r₁ r₂ : Fin (m j)), r₁ ≠ r₂ →
      ∀ z, z ∈ (P j r₁).walk.support → z ∉ (P j r₂).walk.support)
    (hP_edisj : ∀ (j₁ : Fin b) (r₁ : Fin (m j₁)) (j₂ : Fin b) (r₂ : Fin (m j₂)),
      (⟨j₁, r₁⟩ : Σ j : Fin b, Fin (m j)) ≠ ⟨j₂, r₂⟩ →
      Disjoint (P j₁ r₁).graph (P j₂ r₂).graph)
    (hP_Γ : ∀ j r, Disjoint (P j r).graph Γ)
    (hP_U : ∀ j r, ∀ z ∈ (P j r).walk.support, z ∉ U)
    (hmult : ∀ v : V,
      (∑ j : Fin b,
        ((Finset.univ : Finset (Fin (m j))).filter
          (fun r ↦ v = (P j r).u ∨ v = (P j r).v)).card) ≤
      2 ^ (3 * Nat.log 2 (Fintype.card V) / 4)) :
    ∃ Γ_used : SimpleGraph V,
      Γ_used ≤ Γ ∧
      HasCycleEdgeDecomp ((⨆ j : Fin b, ⨆ r : Fin (m j), (P j r).graph) ⊔ Γ_used) b := by
  let emb := Function.Embedding.refl V
  obtain ⟨Γ_used, hle, hdec⟩ :=
    daisy_chain_batches_to_cycles_emb emb hR hk hm_pos hm_ub hsum_m P
      (fun j r ↦ (P j r).u) (fun j r ↦ (P j r).v)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hbatch_vdisj hP_edisj
      (fun j r ↦ by rw [map_refl_eq]; exact hP_Γ j r)
      (fun j r u hu hsup ↦ hP_U j r u hsup hu)
      hmult
  rw [map_refl_eq] at hdec
  exact ⟨Γ_used, hle, hdec⟩

open scoped Classical in
/-- **Embedded Single-Path-Per-Cycle Routing (`emb : V ↪ W`)**:
Closes `t ≤ 2 ^ (3 * k / 2)` pairwise edge-disjoint paths `P i : SimplePath G` into `t` cycles
using reservoir edges `Γ_used ≤ Γ` (`b = t`, `m _ = 1` specialization). -/
theorem route_paths_to_cycles_emb {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph W} {Γ : SimpleGraph V} {U : Finset V}
    (emb : V ↪ W)
    (hR : IsReservoirRouter Γ U)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    {t : ℕ} (ht : t ≤ 2 ^ (3 * Nat.log 2 (Fintype.card V) / 2))
    (P : Fin t → SimplePath G)
    (endU endV : Fin t → V)
    (hendU : ∀ i, (P i).u = emb (endU i))
    (hendV : ∀ i, (P i).v = emb (endV i))
    (hP_disj : Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph))
    (hP_Γ : ∀ i, Disjoint (P i).graph (Γ.map emb))
    (hP_U : ∀ i, ∀ u ∈ U, emb u ∉ (P i).walk.support)
    (hmult : ∀ v : V,
      ((Finset.univ : Finset (Fin t)).filter (fun i ↦ v = endU i ∨ v = endV i)).card ≤
      2 ^ (3 * Nat.log 2 (Fintype.card V) / 4)) :
    ∃ Γ_used : SimpleGraph V,
      Γ_used ≤ Γ ∧
      HasCycleEdgeDecomp ((⨆ i : Fin t, (P i).graph) ⊔ Γ_used.map emb) t := by
  let m : Fin t → ℕ := fun _ ↦ 1
  have hm_pos : ∀ j : Fin t, 1 ≤ m j := fun _ ↦ le_rfl
  have hm_ub : ∀ j : Fin t, m j ≤ 2 ^ (Nat.log 2 (Fintype.card V) / 2) :=
    fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)
  have hsum_m : ∑ j : Fin t, m j ≤ 2 ^ (3 * Nat.log 2 (Fintype.card V) / 2) := by
    simpa [m] using ht
  have hmult' : ∀ v : V,
      (∑ j : Fin t,
        ((Finset.univ : Finset (Fin (m j))).filter
          (fun _ ↦ v = endU j ∨ v = endV j)).card) ≤
      2 ^ (3 * Nat.log 2 (Fintype.card V) / 4) := by
    intro v
    have hsum_eq :
        (∑ j : Fin t,
          ((Finset.univ : Finset (Fin 1)).filter (fun _ ↦ v = endU j ∨ v = endV j)).card) =
        ((Finset.univ : Finset (Fin t)).filter (fun j ↦ v = endU j ∨ v = endV j)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hv : v = endU j ∨ v = endV j <;> simp [hv]
    exact hsum_eq ▸ hmult v
  obtain ⟨Γ_used, hle, hdec⟩ :=
    daisy_chain_batches_to_cycles_emb emb hR hk hm_pos hm_ub hsum_m
      (fun j _ ↦ P j) (fun j _ ↦ endU j) (fun j _ ↦ endV j)
      (fun j _ ↦ hendU j) (fun j _ ↦ hendV j)
      (fun _ r₁ r₂ hne ↦ False.elim (hne (Subsingleton.elim r₁ r₂)))
      (fun j₁ _ j₂ _ hne ↦ hP_disj (fun hEq ↦ hne (by subst hEq; congr; exact Subsingleton.elim _ _)))
      (fun j _ ↦ hP_Γ j) (fun j _ ↦ hP_U j) hmult'
  refine ⟨Γ_used, hle, hdec.congr_graph ?_⟩
  congr 1
  ext a c
  simp [iSup_adj, m]

open scoped Classical in
/-- **In-Place Single-Path-Per-Cycle Routing (`W = V`)**:
Closes `t ≤ 2 ^ (3 * k / 2)` pairwise edge-disjoint paths `P i : SimplePath G` disjoint from `U`
and `Γ` into `t` cycles using reservoir edges `Γ_used ≤ Γ`. -/
theorem route_paths_to_cycles {V : Type*} [Fintype V]
    {G Γ : SimpleGraph V} {U : Finset V}
    (hR : IsReservoirRouter Γ U)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    {t : ℕ} (ht : t ≤ 2 ^ (3 * Nat.log 2 (Fintype.card V) / 2))
    (P : Fin t → SimplePath G)
    (hP_disj : Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph))
    (hP_Γ : ∀ i, Disjoint (P i).graph Γ)
    (hP_U : ∀ i, ∀ z ∈ (P i).walk.support, z ∉ U)
    (hmult : ∀ v : V,
      ((Finset.univ : Finset (Fin t)).filter (fun i ↦ v = (P i).u ∨ v = (P i).v)).card ≤
      2 ^ (3 * Nat.log 2 (Fintype.card V) / 4)) :
    ∃ Γ_used : SimpleGraph V,
      Γ_used ≤ Γ ∧
      HasCycleEdgeDecomp ((⨆ i : Fin t, (P i).graph) ⊔ Γ_used) t := by
  let emb := Function.Embedding.refl V
  obtain ⟨Γ_used, hle, hdec⟩ :=
    route_paths_to_cycles_emb emb hR hk ht P (fun i ↦ (P i).u) (fun i ↦ (P i).v)
      (fun _ ↦ rfl) (fun _ ↦ rfl) hP_disj
      (fun i ↦ by rw [map_refl_eq]; exact hP_Γ i)
      (fun i u hu hsup ↦ hP_U i u hsup hu)
      hmult
  rw [map_refl_eq] at hdec
  exact ⟨Γ_used, hle, hdec⟩

end Erdos184Proof
