import Submission.Proof.Work.GoodSample13

/-! # Normalized weighted polar flags

Use the same incidence exponent at a fixed multiple of the nominal scale.
Both shores may carry unrelated normalized fiber multiplicities.
-/
namespace Erdos1083.WeightPrice13
open Finset PolarClaims5 GoodSample13

section Sites
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {Cn : ℕ → Space V → Prop} {P e R C N : ℕ} {X : Finset (Space V)}

theorem of_counts (H : ℕ) (hH : 0 < H) (w : Space V → ℕ)
    (hw : ∀ i ∈ X, w i ≤ H) (hmem : ∀ U ∈ X, Cn e U)
    (heq : ∀ J, Cn e J → (inside X J).card ≤ 1) (hraw : X.card ≤ R^N)
    (hsz : ∑ i ∈ X, w i ≤ H * C * R^(P-e))
    (hcap : ∀ l, e < l → l < P → ∀ J, Cn l J → ∑ i ∈ inside X J, w i ≤ H * C * R^(l-e)) :
    WeightedGood Cn P e R C N X (fun i => (w i : ℝ)/H) := by
  have hpos : 0 < (H:ℝ) := by exact_mod_cast hH
  have cast_le {t : Finset (Space V)} {k : ℕ} (h : ∑ i ∈ t, w i ≤ H*C*R^k) :
      (∑ i ∈ t, (w i:ℝ)/H) ≤ (C:ℝ)*R^k := by
    rw [← sum_div, div_le_iff₀ hpos]
    have hh : (∑ i ∈ t, (w i:ℝ)) ≤ (H:ℝ)*C*R^k := by exact_mod_cast h
    linarith
  exact ⟨fun i hi => ⟨by positivity,(div_le_one hpos).mpr (by exact_mod_cast hw i hi)⟩,
    hmem,heq,hraw,cast_le hsz,fun l a b J h => cast_le (hcap l a b J h)⟩

open Classical in
theorem of_good (h : Good Cn P e R X) : WeightedGood Cn P e R 1 (P-e) X (fun _ => 1) where
  prob _ _ := by constructor <;> norm_num
  mem_carrier := h.mem_carrier
  eq_cap J hJ := by
    by_cases he : e < P
    · simpa using h.cap e le_rfl he J hJ
    · have hs := h.size
      simp only [Nat.sub_eq_zero_of_le (le_of_not_gt he),pow_zero] at hs
      exact (card_le_card (filter_subset _ _)).trans hs
  raw_size := h.size
  weighted_size := by simpa using (show (X.card:ℝ) ≤ (R:ℝ)^(P-e) by exact_mod_cast h.size)
  weighted_cap l a b J hJ := by
    simpa using (show ((inside X J).card:ℝ) ≤ (R:ℝ)^(l-e) by exact_mod_cast h.cap l a.le b J hJ)

end Sites

section Two
variable {α β : Type*}
/-- A weighted rectangular sum, with arbitrary edge scores. -/
noncomputable def amount (X : Finset α) (Y : Finset β) (p : α → ℝ) (q : β → ℝ)
    (v : α → β → ℝ) : ℝ := ∑ x ∈ X, p x * ∑ y ∈ Y, q y * v x y

theorem amount_swap (X : Finset α) (Y : Finset β) (p : α → ℝ) (q : β → ℝ) (v : α → β → ℝ) :
    amount X Y p q v = amount Y X q p (fun y x => v x y) := by
  unfold amount; simp_rw [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

theorem two_samples {Cn : ℕ → Space V → Prop} {Co : ℕ → Space W → Prop} {P B e f R C N D M : ℕ}
    (hR : 1≤R) (he : e<P) (hf : f<B) {X : Finset (Space V)} {Y : Finset (Space W)}
    {p : Space V → ℝ} {q : Space W → ℝ} (hX : WeightedGood Cn P e R C N X p)
    (hY : WeightedGood Co B f R D M Y q) (v : Space V → Space W → ℝ) (hv : ∀ x y, 0≤v x y) :
    ∃ S ⊆ X, ∃ T ⊆ Y, Good Cn P e (radiusFactor C N (Module.finrank ℝ V)*R) S ∧
      Good Co B f (radiusFactor D M (Module.finrank ℝ W)*R) T ∧
      amount X Y p q v ≤ 4 * amount S T (fun _ => 1) (fun _ => 1) v := by
  let cost (x : Space V) := ∑ y ∈ Y, q y*v x y
  obtain ⟨S,hSX,hS,_,hs⟩ := select_good hR he hX cost (fun x _ => sum_nonneg fun y hy =>
    mul_nonneg (hY.prob y hy).1 (hv x y))
  let cost' (y : Space W) := ∑ x ∈ S, v x y
  obtain ⟨T,hTY,hT,_,ht⟩ := select_good hR hf hY cost' (fun y _ => sum_nonneg fun x _ => hv x y)
  refine ⟨S,hSX,T,hTY,hS,hT,?_⟩
  change amount X Y p q v / 2 ≤ _ at hs
  have hswap : ∑ i ∈ S, cost i = ∑ y ∈ Y, q y * cost' y := by
    simpa [amount, cost, cost'] using amount_swap S Y (fun _ => 1) q v
  have heq : ∑ y ∈ T, cost' y = amount S T (fun _ => 1) (fun _ => 1) v := by
    rw [amount_swap]; simp [amount, cost']
  rw [hswap] at hs; rw [heq] at ht; linarith

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
open Classical in
theorem amount_flags (Rel : Space V → Space W → Prop) (X : Finset (Space V)) (Y : Finset (Space W)) :
    amount X Y (fun _ => 1) (fun _ => 1) (fun x y => if Rel x y then 1 else 0) = (flags Rel X Y).card := by
  classical
  simp [-sum_boole, amount, flags, card_filter, sum_product]

end Two

private theorem good_up {V : Type*} [AddCommGroup V] [Module ℝ V] {Cn : ℕ → Space V → Prop}
    {P e R r : ℕ} {X : Finset (Space V)} (h : Good Cn P e R X) (hr : R≤r) : Good Cn P e r X :=
  ⟨h.mem_carrier, h.size.trans (Nat.pow_le_pow_left hr _), fun l a b J hJ =>
    (h.cap l a b J hJ).trans (Nat.pow_le_pow_left hr _)⟩

private theorem admissible_mono {V : Type*} [AddCommGroup V] [Module ℝ V] {m : Mode} {P B : ℕ}
    {Q : QuadraticForm ℝ V} {X S : Finset (Space (Dual V))} (h : Admissible m P B Q X) (hs : S⊆X) :
    Admissible m P B Q S := by
  cases m
  · exact ⟨h.1, h.2.imp_right (fun ht U hU => ht U (hs hU))⟩
  · exact ⟨h.1, h.2.1, fun U hU => h.2.2 U (hs hU)⟩

open Classical in
/-- An unweighted compressed terminal theorem implies its normalized weighted
version with the SAME exponent and uniform constant. No changes of mode,
ambient form, or multiplicity assumptions on the opposite color. -/
theorem weighted_term {Cn : CanonicalSystem} {m : Mode} {P B e f : ℕ} {ε : ℝ}
    (he : e<P) (hf : f<B) (h : TermClaim Cn m P B e f ε) (C N D M : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), Module.finrank ℝ V = P+B+1 → ∀ (R : ℕ), 1≤R →
      ∀ (X : Finset (Space (Dual V))) (Y : Finset (Space V)) (p : Space (Dual V) → ℝ) (q : Space V → ℝ),
        WeightedGood LinearCarrier P e R C N X p → WeightedGood (Cn (QuadraticMap.associated Q)) B f R D M Y q →
        Admissible m P B Q X →
        amount X Y p q (fun x y => if Annihilates x y then 1 else 0) ≤ K * price (P-e) (B-f) R ε := by
  classical
  obtain ⟨K,hK,H⟩ := h
  let u := radiusFactor C N (P+B+1) ⊔ radiusFactor D M (P+B+1)
  have hu : 0<u := (radiusFactor_pos _ _ _).trans_le (le_sup_left : radiusFactor C N (P+B+1)≤u)
  let a := P-e; let b := B-f
  let exp := (((a+b-1:ℕ):ℝ)+ε)
  refine ⟨4*K*(u:ℝ)^exp,by positivity,?_⟩
  intro V _ _ _ Q hdim R hR X Y p q hX hY hA
  let v : Space (Dual V) → Space V → ℝ := fun x y => if Annihilates x y then 1 else 0
  obtain ⟨S,hS,T,_,hGS,hGT,hcost⟩ := two_samples hR he hf hX hY v (fun x y => by dsimp [v]; split <;> positivity)
  have hdual : Module.finrank ℝ (Dual V) = P+B+1 := by simpa [Dual] using hdim
  rw [hdual] at hGS; rw [hdim] at hGT
  have hv := H V Q hdim (u*R) (Nat.mul_pos hu hR) S T
    (good_up hGS (Nat.mul_le_mul_right R le_sup_left)) (good_up hGT (Nat.mul_le_mul_right R le_sup_right))
    (admissible_mono hA hS)
  rw [amount_flags] at hcost
  change _ ≤ K * (((u*R : ℕ):ℝ)^exp) at hv
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at hv
  change _ ≤ 4*K*(u:ℝ)^exp * (R:ℝ)^exp
  nlinarith only [hv,hcost]

end Erdos1083.WeightPrice13
