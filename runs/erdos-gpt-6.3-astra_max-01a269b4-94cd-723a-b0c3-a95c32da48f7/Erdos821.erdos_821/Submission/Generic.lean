import Submission.Graph
import Submission.Tau

/-! Rarity of repeated labels and large fibers of slot products. -/
noncomputable section
namespace E821.Band
open Finset
open scoped Classical

variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Within one residue, the quotient plus one indexes distinct harmonic terms. -/
private lemma residue_mass (Y n : ℕ) (hy : 1 ≤ Y) (hmin : ∀ p ∈ b.P, Y ≤ p)
    (hmax : ∀ p ∈ b.P, p < 2^n) (p : b.Pr) (k : ZMod p.val) :
    b.law.r (fun x => if (x.val : ZMod p.val) = k then 1 else 0) ≤
      2 / (Y : ℝ) * (n + 1 : ℝ) := by
  let S := univ.filter fun x : b.Pr => (x.val : ZMod p.val) = k
  let f (x : b.Pr) := x.val / p.val + 1
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy h
    have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have hd : x.val / p.val = y.val / p.val := Nat.add_right_cancel h
    apply Subtype.ext
    exact (Nat.mod_add_div x.val p.val).symm.trans (by rw [he, hd, Nat.mod_add_div])
  have hs : S.image f ⊆ Icc 1 (2^n) := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨Nat.le_add_left _ _, Nat.succ_le_of_lt
      ((Nat.div_le_self _ _).trans_lt (hmax _ x.property))⟩
  simp only [Law.r, mul_ite, mul_one, mul_zero, ← sum_filter]
  calc
    ∑ x ∈ S, b.law.w x ≤ ∑ x ∈ S, 2 / (Y : ℝ) * (f x : ℝ)⁻¹ := by
      refine sum_le_sum fun x _ => ?_
      have hx := b.prpos x
      have hf : 0 < f x := Nat.succ_pos _
      have hm : Y * f x ≤ 2 * x.val := by
        dsimp only [f]
        rw [Nat.mul_add, Nat.mul_one, two_mul]
        exact Nat.add_le_add ((Nat.mul_le_mul_right _ (hmin _ p.property)).trans
          (Nat.mul_div_le _ _)) (hmin _ x.property)
      change (x.val : ℝ)⁻¹ / b.L ≤ _
      refine (div_le_self (by positivity) b.mass).trans ?_
      rw [← div_eq_mul_inv, div_div, ← one_div, div_le_div_iff₀ (by positivity)
        (by positivity), one_mul]
      exact_mod_cast hm
    _ = 2 / (Y : ℝ) * ∑ j ∈ S.image f, (j : ℝ)⁻¹ := by rw [sum_image hi, mul_sum]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        _ ≤ ∑ j ∈ Icc (1 : ℕ) (2^n), (j : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
        _ ≤ 1 + Real.log ((2:ℝ)^n) := by simpa using tau_harm (2^n) 0
        _ ≤ _ := by
          rw [Real.log_pow, add_comm]
          exact add_le_add (mul_le_of_le_one_right (by positivity)
            (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])) le_rfl

/-- Use the difference for ordered distinct products, and the first product itself
for a repeated label (in which case the two sets coincide). -/
private def genDiv (a c : ℕ) := if c < a then a - c else a

private def genPrimes (a c : ℕ) :=
  univ.filter fun p : b.Pr => p.val ∈ (genDiv a c).primeFactors

private lemma genPrimes_card {a c m : ℕ} (ha : 0 < a) (hm : a ≤ 2^m) :
    #(b.genPrimes a c) ≤ m := by
  have hd : 0 < genDiv a c := by unfold genDiv; split <;> omega
  have hd' : genDiv a c ≤ a := by unfold genDiv; split <;> omega
  refine le_trans (b := (genDiv a c).primeFactors.card)
    (card_le_card_of_injOn Subtype.val (fun _ hp => (mem_filter.mp hp).2)
      Subtype.val_injective.injOn) ?_
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  exact (pow_card_le_prod _ (fun p : ℕ => p) 2
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
      ((Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd _)).trans (hd'.trans hm))

private def genCost (a c d : ℕ) (x : b.Pr) : ℝ :=
  ∑ p ∈ b.genPrimes a c, if (x.val : ZMod p.val) = (a : ZMod p.val) * (d : ZMod p.val)⁻¹
    then 1 else 0

private lemma genCost_le (Y n m : ℕ) (hy : 1 ≤ Y) (hmin : ∀ p ∈ b.P, Y ≤ p)
    (hmax : ∀ p ∈ b.P, p < 2^n) {a : ℕ} (ha : 0 < a) (hm : a ≤ 2^m) (c d : ℕ) :
    b.law.r (b.genCost a c d) ≤ (m:ℝ) * (2 / Y * (n + 1 : ℝ)) := by
  unfold genCost
  rw [Law.r_sum]
  refine (sum_le_sum fun p _ => b.residue_mass Y n hy hmin hmax p _).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b.genPrimes_card ha hm)) (by positivity)

private abbrev GenIndex (ι : Type) := ι × Finset ι × Finset ι × Finset ι

/-- Erasing the tested index makes every parameter of the test independent of it. -/
private def genTest (w : GenIndex ι) (s : b.Labels ι) :=
  b.genCost (b.prod (w.2.1.erase w.1) s) (b.prod (w.2.2.1.erase w.1) s)
    (b.prod (w.2.2.2.erase w.1) s) (s w.1)

private lemma genTest_le (Y n : ℕ) (hy : 1 ≤ Y) (hmin : ∀ p ∈ b.P, Y ≤ p)
    (hmax : ∀ p ∈ b.P, p < 2^n) (w : GenIndex ι) :
    (b.labels ι).r (b.genTest w) ≤ ((n * Fintype.card ι : ℕ) : ℝ) * (2 / Y * (n + 1 : ℝ)) := by
  obtain ⟨i,T,U,V⟩ := w
  refine (Law.r_put (fun _ : ι => b.law) {i} (b.genTest (i,T,U,V))).symm.le.trans ?_
  refine le_trans ?_ ((b.labels ι).r_const _).le
  refine (b.labels ι).mono fun s => ?_
  have hm (A : Finset ι) : b.prod A s ≤ 2^(n * Fintype.card ι) := by
    rw [pow_mul]
    exact (prod_le_pow_card A (fun j => (s j).val) (2^n)
      (fun _ _ => (hmax _ (s _).property).le)).trans
        (Nat.pow_le_pow_right (by positivity) (card_le_univ A))
  have he (A : Finset ι) (y : b.Labels ι) :
      b.prod (A.erase i) (Law.put {i} s y) = b.prod (A.erase i) s :=
    b.prod_put (disjoint_singleton_right.mpr (notMem_erase _ _)) s y
  have hi (y : b.Labels ι) : Law.put {i} s y i = y i := by simp [Law.put]
  simp only [genTest, he, hi]
  refine (Links.r_eval b i (b.genCost _ _ _)).le.trans ?_
  exact b.genCost_le Y n _ hy hmin hmax (b.prod_pos _ _) (hm _) _ _

private lemma genCost_hit {a c d : ℕ} (x p : b.Pr) (hp : p.val ∈ (genDiv a c).primeFactors)
    (h : (x.val : ZMod p.val) = (a : ZMod p.val) * (d : ZMod p.val)⁻¹) :
    1 ≤ b.genCost a c d x := by
  have hmem : p ∈ b.genPrimes a c := mem_filter.mpr ⟨mem_univ _, hp⟩
  unfold genCost
  refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> norm_num) hmem)
  rw [if_pos h]

omit [Fintype ι] [DecidableEq ι] in
private lemma gen_factor (s : b.Labels ι) (T : Finset ι) (p : b.Pr) (h : p.val ∣ b.prod T s) :
    ∃ i ∈ T, s i = p := by
  obtain ⟨i, hi, e⟩ := (b.pr p).prime.exists_mem_finset_dvd h
  exact ⟨i, hi, Subtype.ext ((Nat.prime_dvd_prime_iff_eq (b.pr p) (b.pr (s i))).mp e).symm⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma gen_inj (s : b.Labels ι) (hs : Function.Injective s) :
    Function.Injective (fun T => b.prod T s) := by
  have sub (T U : Finset ι) (h : b.prod T s = b.prod U s) : T ⊆ U := by
    intro i hi
    obtain ⟨j, hj, e⟩ := b.gen_factor s U (s i) (h ▸ dvd_prod_of_mem (fun j => (s j).val) hi)
    exact hs e ▸ hj
  exact fun T U e => Subset.antisymm (sub T U e) (sub U T e.symm)

private lemma gen_large_fiber (l : ℕ) (s : b.Labels ι) (hs : Function.Injective s)
    (p : b.Pr) (hp : p ∉ b.active s) (k : ZMod p.val)
    (hk : 4^l < #{T ∈ slots ι l | (b.prod T s : ZMod p.val) = k}) :
    ∃ w : GenIndex ι, 1 ≤ b.genTest w s := by
  let C := (slots ι l).filter fun T => (b.prod T s : ZMod p.val) = k
  have hex : ∃ T ∈ C, ∃ U ∈ C, b.prod U s < b.prod T s := by
    obtain ⟨T,hT,U,hU,hne⟩ := one_lt_card.mp ((one_le_pow₀ (by decide : 1 ≤ (4:ℕ))).trans_lt hk)
    rcases lt_or_gt_of_ne ((b.gen_inj s hs).ne hne) with h | h
    · exact ⟨U,hU,T,hT,h⟩
    · exact ⟨T,hT,U,hU,h⟩
  obtain ⟨T,hT,U,hU,hlt⟩ := hex
  obtain ⟨t, et⟩ := mem_filter.mp hT
  obtain ⟨u, eu⟩ := mem_filter.mp hU
  have hcard : #(T ∪ U).powerset ≤ 4^l := by
    rw [card_powerset, show (4:ℕ)^l = 2^(l+l) by rw [pow_add, ← mul_pow]; rfl]
    exact Nat.pow_le_pow_right (by decide) ((card_union_le _ _).trans
      (by rw [mem_slots.mp t, mem_slots.mp u]))
  obtain ⟨V,hV,hV'⟩ := exists_mem_notMem_of_card_lt_card (hcard.trans_lt hk)
  obtain ⟨i, hi, hout⟩ := not_subset.mp (mt mem_powerset.mpr hV')
  have hit : i ∉ T := fun h => hout (mem_union_left _ h)
  have hiu : i ∉ U := fun h => hout (mem_union_right _ h)
  refine ⟨(i,T,U,V), ?_⟩
  simp only [genTest, erase_eq_of_notMem hit, erase_eq_of_notMem hiu]
  apply b.genCost_hit _ p
  · rw [genDiv, if_pos hlt]
    exact Nat.mem_primeFactors.mpr ⟨b.pr p, (Nat.modEq_iff_dvd' hlt.le).mp
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (eu.trans et.symm)), (Nat.sub_pos_of_lt hlt).ne'⟩
  · let : Fact (Nat.Prime p.val) := ⟨b.pr p⟩
    have hn : (b.prod (V.erase i) s : ZMod p.val) ≠ 0 := by
      intro e
      obtain ⟨j, _, hj⟩ := b.gen_factor s _ p ((ZMod.natCast_eq_zero_iff _ _).mp e)
      exact hp (hj ▸ mem_image_of_mem s (mem_univ j))
    have hv : b.prod V s = (s i).val * b.prod (V.erase i) s :=
      (mul_prod_erase V (fun j => (s j).val) hi).symm
    rw [et, ← (mem_filter.mp hV).2, hv, Nat.cast_mul, mul_inv_cancel_right₀ hn]

private lemma gen_witness (l : ℕ) (s : b.Labels ι) (h : ¬ b.generic l s) :
    ∃ w : GenIndex ι, 1 ≤ b.genTest w s := by
  by_cases hs : Function.Injective s
  · simp only [generic,hs,true_and] at h
    push Not at h
    obtain ⟨p,hp,k,hk⟩ := h
    exact b.gen_large_fiber l s hs p hp k hk
  · unfold Function.Injective at hs
    push Not at hs
    obtain ⟨i,j,e,hij⟩ := hs
    refine ⟨(i,{j},{j},∅), ?_⟩
    simp only [genTest, erase_eq_of_notMem (show i ∉ ({j} : Finset ι) by simpa),
      erase_empty, prod, prod_singleton, prod_empty]
    apply b.genCost_hit _ (s j)
    · simp [genDiv, b.pr]
    · simp [e]

private lemma gen_total (N n Y : ℕ) :
    (N:ℝ) * (2^N * (2^N * 2^N)) * (n * (N:ℝ) * (2 / Y * (n + 1 : ℝ))) ≤
      (2:ℝ)^(10*(N+1)) * (n + 1 : ℝ)^4 / Y := by
  have hN : (N:ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  calc
    _ ≤ (2:ℝ)^N * (2^N * (2^N * 2^N)) * ((n + 1 : ℝ) * 2^N * (2 / Y * (n + 1 : ℝ))) := by
      gcongr; linarith
    _ = (2:ℝ)^(N*5+1) * (n + 1 : ℝ)^2 / Y := by rw [pow_add, pow_mul]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (by decide))
        (by positivity) (by positivity)

/-- A union bound over one distinguished index and three subsets. -/
theorem generic_rare (Y n l : ℕ) (hy : 1 ≤ Y) (hmin : ∀ p ∈ b.P, Y ≤ p)
    (hmax : ∀ p ∈ b.P, p < 2^n) :
    (b.labels ι).r (fun s => if b.generic l s then 0 else 1) ≤
      (2:ℝ)^(10*(Fintype.card ι+1)) * ((n:ℝ)+1)^4 / Y := by
  refine ((b.labels ι).mono (g := fun s => ∑ w : GenIndex ι, b.genTest w s) ?_).trans ?_
  · intro s
    have hn (w : GenIndex ι) : 0 ≤ b.genTest w s := by
      unfold genTest genCost
      exact sum_nonneg fun _ _ => by split <;> norm_num
    split
    · exact sum_nonneg fun w _ => hn w
    · rename_i h
      obtain ⟨w, hw⟩ := b.gen_witness l s h
      exact hw.trans (single_le_sum (fun v _ => hn v) (mem_univ w))
  · rw [Law.r_sum]
    refine (sum_le_sum fun w _ => b.genTest_le Y n hy hmin hmax w).trans ?_
    simp only [sum_const, nsmul_eq_mul, card_univ, GenIndex, Fintype.card_prod, Fintype.card_finset]
    push_cast
    exact gen_total _ _ _

end E821.Band
