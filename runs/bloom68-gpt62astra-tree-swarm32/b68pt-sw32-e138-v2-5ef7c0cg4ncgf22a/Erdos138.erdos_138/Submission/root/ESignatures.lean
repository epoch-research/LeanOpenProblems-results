import FormalConjecturesUtil
import Submission.ECommon

/-! # Uniform prime selection on carry signatures -/

namespace E138

open Finset
open scoped Classical

theorem count_restrict_assignment {α β : Type*} [Fintype α] [Fintype β]
    (s : Finset α) (u : Finset β) :
    (univ.filter (fun f : α → β => ∀ i ∈ s, f i ∈ u)).card * (Fintype.card β) ^ s.card =
      u.card ^ s.card * Fintype.card (α → β) := by
  classical
  let F (i : α) : Finset β := if i ∈ s then u else univ
  have hpi : univ.filter (fun f : α → β => ∀ i ∈ s, f i ∈ u) = Fintype.piFinset F := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i; by_cases h : i ∈ s <;> simp_all [F]
    · intro hf i hi; simpa [F, hi] using hf i
  have h1 : ∏ i ∈ s, (F i).card = u.card ^ s.card := by
    apply Eq.trans (prod_congr rfl fun i hi => show (F i).card = u.card by simp [F, hi])
    simp
  have h2 : ∏ i ∈ sᶜ, (F i).card = Fintype.card β ^ sᶜ.card := by
    apply Eq.trans (prod_congr rfl fun i hi => show (F i).card = Fintype.card β by
      simp [F, Finset.mem_compl.mp hi])
    simp
  rw [hpi, Fintype.card_piFinset, ← Finset.prod_mul_prod_compl s, h1, h2,
      mul_assoc, ← pow_add, Nat.add_comm, Finset.card_add_card_compl, Fintype.card_fun]

theorem exists_uniform_assignment {σ α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (sigs : Finset σ) (used : σ → Finset α) (exceptional : σ → Finset β) (k j H : ℕ)
    (hused : ∀ s ∈ sigs, (used s).card ≤ k)
    (hexc : ∀ s ∈ sigs, (exceptional s).card ≤ H)
    (htotal : sigs.card * (k ^ j * H ^ j) < Fintype.card β ^ j) :
    ∃ f : α → β, ∀ s ∈ sigs, ((used s).filter (fun l => f l ∈ exceptional s)).card < j := by
  classical
  let E (s : σ) := univ.filter fun f : α → β =>
    j ≤ ((used s).filter (fun l => f l ∈ exceptional s)).card
  have hcount (s : σ) (hs : s ∈ sigs) : (E s).card * Fintype.card β ^ j ≤
      (k ^ j * H ^ j) * Fintype.card (α → β) := by
    let W (u : Finset α) := univ.filter (fun f : α → β => ∀ i ∈ u, f i ∈ exceptional s)
    have hcover : E s ⊆ ((used s).powersetCard j).biUnion W := by
      intro f hf
      obtain ⟨u, hu, huc⟩ := exists_subset_card_eq (mem_filter.mp hf).2
      apply mem_biUnion.mpr
      refine ⟨u, mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _), huc⟩, ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, fun l hl => (mem_filter.mp (hu hl)).2⟩
    calc
      (E s).card * _ ≤ (((used s).powersetCard j).biUnion W).card * _ := by
        exact Nat.mul_le_mul_right _ (card_le_card hcover)
      _ ≤ (∑ u ∈ (used s).powersetCard j, (W u).card) * _ := by
        gcongr; exact card_biUnion_le
      _ = ∑ u ∈ (used s).powersetCard j, (W u).card * Fintype.card β ^ j := sum_mul _ _ _
      _ ≤ ∑ _u ∈ (used s).powersetCard j, H ^ j * Fintype.card (α → β) := by
        apply sum_le_sum
        intro u hu
        have heq := (mem_powersetCard.mp hu).2
        simpa only [heq, W] using (count_restrict_assignment u (exceptional s)).le.trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hexc s hs) u.card))
      _ = ((used s).card.choose j) * (H ^ j * Fintype.card (α → β)) := by simp
      _ ≤ (k ^ j * H ^ j) * Fintype.card (α → β) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hused s hs) _))
  have hlt : (sigs.biUnion E).card < Fintype.card (α → β) := by
    have hn : 0 < Fintype.card (α → β) := Fintype.card_pos
    by_contra! hrev
    have h1 : (sigs.biUnion E).card * Fintype.card β ^ j ≤
          (sigs.card * (k ^ j * H ^ j)) * Fintype.card (α → β) := calc
      _ ≤ (∑ s ∈ sigs, (E s).card) * _ := Nat.mul_le_mul_right _ card_biUnion_le
      _ = _ := sum_mul _ _ _
      _ ≤ ∑ _s ∈ sigs, (k ^ j * H ^ j) * Fintype.card (α → β) := sum_le_sum hcount
      _ = _ := by simp [mul_assoc]
    have h2 : (sigs.card * (k ^ j * H ^ j)) * Fintype.card (α → β) <
        Fintype.card β ^ j * Fintype.card (α → β) := Nat.mul_lt_mul_of_pos_right htotal hn
    have h3 := (Nat.mul_le_mul_right (Fintype.card β^j) hrev).trans h1
    exact (not_lt_of_ge h3) (by simpa only [mul_comm (Fintype.card β ^ j)] using h2)
  have hex : ∃ f, f ∉ sigs.biUnion E := by
    by_contra! h
    have h4 : sigs.biUnion E = univ := eq_univ_of_forall h
    simp [h4] at hlt
  obtain ⟨f,hf⟩ := hex
  refine ⟨f, fun s hs => lt_of_not_ge fun h => hf ?_⟩
  exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _,h⟩⟩

private theorem card_pool_divisors_le_log {A U : ℕ} (ha : 0 < A) (hU : A ≤ U)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (P.filter (fun p => p ∣ A)).card ≤ Nat.log 2 U := by
  have hsub : (P.filter (fun p => p ∣ A)) ⊆ A.primeFactors := by
    intro p hmem
    obtain ⟨h1,h2⟩ := mem_filter.mp hmem
    exact (hp _ h1).mem_primeFactors h2 ha.ne'
  refine (card_le_card hsub).trans <| Nat.le_log_of_pow_le (by decide : 1 < 2) ?_
  calc 2 ^ A.primeFactors.card = ∏ _p ∈ A.primeFactors, (2 : ℕ) := by simp
       _ ≤ ∏ p ∈ A.primeFactors, p := by
         exact Finset.prod_le_prod' (fun p h => (Nat.prime_of_mem_primeFactors h).two_le)
       _ ≤ A := Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd _)
       _ ≤ U := hU

theorem signature_prime_assignment {Y : Type*} [Fintype Y] [DecidableEq Y] {k R H : ℕ}
    (S : Finset ((Fin k → Y) × ℕ)) (P : Finset ℕ)
    (hP : P.Nonempty) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hA : ∀ s ∈ S, 0 < s.2 ∧ s.2 ≤ R)
    (hbudget : let j := k/(10*H)+1
               S.card * (k ^ j * (Nat.log 2 R) ^ j) < P.card ^ j) :
    ∃ p : Y → ℕ, (∀ y, p y ∈ P) ∧ ∀ s ∈ S, (∀ y, (fiber s.1 y).card < H) →
      10 * (univ.filter (fun i : Fin k => p (s.1 i) ∣ s.2)).card ≤ k := by
  classical
  let j := k / (10*H) + 1
  let _ : Nonempty ↥P := ⟨hP.choose,hP.choose_spec⟩
  let used (s : (Fin k → Y) × ℕ) := univ.image s.1
  let exc (s : (Fin k → Y) × ℕ) := univ.filter (fun p : P => p.val ∣ s.2)
  have hused (s : (Fin k → Y) × ℕ) (_ : s ∈ S) : (used s).card ≤ k := by
    simpa [used] using (card_image_le (s := (univ : Finset (Fin k))) (f := s.1))
  have hexc (s : (Fin k → Y) × ℕ) (hs : s ∈ S) : (exc s).card ≤ Nat.log 2 R := by
    refine le_trans (card_le_card_of_injOn (s := exc s) (t := P.filter (fun p => p ∣ s.2))
      Subtype.val ?_ Subtype.val_injective.injOn) (card_pool_divisors_le_log (hA _ hs).1 (hA _ hs).2 P hprime)
    intro p hp
    exact mem_filter.mpr ⟨p.property, (mem_filter.mp hp).2⟩
  obtain ⟨f,hf⟩ := exists_uniform_assignment S used exc k j (Nat.log 2 R) hused hexc
    (by simpa only [Fintype.card_coe] using hbudget)
  refine ⟨fun y => (f y).val, fun y => (f y).property, ?_⟩
  intro s hs hH
  let T := univ.filter fun i : Fin k => (f (s.1 i)).val ∣ s.2
  change 10*T.card ≤ k
  have hS : T.image s.1 ⊆ (used s).filter (fun l => f l ∈ exc s) := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩, mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩⟩
  have hcard : (T.image s.1).card ≤ k / (10*H) := by
    have hh : ((used s).filter (fun l => f l ∈ exc s)).card < k / (10*H) + 1 := by
      convert hf s hs using 2
      ext; simp
    have hu := (card_le_card hS).trans_lt hh
    omega
  have hmult : T.card ≤ H * (T.image s.1).card := by
    refine card_le_mul_card_image T H fun y _ => (card_le_card ?_).trans (hH y).le
    intro i hi
    exact (mem_fiber _ _ _).mpr (mem_filter.mp hi).2
  calc
    10 * T.card ≤ 10*(H*(k/(10*H))) := Nat.mul_le_mul_left _ (hmult.trans (Nat.mul_le_mul_left _ hcard))
    _ = (10*H)*(k/(10*H)) := (Nat.mul_assoc ..).symm
    _ ≤ k := Nat.mul_div_le _ _

theorem exists_prime_pool (K k : ℕ) (hk : 10 * (K + 3) ≤ k) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ k < p ∧ p ≤ k ^ (K + 3)) ∧ k ^ K ≤ S.card := by
  let n := k ^ (K + 3)
  have hx1 : 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hx2 : 1 < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hR : 1 ≤ ((K + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 3)
  have hxR : 10 * ((K + 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hu : 1 ≤ (k : ℝ)^K := one_le_pow₀ hx1
  have hn : 1 < (n : ℝ) := by
    change 1 < ((k ^ (K + 3) : ℕ) : ℝ)
    rw [Nat.cast_pow]
    exact one_lt_pow₀ hx2 (by omega)
  have hlog : Real.log (n : ℝ) ≤ (K + 3 : ℕ) * (k : ℝ) := by
    change Real.log ((k ^ (K + 3) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow, Real.log_pow]
    gcongr
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < k)]
  have hlog' : Real.log ((n : ℝ) + 1) ≤ 1 + ((K + 3 : ℕ) : ℝ) * k := by
    calc
      _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log n := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have hcoeff : (k : ℝ)^K + k + 2 ≤ 4 * ((k : ℝ)^K * k) := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 (show 0 ≤ (k : ℝ)^K by positivity),
      mul_le_mul_of_nonneg_right hu (zero_le_one.trans hx1)]
  have hmain : ((k : ℝ)^K + k + 1) * Real.log n ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
    have hc := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ ((K+3 : ℕ):ℝ)*k by positivity)
    have hsmall := mul_le_mul_of_nonneg_right hxR (show 0 ≤ (k : ℝ)^K * (k:ℝ)^2 by positivity)
    have hnEq : (n : ℝ) = (k:ℝ)^K * (k:ℝ)^3 := by simp [n, pow_add]
    have hHALF : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hm := mul_le_mul_of_nonneg_left hHALF (show 0 ≤ (n:ℝ) by positivity)
    rw [hnEq] at hm
    have hu1 := mul_le_mul_of_nonneg_right hu (show 0 ≤ (k:ℝ)^2 by positivity)
    have hxSq : 1 ≤ (k:ℝ)^2 := one_le_pow₀ hx1
    calc
      _ ≤ ((k:ℝ)^K + k + 1) * ((K+3:ℕ)* (k:ℝ)) := by gcongr
      _ ≤ (n:ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by nlinarith [mul_le_mul_of_nonneg_left hu1 (show 0 ≤ ((K+3:ℕ):ℝ) by positivity)]
  have hpi : k ^ K + k + 1 ≤ n.primeCounting := by
    have hlt := (le_div_iff₀ (Real.log_pos hn)).mpr hmain |>.trans (Chebyshev.pi_ge n)
    exact_mod_cast hlt
  refine ⟨n.primesLE \ k.primesLE, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_sdiff, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, lt_of_not_ge (fun h => hp.2 ⟨h,hp.1.2⟩),hp.1.1⟩
  · have hcard : k.primesLE.card ≤ k + 1 := by
      have hs : k.primesLE ⊆ Finset.range (k+1) := fun p hp => Finset.mem_range.mpr (by
        have := Nat.le_of_mem_primesLE hp; omega)
      simpa using Finset.card_le_card hs
    have h : k ^ K ≤ n.primesLE.card - k.primesLE.card := by rw [Nat.primesLE_card_eq_primeCounting]; omega
    exact h.trans (Finset.le_card_sdiff _ _)

noncomputable def sigShort {Y : Type*} {k : ℕ} (p : Y → ℕ)
    (w : Fin k → Y) (A T : ℕ) : Finset (Fin k) :=
  univ.filter fun i => ¬ p (w i) ∣ A ∧ (fiber w (w i)).card < T


private lemma expQuarter_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 + Real.exp (-(x/4)) ≤ 2 * Real.exp (-(x/10)) := by
  have h1 : Real.exp (-(x/4)) ≤ 1 / (1 + x/4) := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    linarith [Real.add_one_le_exp (x/4)]
  have h2 : 1 / (1+x/4) ≤ 1-x/5 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
  linarith [Real.add_one_le_exp (-(x/10))]

/-- Weighted fair lower-tail estimate. Weights are normalized by their maximum.
The tail bound is useful whenever `u` is less than `0.4` of the total weight. -/
lemma card_fair_weighted_low {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1) (b : Bool) (u : ℝ) :
    (((Finset.univ : Finset (ι → Bool)).filter
      (fun f => (∑ i, if f i = b then w i else 0) ≤ u)).card : ℝ) ≤
    2 ^ Fintype.card ι * Real.exp (u/4 - (∑ i, w i)/10) := by
  classical
  let X := (Finset.univ : Finset (ι → Bool))
  let v (f : ι → Bool) (i : ι) := if f i = b then w i else 0
  let E := X.filter fun f => (∑ i, v f i) ≤ u
  change (E.card : ℝ) ≤ _
  calc
    (E.card : ℝ) = ∑ f ∈ E, (1:ℝ) := by simp
    _ ≤ ∑ f ∈ E, Real.exp (u/4 - (∑ i, v f i)/4) := by
        apply sum_le_sum; intro f hf
        exact Real.one_le_exp (by have h := (mem_filter.mp hf).2; linarith)
    _ ≤ ∑ f ∈ X, Real.exp (u/4 - (∑ i, v f i)/4) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
    _ = Real.exp (u/4) * ∑ f ∈ X, ∏ i, Real.exp (-(v f i/4)) := by
        simp only [mul_sum, ← Real.exp_sum, ← Real.exp_add, sum_neg_distrib, ← sum_div, sub_eq_add_neg]
    _ = Real.exp (u/4) * ∏ i, (1 + Real.exp (-(w i / 4))) := by
        congr 1; change (∑ f : ι → Bool, ∏ i, (fun i (c : Bool) => Real.exp (-((if c = b then w i else 0)/4))) i (f i)) = _
        rw [← Fintype.prod_sum (fun i (c : Bool) => Real.exp (-((if c = b then w i else 0)/4)))]
        apply prod_congr rfl; intro i _
        cases b <;> simp [add_comm]
    _ ≤ Real.exp (u/4) * ∏ i, (2 * Real.exp (-(w i / 10))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact prod_le_prod (fun _ _ => by positivity) (fun i _ => expQuarter_bound (w0 i) (w1 i))
    _ = _ := by
        rw [prod_mul_distrib]
        simp only [prod_const, card_univ, ← Real.exp_sum, sum_neg_distrib, ← sum_div]
        rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]

/-- Simultaneous lower bounds for the mass of each color for every signature. -/
theorem exists_fair_signatures {ι τ : Type*} [Fintype ι] [Fintype τ]
    (w : τ → ι → ℝ) (w0 : ∀ j i, 0 ≤ w j i) (w1 : ∀ j i, w j i ≤ 1)
    {d u : ℝ} (dw : ∀ j, d ≤ ∑ i, w j i)
    (henough : (Fintype.card τ : ℝ) * 2 * Real.exp (u / 4 - d / 10) < 1) :
    ∃ f : ι → Bool, ∀ j (b : Bool), u < ∑ i, if f i = b then w j i else 0 := by
  classical
  by_contra! h
  let X := (Finset.univ : Finset (ι → Bool))
  let E (p : τ × Bool) := X.filter (fun f => (∑ i, if f i = p.2 then w p.1 i else 0) ≤ u)
  have hsub : X ⊆ univ.biUnion E := by
    intro f hf
    obtain ⟨j,b,hjb⟩ := h f
    exact mem_biUnion.mpr ⟨(j,b), mem_univ _, mem_filter.mpr ⟨hf,hjb⟩⟩
  let M : ℝ := 2 ^ Fintype.card ι
  have he (p : τ × Bool) : ((E p).card : ℝ) ≤ M * Real.exp (u/4 - d/10) := by
    refine (card_fair_weighted_low _ (w0 p.1) (w1 p.1) p.2 u).trans ?_
    dsimp [M]
    gcongr
    exact dw _
  have hcount := (card_le_card hsub).trans card_biUnion_le
  have hcast : (X.card : ℝ) ≤ ∑ j : τ × Bool, ((E j).card : ℝ) := by exact_mod_cast hcount
  have hsum := hcast.trans <| sum_le_sum (fun (i : τ × Bool) _ => he i)
  have hx : (X.card : ℝ) = M := by simp [X,M]
  rw [hx] at hsum
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat] at hsum
  have hM : 0 < M := by dsimp [M]; positivity
  nlinarith [mul_lt_mul_of_pos_right henough hM]


theorem signature_fair_assignment {Y : Type*} [Fintype Y] [DecidableEq Y] {k T : ℕ}
    (S : Finset ((Fin k → Y) × ℕ)) (p : Y → ℕ) (hT : 0 < T)
    (hbudget : 2 * (S.card : ℝ) * Real.exp (-(k : ℝ) / (32*T)) < 1) :
    ∃ g : Y → Bool, ∀ s ∈ S, 8*k ≤ 10*(sigShort p s.1 s.2 T).card →
      ∀ b : Bool, k ≤ 8*((sigShort p s.1 s.2 T).filter (fun i => g (s.1 i) = b)).card := by
  classical
  let ch (s : (Fin k → Y) × ℕ) := sigShort p s.1 s.2 T
  let elig := S.filter fun s => 8*k ≤ 10*(ch s).card
  let n (s : elig) (y : Y) := ((ch s.val).filter (fun i => s.val.1 i = y)).card
  let w (s : elig) (y : Y) := (n s y : ℝ) / (T : ℝ)
  have hpos : (0:ℝ) < T := by exact_mod_cast hT
  have h0 (s : elig) (y : Y) : 0 ≤ w s y := by dsimp [w]; positivity
  have h1 (s : elig) (y : Y) : w s y ≤ 1 := by
    have hcount : n s y ≤ T := by
      by_cases hm : ∃ i ∈ ch s.val, s.val.1 i = y
      · obtain ⟨i,hi,rfl⟩ := hm
        have hfi : (fiber s.val.1 (s.val.1 i)).card < T := (mem_filter.mp hi).2.2
        refine (card_le_card ?_).trans hfi.le
        intro j hj
        exact (mem_fiber _ _ _).2 (mem_filter.mp hj).2
      · simp only [not_exists] at hm
        have hnull : ((ch s.val).filter fun i => s.val.1 i = y) = ∅ :=
          filter_eq_empty_iff.mpr (fun {i} hi hx => hm i ⟨hi, hx⟩)
        simp [n, hnull]
    dsimp [w]
    apply (div_le_one hpos).mpr
    exact_mod_cast hcount
  have hsum(s : elig) : ∑ y, n s y = (ch s.val).card := by
    simpa only [n, mem_univ, filter_true_of_mem (fun _ _ => trivial)] using
      sum_card_fiberwise_eq_card_filter (ch s.val) (univ : Finset Y) s.val.1
  have hmass(s : elig) : 4*(k:ℝ)/(5*(T:ℝ)) ≤ ∑ y, w s y := by
    have hu := (mem_filter.mp s.property).2
    have hu' : 8*(k:ℝ) ≤ 10*((ch s.val).card:ℝ) := by exact_mod_cast hu
    rw [show (∑ y, w s y) = ((ch s.val).card : ℝ)/(T:ℝ) by
      dsimp [w]; rw [← sum_div, ← Nat.cast_sum, hsum]]
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<5*T) hpos).mpr
    nlinarith [mul_le_mul_of_nonneg_right hu' hpos.le]
  have hbudget' : (Fintype.card elig : ℝ)*2*Real.exp (((k:ℝ)/(8*T))/4-(4*k/(5*T))/10) < 1 := by
    have he : (((k:ℝ)/(8*T))/4-(4*k/(5*T))/10) ≤ -(k:ℝ)/(32*T) := by
      field_simp
      nlinarith [hpos, show 0 ≤ (k:ℝ) by positivity]
    have hcard : (Fintype.card elig : ℝ) ≤ S.card := by exact_mod_cast (show Fintype.card elig ≤ S.card by
      simpa only [Fintype.card_coe] using card_filter_le _ _)
    apply lt_of_le_of_lt _ hbudget
    rw [mul_comm (2:ℝ) (S.card:ℝ)]
    gcongr
  obtain ⟨g,hg⟩ := exists_fair_signatures w h0 h1 hmass hbudget'
  refine ⟨g, fun s hs hm b => ?_⟩
  let e : elig := ⟨s,mem_filter.mpr ⟨hs,hm⟩⟩
  have hb := hg e b
  have hsumb : (∑ y, if g y = b then w e y else 0) =
      ((ch s).filter (fun i => g (s.1 i) = b)).card/(T:ℝ) := by
    rw [← sum_filter]
    simp only [w, ← sum_div, ← Nat.cast_sum]
    congr 2
    have h := sum_card_fiberwise_eq_card_filter (ch s) (univ.filter fun y => g y = b) s.1
    simpa only [n,e,mem_filter,mem_univ,true_and] using h
  rw [hsumb] at hb
  have hi := (div_lt_div_iff₀ (by positivity : (0:ℝ)<8*T) hpos).mp hb
  have hu : (k:ℝ) < 8*((ch s).filter (fun i => g (s.1 i) = b)).card := by
    apply (mul_lt_mul_iff_left₀ hpos).mp
    linarith
  exact_mod_cast hu.le

/-- Simultaneously choose the modulus and the base bit for every first-coordinate label. -/
theorem select_signature_tables {Y : Type*} [Fintype Y] [DecidableEq Y] {k R H T : ℕ}
    (S : Finset ((Fin k → Y) × ℕ)) (P : Finset ℕ)
    (hP : P.Nonempty) (hprime : ∀ q ∈ P, Nat.Prime q) (hT : 0 < T)
    (hA : ∀ s ∈ S, 0 < s.2 ∧ s.2 ≤ R)
    (hprimeBudget : let j := k/(10*H)+1
                    S.card * (k ^ j * (Nat.log 2 R) ^ j) < P.card ^ j)
    (hfairBudget : 2 * (S.card : ℝ) * Real.exp (-(k : ℝ) / (32*T)) < 1) :
    ∃ (p : Y → ℕ) (g : Y → Bool), (∀ y, p y ∈ P) ∧ ∀ s ∈ S, (∀ y, (fiber s.1 y).card < H) →
      10 * (univ.filter (fun i : Fin k => p (s.1 i) ∣ s.2)).card ≤ k ∧
      (8*k ≤ 10*(sigShort p s.1 s.2 T).card → ∀ b : Bool,
       k ≤ 8*((sigShort p s.1 s.2 T).filter (fun i => g (s.1 i) = b)).card) := by
  obtain ⟨p, hp, hs⟩ := signature_prime_assignment S P hP hprime hA hprimeBudget
  obtain ⟨g,hg⟩ := signature_fair_assignment S p hT hfairBudget
  exact ⟨p,g,hp,fun s h hmax => ⟨hs s h hmax,hg s h⟩⟩

end E138
