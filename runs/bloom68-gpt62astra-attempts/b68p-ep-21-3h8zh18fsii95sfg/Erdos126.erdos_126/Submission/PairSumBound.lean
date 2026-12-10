import Mathlib

/-!
# Prime support of restricted pair sums

`prime_count_bound` proves that a set of naturals whose off-diagonal pair sums are
supported on `k` primes has at most `6 * (k + 2)^5` elements.

* Write `weight p n` for `v_p(n) log p`. On a subset `B` with elements at most `H`,
  the surplus of the weight of sums over that of differences is at most
  `B.card * log (2H)` at each prime: modulo each prime power, the sum collisions
  are at most the difference collisions plus the missing diagonal. Moreover the
  total surplus over the supporting primes is nonnegative.
* Take `T = 4 * (k + 2)^3` and `τ = k * log (2H) / T`. For each anchor `x` and
  prime `p`, at most `T` neighbors `y` have `weight p (x+y) > weight p (2*x) + τ`.
  Indeed, in a cluster of `T+1` such neighbors, the differences are so highly
  divisible at `p` that their surplus deficit outweighs all other primes.
* Discard zero and divide away common supporting prime factors. Use the maximum
  `H` and one element not divisible by each prime as anchors. In a set larger
  than `(k+1)*(1+k*T)` one `y` is good to all anchors. The prime-specific anchors
  bound each `weight p y` by `log 2 + k*τ`. The anchor `H` then gives
  `log H ≤ (k+1)*(log 2 + k*τ)`, forcing `τ < log 2`. Goodness and integrality
  of valuations would now imply `H+y ∣ 2*y`, impossible for `0 < y < H`.
-/

namespace Erdos126.PairSumBound
open Finset

private theorem full_count {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) (t : β → β) :
    ((s ×ˢ s).filter fun i => f i.2 = t (f i.1)).card =
      ∑ r, (s.filter (f · = r)).card * (s.filter (f · = t r)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  change (∑ x ∈ s, ∑ y ∈ s, if f y = t (f x) then 1 else 0) = _
  simp_rw [← Finset.card_filter]
  rw [← s.sum_fiberwise f (fun x => (s.filter (f · = t (f x))).card)]
  apply sum_congr rfl
  intro r _
  calc ∑ x ∈ s.filter (f · = r), (s.filter (f · = t (f x))).card =
        ∑ _x ∈ s.filter (f · = r), (s.filter (f · = t r)).card := by
          apply sum_congr rfl
          intro x hx
          rw [(mem_filter.mp hx).2]
    _ = _ := by simp

private theorem twisted_le {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) (t : β ≃ β) :
    ((s ×ˢ s).filter fun i => f i.2 = t (f i.1)).card ≤
      ((s ×ˢ s).filter fun i => f i.2 = f i.1).card := by
  have hr := full_count s f id
  simp only [id_eq] at hr
  rw [full_count, hr]
  let c := fun r => (s.filter (f · = r)).card
  change ∑ r, c r * c (t r) ≤ ∑ r, c r * c r
  have h := Finset.sum_le_sum (s := Finset.univ) fun (r : β) _ => two_mul_le_add_sq (R := ℕ) (c r) (c (t r))
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib] at h
  rw [t.sum_comp (fun r => c r ^ 2)] at h
  simp_rw [sq] at h
  omega

/-- In any finite residue space, an arbitrary permutation of the labels has no more
collisions than equality, up to the number of excluded diagonal pairs. -/
theorem twisted_offdiag {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) (t : β ≃ β) :
    (s.offDiag.filter fun i => f i.2 = t (f i.1)).card ≤
      (s.offDiag.filter fun i => f i.2 = f i.1).card + s.card := by
  classical
  have hinc : s.offDiag ⊆ s ×ˢ s := by intro a ha; simp_all
  calc _ ≤ ((s ×ˢ s).filter fun i => f i.2 = t (f i.1)).card :=
        card_le_card (filter_subset_filter _ hinc)
       _ ≤ ((s ×ˢ s).filter fun i => f i.2 = f i.1).card := twisted_le s f t
       _ ≤ _ := by
         rw [← s.diag_union_offDiag, filter_union]
         have h := card_union_le (s.diag.filter fun i => f i.2 = f i.1)
           (s.offDiag.filter fun i => f i.2 = f i.1)
         have h' := card_filter_le s.diag (fun i => f i.2 = f i.1)
         rw [diag_card] at h'
         omega

theorem dvd_dist_iff (m a b : ℕ) : m ∣ a.dist b ↔ (b : ZMod m) = (a : ZMod m) := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h]

theorem dvd_sum_iff (m a b : ℕ) : m ∣ a + b ↔ (b : ZMod m) = -(a : ZMod m) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, eq_neg_iff_add_eq_zero]

/-- Local collision inequality at one prime-power level, indeed any positive modulus. -/
theorem level (s : Finset ℕ) {m : ℕ} (hm : m ≠ 0) :
    (s.offDiag.filter fun i => m ∣ i.1+i.2).card ≤
      (s.offDiag.filter fun i => m ∣ i.1.dist i.2).card + s.card := by
  have : NeZero m := ⟨hm⟩
  classical
  simpa [dvd_sum_iff, dvd_dist_iff, Equiv.neg_apply] using
    twisted_offdiag s (fun i : ℕ => (i : ZMod m)) (Equiv.neg _)
private theorem val_swap {α : Type*} (s : Finset α) (f : α → ℕ) {p H : ℕ} (hp : p.Prime)
    (h : ∀ a ∈ s, 0 < f a ∧ f a ≤ H) :
    ∑ a ∈ s, (f a).factorization p =
      ∑ j ∈ Ico 1 (Nat.log p H + 1), (s.filter fun a => p^j ∣ f a).card := by
  classical
  calc _ = ∑ a ∈ s, ((Ico 1 (Nat.log p H + 1)).filter fun j => p^j ∣ f a).card := by
              apply sum_congr rfl
              intro a ha
              exact Nat.factorization_eq_card_pow_dvd_of_lt hp (h a ha).1
                ((h a ha).2.trans_lt (Nat.lt_pow_succ_log_self hp.one_lt H))
       _ = _ := by simp_rw [card_filter]; exact sum_comm

/-- The complete bound on surplus of a prime's valuation over all ordered pairs. -/
theorem valuation_energy (s : Finset ℕ) {p H : ℕ} (hp : p.Prime) (hH : ∀ x ∈ s, x ≤ H) :
    ∑ i ∈ s.offDiag, (i.1+i.2).factorization p ≤
      (∑ i ∈ s.offDiag, (i.1.dist i.2).factorization p) + s.card * Nat.log p (2*H) := by
  classical
  rw [val_swap s.offDiag (fun i => i.1+i.2) hp (H := 2*H) (by
    intro i hi
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hi
    have := hH _ ha; have := hH _ hb; omega),
    val_swap s.offDiag (fun i => i.1.dist i.2) hp (H := 2*H) (by
    intro i hi
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hi
    have := hH _ ha; have := hH _ hb
    simp only [Nat.dist]; omega)]
  have hu := Finset.sum_le_sum (s := Ico 1 (Nat.log p (2*H)+1))
    fun j _ => level s (pow_ne_zero j hp.ne_zero)
  simpa [sum_add_distrib, Nat.card_Ico, Nat.mul_comm] using hu

noncomputable def weight (p n : ℕ) : ℝ := (n.factorization p : ℝ) * Real.log p
noncomputable def surplus (s : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ i ∈ s.offDiag, (weight p (i.1+i.2) - weight p (i.1.dist i.2))

theorem surplus_le (s : Finset ℕ) {p H : ℕ} (hp : p.Prime) (hH₀ : 0 < H)
    (hH : ∀ a ∈ s, a ≤ H) : surplus s p ≤ s.card * Real.log (2*H) := by
  have hl : (Nat.log p (2*H) : ℝ) * Real.log p ≤ Real.log (2*H) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by have := hp.pos; positivity)
    exact_mod_cast Nat.pow_log_le_self p (show 2*H ≠ 0 by omega)
  have h := valuation_energy s hp hH
  have h' : (∑ i ∈ s.offDiag, ((i.1+i.2).factorization p : ℝ)) ≤
      (∑ i ∈ s.offDiag, ((i.1.dist i.2).factorization p : ℝ)) + (s.card : ℝ) * Nat.log p (2*H) :=
    by exact_mod_cast h
  have hp' : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg _
  rw [surplus, sum_sub_distrib]
  simp only [weight, ←sum_mul]
  have h₁ := mul_le_mul_of_nonneg_right h' hp'
  have h₂ := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ s.card by positivity)
  linarith only [h₁, h₂]

lemma weight_nonneg (p n : ℕ) : 0 ≤ weight p n := by
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

lemma weight_primeFactors {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, weight p n = Real.log n := by
  have h : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  rw [h]
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp [weight, Real.log_pow]

lemma weight_supported {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    ∑ p ∈ S, weight p n = Real.log n := by
  rw [← weight_primeFactors hn]
  symm
  apply sum_subset hS
  intro p _ hp
  have h : n.factorization p = 0 := by simpa [← Nat.support_factorization, Finsupp.notMem_support_iff] using hp
  simp [weight,h]

lemma weight_le_log {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) :
    ∑ p ∈ S, weight p n ≤ Real.log n := by
  calc _ ≤ ∑ p ∈ S ∪ n.primeFactors, weight p n := sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun p _ _ => weight_nonneg p n)
       _ = _ := weight_supported hn subset_union_right

def Supported (s S : Finset ℕ) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (x+y).primeFactors ⊆ S

lemma total_nonneg {s S : Finset ℕ} (h : Supported s S) : 0 ≤ ∑ p ∈ S, surplus s p := by
  unfold surplus
  rw [sum_comm]
  refine sum_nonneg fun i hi => ?_
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hi
  rw [sum_sub_distrib, weight_supported (n := i.1+i.2) (by omega) (h _ ha _ hb hne)]
  have hdist := Nat.dist_pos_of_ne hne
  have hle : (i.1.dist i.2 : ℝ) ≤ (↑(i.1+i.2 : ℕ) : ℝ) := by exact_mod_cast (show i.1.dist i.2 ≤ i.1+i.2 by simp [Nat.dist]; omega)
  exact sub_nonneg.mpr <| (weight_le_log hdist.ne' S).trans <| Real.log_le_log (by exact_mod_cast hdist) hle

lemma two_weight (p x : ℕ) (hx : x ≠ 0) : weight p (2*x) = weight p 2 + weight p x := by
  simp [weight, Nat.factorization_mul (a := 2) (by decide) hx, add_mul]

/-- High divisibility of a sum forces equal valuations of its summands. -/
lemma equal_val_of_cancel {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : p^(a.factorization p + 1) ∣ a+b) : b.factorization p = a.factorization p := by
  have hpow : p^(a.factorization p) ∣ p^(a.factorization p + 1) := pow_dvd_pow _ (by omega)
  have ha₁ := (hp.pow_dvd_iff_le_factorization ha).mpr (le_refl (a.factorization p))
  have hb₁ : p^(a.factorization p) ∣ b := (Nat.dvd_add_iff_right ha₁).mpr (hpow.trans h)
  have h₁ := (hp.pow_dvd_iff_le_factorization hb).mp hb₁
  by_contra hne
  have hb₂ := (hp.pow_dvd_iff_le_factorization hb).mpr (show a.factorization p+1 ≤ b.factorization p by omega)
  exact Nat.pow_succ_factorization_not_dvd ha hp ((Nat.dvd_add_iff_left hb₂).mpr h)

/-- If the sum has excess over twice one term, twice the other term has the same valuation. -/
lemma two_weight_eq {p x y : ℕ} (hp : p.Prime) (hx : 0<x) (hy : 0<y)
    (h : weight p (2*x) < weight p (x+y)) : weight p (2*y) = weight p (2*x) := by
  have hlt : (2*x).factorization p < (x+y).factorization p := by
    apply lt_of_not_ge
    intro hn
    exact h.not_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Real.log_natCast_nonneg _))
  have hdiv := (hp.pow_dvd_iff_le_factorization (show x+y ≠ 0 by omega)).mpr (show (2*x).factorization p+1 ≤ (x+y).factorization p by omega)
  have h₂ : p^((2*x).factorization p+1) ∣ 2*x+2*y := by rw [←Nat.mul_add]; exact dvd_mul_of_dvd_right hdiv 2
  rw [weight, weight, equal_val_of_cancel hp (by omega) (by omega) h₂]

noncomputable def bad (s : Finset ℕ) (x p : ℕ) (τ : ℝ) : Finset ℕ := by
  classical exact s.filter fun y => weight p (2*x) + τ < weight p (x+y)

lemma mem_bad {s : Finset ℕ} {x p y : ℕ} {τ : ℝ} : y ∈ bad s x p τ ↔
    y ∈ s ∧ weight p (2*x) + τ < weight p (x+y) := by classical exact mem_filter

/-- A cluster of bad neighbors contributes at most `-τ` per edge at the clustering prime. -/
lemma cluster_edge {s : Finset ℕ} {x p : ℕ} {τ : ℝ} (hp : p.Prime) (hx : 0 < x) (hτ : 0 ≤ τ)
    (B : Finset ℕ) (hB : B ⊆ bad s x p τ) {y z : ℕ} (hy : y ∈ B) (hz : z ∈ B) (hne : y ≠ z) :
    weight p (y+z) - weight p (y.dist z) ≤ -τ := by
  have hyb := (mem_bad.mp (hB hy)).2
  have hzb := (mem_bad.mp (hB hz)).2
  let e := min ((x+y).factorization p) ((x+z).factorization p)
  let v := (2*x).factorization p
  have hl : weight p (2*x) + τ ≤ (e : ℝ)*Real.log p := by
    dsimp [e]; rcases le_total ((x+y).factorization p) ((x+z).factorization p) with h | h
    · simpa [min_eq_left h, weight] using hyb.le
    · simpa [min_eq_right h, weight] using hzb.le
  have hve : v < e := by
    by_contra! hh
    have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (e:ℝ)≤v) (Real.log_natCast_nonneg p)
    rcases le_total ((x+y).factorization p) ((x+z).factorization p) with hj | hj
    · simp [e,min_eq_left hj,v] at h; dsimp [weight] at hyb; linarith
    · simp [e,min_eq_right hj,v] at h; dsimp [weight] at hzb; linarith
  have hydiv := (hp.pow_dvd_iff_le_factorization (show x+y≠0 by omega)).mpr (min_le_left ((x+y).factorization p) ((x+z).factorization p))
  have hzdiv := (hp.pow_dvd_iff_le_factorization (show x+z≠0 by omega)).mpr (min_le_right ((x+y).factorization p) ((x+z).factorization p))
  have hds : p^e ∣ y.dist z := by
    rw [dvd_dist_iff]; exact (dvd_sum_iff (p^e) x z).mp hzdiv |>.trans ((dvd_sum_iff (p^e) x y).mp hydiv).symm
  have hds' := (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp hds
  have hs : (y+z).factorization p ≤ v := by
    by_contra! ht
    have hd := (hp.pow_dvd_iff_le_factorization (show y+z≠0 by omega)).mpr (show v+1 ≤ (y+z).factorization p by omega)
    have hpe : p^(v+1) ∣ p^e := pow_dvd_pow _ (by omega)
    have h₂ : p^(v+1) ∣ (x+y)+(x+z) := dvd_add (hpe.trans hydiv) (hpe.trans hzdiv)
    rw [show (x+y)+(x+z) = 2*x+(y+z) by omega] at h₂
    exact Nat.pow_succ_factorization_not_dvd (show 2*x≠0 by omega) hp ((Nat.dvd_add_iff_left hd).mpr h₂)
  have hsum : weight p (y+z) ≤ weight p (2*x) := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Real.log_natCast_nonneg _)
  have hdiff : (e:ℝ)*Real.log p ≤ weight p (y.dist z) := mul_le_mul_of_nonneg_right (by exact_mod_cast hds') (Real.log_natCast_nonneg _)
  linarith
/-- For a fixed anchor and supporting prime there are at most `T` bad neighbors. -/
lemma bad_card {s S : Finset ℕ} {H x p T : ℕ} {τ : ℝ} (hS : Supported s S)
    (hpr : ∀ q ∈ S, Nat.Prime q) (Hp : 0 < H) (hH : ∀ a ∈ s, a ≤ H) (hx : 0 < x)
    (hp : p ∈ S) (hτ : 0 ≤ τ) (hbal : (T:ℝ)*τ = (S.card:ℝ) * Real.log (2*H)) :
    (bad s x p τ).card ≤ T := by
  classical
  by_contra! hlarge
  obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq (show T+1 ≤ (bad s x p τ).card by omega)
  have hBA : B ⊆ s := fun a ha => (mem_bad.mp (hB ha)).1
  have htotal := total_nonneg (s := B) (S := S) (fun a ha b hb => hS a (hBA ha) b (hBA hb))
  have he : ∀ i ∈ B.offDiag, weight p (i.1+i.2) - weight p (i.1.dist i.2) ≤ -τ := by
    intro i hi; obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hi
    exact cluster_edge (hpr p hp) hx hτ B hB ha hb hn
  have hbc : B.offDiag.card = B.card*T := by
    rw [offDiag_card,hcard]; simp [mul_add]
  have hneg : surplus B p ≤ -((B.card:ℝ)*T*τ) := by
    calc _ ≤ ∑ _i ∈ B.offDiag, -τ := sum_le_sum he
         _ = _ := by simp [hbc]
  have hother : ∑ q ∈ S.erase p, surplus B q ≤
      ((S.erase p).card:ℝ) * (B.card * Real.log (2*H)) := by
    apply (sum_le_sum fun q hq => surplus_le B (hpr q (mem_of_mem_erase hq)) Hp (fun a ha => hH _ (hBA ha))).trans_eq
    simp
  have hc : ((S.erase p).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one hp
  have hsplit := sum_erase_add S (surplus B) hp
  let L := Real.log (2*(H:ℝ))
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<2*H by omega))
  have hBpos : (0:ℝ) < B.card := by rw [hcard]; positivity
  change (T:ℝ)*τ = (S.card:ℝ)*L at hbal
  change _ ≤ ((S.erase p).card:ℝ)*((B.card:ℝ)*L) at hother
  have heq : (B.card:ℝ)*T*τ = (S.card:ℝ)*((B.card:ℝ)*L) := by rw [mul_assoc, hbal]; ring
  rw [heq, ←hc] at hneg
  linarith only [hother,hneg,hsplit,htotal,mul_pos hBpos hL]

/-- Extract an element outside all anchors that has no bad prime for any anchor. -/
lemma many_good {s S U : Finset ℕ} {T : ℕ} {τ : ℝ} (hb : ∀ x ∈ U, ∀ p ∈ S, (bad s x p τ).card ≤ T)
    (hl : U.card*(1 + S.card*T) < s.card) :
    ∃ y ∈ s, ∀ x ∈ U, x ≠ y ∧ ∀ p ∈ S, weight p (x+y) ≤ weight p (2*x)+τ := by
  classical
  let E x := insert x (S.biUnion (fun p => bad s x p τ))
  have h (x) (hx : x ∈ U) : (E x).card ≤ 1+S.card*T := by
    have h' := (card_biUnion_le (s:=S) (t:=fun p => bad s x p τ)).trans (sum_le_sum (hb x hx))
    have h'' := card_insert_le x (S.biUnion (fun p => bad s x p τ))
    have h₃ : (S.biUnion (fun p => bad s x p τ)).card ≤ S.card*T := by simpa using h'
    dsimp [E]; omega
  have hcard : (U.biUnion E).card ≤ U.card*(1+S.card*T) := by
    simpa using (card_biUnion_le (s:=U) (t:=E)).trans (sum_le_sum h)
  have hn : ¬s ⊆ U.biUnion E := fun hs => hl.not_ge ((card_le_card hs).trans hcard)
  obtain ⟨y,hy,he⟩ := not_subset.mp hn
  refine ⟨y,hy,fun x hx => ⟨?_,?_⟩⟩
  · rintro rfl
    exact he (mem_biUnion.mpr ⟨x,hx,mem_insert_self ..⟩)
  · intro p hp
    by_contra! hut
    apply he
    apply mem_biUnion.mpr; refine ⟨x,hx,mem_insert_of_mem ?_⟩
    exact mem_biUnion.mpr ⟨p,hp,mem_bad.mpr ⟨hy,hut⟩⟩

/-- A bound relative to the first endpoint also holds relative to the second. -/
lemma good_symm {p x y : ℕ} {τ : ℝ} (hp : p.Prime) (hx : 0<x) (hy : 0<y) (hτ : 0≤τ)
    (h : weight p (x+y) ≤ weight p (2*x)+τ) : weight p (x+y) ≤ weight p (2*y)+τ := by
  by_contra! h₂
  have hn : weight p (2*y) < weight p (y+x) := by rw [add_comm y x]; linarith
  have he := two_weight_eq hp hy hx hn
  linarith

lemma sum_good {x y : ℕ} {S : Finset ℕ} {τ : ℝ} (hy : 0 < y) (hs : (x+y).primeFactors ⊆ S)
    (hg : ∀ p ∈ S, weight p (x+y) ≤ weight p (2*y)+τ) :
    Real.log (↑(x+y):ℝ) ≤ (∑ p ∈ S, weight p y) + Real.log 2 + S.card*τ := by
  have h₁ := sum_le_sum hg
  simp_rw [two_weight _ _ hy.ne', sum_add_distrib, sum_const, nsmul_eq_mul] at h₁
  rw [weight_supported (by omega : x+y≠0) hs] at h₁
  have h₂ := weight_le_log (n:=2) (by decide) S
  norm_num at h₂
  linarith

lemma good_anchor {x y p : ℕ} {S : Finset ℕ} {τ : ℝ} (hx : 0<x) (hy : 0<y)
    (hs : (x+y).primeFactors ⊆ S) (hp : p∈S) (hn : ¬p∣x)
    (hg : ∀ q ∈ S, weight q (x+y) ≤ weight q (2*y)+τ)
    (hgp : weight p (x+y) ≤ weight p (2*x)+τ) : weight p y ≤ Real.log 2 + S.card*τ := by
  have hzero : weight p x = 0 := by simp [weight,Nat.factorization_eq_zero_of_not_dvd hn]
  rw [two_weight _ _ hx.ne',hzero,add_zero] at hgp
  have he : weight p (x+y)+weight p y ≤ weight p (2*y)+τ := by rw [two_weight _ _ hy.ne']; linarith
  have hr := sum_le_sum (fun q hq => hg q (mem_of_mem_erase (a:=p) hq))
  have h₁ : (∑ q ∈ S, weight q (x+y)) + weight p y ≤ ∑ q ∈ S, (weight q (2*y)+τ) := by
    rw [←sum_erase_add S _ hp, ←sum_erase_add S (fun q => weight q (2*y)+τ) hp]
    linarith only [hr,he]
  rw [weight_supported (by omega : x+y≠0) hs, sum_add_distrib] at h₁
  simp only [sum_const,nsmul_eq_mul] at h₁
  have h₂ := weight_le_log (n:=2*y) (by omega) S
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by exact_mod_cast hy.ne')] at h₂
  have h₃ : Real.log y ≤ Real.log (↑(x+y):ℝ) := Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast (show y≤x+y by omega))
  linarith

/-- Once the error is below log 2 the valuation allowance is zero. -/
lemma no_good_edge {x y : ℕ} {S : Finset ℕ} {τ : ℝ} (hpr : ∀ q ∈ S, Nat.Prime q)
    (hy : 0<y) (hxy : y < x) (hs : (x+y).primeFactors ⊆ S) (hτ : τ < Real.log 2)
    (hg : ∀ q ∈ S, weight q (x+y) ≤ weight q (2*y)+τ) : False := by
  have he (q : ℕ) (hq : q ∈ S) : weight q (x+y) ≤ weight q (2*y) := by
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg q)
    apply Nat.cast_le.mpr
    by_contra! hv
    have hv' : (((2*y).factorization q:ℝ)+1) ≤ ((x+y).factorization q:ℝ) := by exact_mod_cast hv
    have hmul := mul_le_mul_of_nonneg_right hv' (Real.log_natCast_nonneg q)
    have hlog : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast (hpr q hq).two_le)
    have hh := hg q hq
    unfold weight at hh
    linarith only [hmul,hlog,hτ,hh]
  have h := sum_le_sum he
  rw [weight_supported (by omega : x+y≠0) hs] at h
  have hh := h.trans <| weight_le_log (n:=2*y) (by omega) S
  have hlt : Real.log (↑(2*y):ℝ) < Real.log (↑(x+y):ℝ) :=
    Real.log_lt_log (by exact_mod_cast (show 0<2*y by omega)) (by exact_mod_cast (show 2*y < x+y by omega))
  exact hh.not_gt hlt
lemma tau_small {k τ L c : ℝ} (hk : 0 ≤ k) (hc : 0 < c) (hbal : 4*(k+2)^3*τ = k*L)
    (hL : L ≤ c+(k+1)*(c+k*τ)) : τ < c := by
  by_contra! hb
  have hpos := hc.trans_le hb
  have hpoly : k*(1+(k+1)*(1+k)) < 4*(k+2)^3 := by
    nlinarith only [show 0 < 3*k^3+22*k^2+46*k+32 by positivity]
  have hle : k*(c+(k+1)*(c+k*τ)) ≤ k*(τ+(k+1)*(τ+k*τ)) := by gcongr
  nlinarith only [mul_le_mul_of_nonneg_left hL hk, hbal, hle, mul_lt_mul_of_pos_right hpoly hpos]

def cutoff (k : ℕ) := 4*(k+2)^3
def bound (k : ℕ) := (k+1)*(1+k*cutoff k)

lemma primitive_bound {s S : Finset ℕ} (hpr : ∀ p ∈ S, Nat.Prime p) (hpos : ∀ a ∈ s, 0 < a)
    (hs : Supported s S) (hprim : ∀ p ∈ S, ∃ a ∈ s, ¬p ∣ a) : s.card ≤ bound S.card := by
  classical
  by_contra! hl
  have hne : s.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt hl)
  let H := s.max' hne
  have hHmem : H ∈ s := s.max'_mem hne
  have hH : ∀ a ∈ s, a ≤ H := fun a ha => s.le_max' a ha
  have hHpos := hpos H hHmem
  let L := Real.log (2*(H:ℝ))
  let τ : ℝ := S.card*L / cutoff S.card
  have htN : 0 < cutoff S.card := by dsimp [cutoff]; positivity
  have htR : (0:ℝ) < cutoff S.card := by exact_mod_cast htN
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < 2*H by omega))
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hbal : (cutoff S.card:ℝ)*τ = S.card*L := by dsimp [τ]; field_simp
  let ap (p : ℕ) := if hp : p ∈ S then (hprim p hp).choose else H
  have hap (p : ℕ) (hp : p ∈ S) : ap p ∈ s ∧ ¬p ∣ ap p := by simpa [ap,hp] using (hprim p hp).choose_spec
  let U := insert H (S.image ap)
  have hU_card : U.card ≤ S.card+1 := (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)
  have hU : U ⊆ s := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hHmem
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h; exact (hap p hp).1
  obtain ⟨y,hy,hyG⟩ := many_good (s:=s) (S:=S) (U:=U) (T:=cutoff S.card) (τ:=τ)
    (fun x hx p hp => bad_card hs hpr hHpos hH (hpos x (hU hx)) hp hτ hbal)
    ((Nat.mul_le_mul_right _ hU_card).trans_lt hl)
  have hypos := hpos y hy
  have hG (x : ℕ) (hx : x ∈ U) (p : ℕ) (hp : p ∈ S) : weight p (x+y) ≤ weight p (2*y)+τ :=
    good_symm (hpr p hp) (hpos x (hU hx)) hypos hτ ((hyG x hx).2 p hp)
  have hsup (x : ℕ) (hx : x ∈ U) : (x+y).primeFactors ⊆ S := hs x (hU hx) y hy (hyG x hx).1
  let lam := Real.log 2 + (S.card:ℝ)*τ
  have hanchor (p : ℕ) (hp : p ∈ S) : weight p y ≤ lam := by
    have hx : ap p ∈ U := mem_insert_of_mem (mem_image_of_mem ap hp)
    exact good_anchor (hpos _ (hU hx)) hypos (hsup _ hx) hp (hap p hp).2 (hG _ hx) ((hyG _ hx).2 _ hp)
  have hHmemU : H ∈ U := mem_insert_self ..
  have hsum := sum_good hypos (hsup _ hHmemU) (hG _ hHmemU)
  have hwy : ∑ p ∈ S, weight p y ≤ (S.card:ℝ)*lam := by simpa using sum_le_sum hanchor
  have hlogH : Real.log H ≤ Real.log (↑(H+y):ℝ) := Real.log_le_log (by exact_mod_cast hHpos) (by exact_mod_cast (show H≤H+y by omega))
  have hL : L ≤ Real.log 2 + ((S.card:ℝ)+1)*(Real.log 2 + (S.card:ℝ)*τ) := by
    dsimp [L]; rw [Real.log_mul (by norm_num) (by exact_mod_cast hHpos.ne')]; dsimp [lam] at hwy
    linarith only [hlogH,hsum,hwy]
  have hbal' : 4*((S.card:ℝ)+2)^3*τ = S.card*L := by simpa [cutoff] using hbal
  have hτsmall := tau_small (Nat.cast_nonneg _) (Real.log_pos (by norm_num : (1:ℝ)<2)) hbal' hL
  exact no_good_edge hpr hypos (lt_of_le_of_ne (hH _ hy) (hyG _ hHmemU).1.symm) (hsup _ hHmemU) hτsmall (hG _ hHmemU)
lemma from_primitive {N : ℕ} {S : Finset ℕ} (hpr : ∀ p ∈ S, Nat.Prime p)
    (prim : ∀ s : Finset ℕ, (∀ a ∈ s, 0 < a) → Supported s S → (∀ p ∈ S, ∃ a ∈ s, ¬p ∣ a) → s.card ≤ N)
    (s : Finset ℕ) (hpos : ∀ a ∈ s, 0<a) (hs : Supported s S) : s.card ≤ N := by
  classical
  suffices Hh : ∀ H, ∀ A : Finset ℕ, (∀ a ∈ A, 0<a) → Supported A S → (∀ a ∈ A, a≤H) → A.card ≤ N by
    exact Hh (s.sup id) s hpos hs (fun a ha => le_sup (f:=id) ha)
  intro H
  induction H using Nat.strong_induction_on with
  | h H IH =>
    intro A hApos hS hH
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    by_cases hprim : ∀ p ∈ S, ∃ a ∈ A, ¬p ∣ a
    · exact prim A hApos hS hprim
    push Not at hprim
    obtain ⟨p,hp,hdiv⟩ := hprim
    obtain ⟨z,hz⟩ := hne
    have hHpos := (hApos _ hz).trans_le (hH _ hz)
    let B := A.image (·/p)
    have hm (a : ℕ) (ha : a∈A) : (a/p)*p = a := Nat.div_mul_cancel (hdiv _ ha)
    have hcard : B.card = A.card := by
      apply card_image_of_injOn
      intro a ha b hb hab
      simpa only [SetLike.mem_coe,hm a ha,hm b hb] using congrArg (·*p) hab
    rw [←hcard]
    apply IH (H/p) (Nat.div_lt_self hHpos (hpr p hp).one_lt) B
    · intro a ha; obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact Nat.div_pos (Nat.le_of_dvd (hApos _ hb) (hdiv _ hb)) (hpr p hp).pos
    · intro x hx y hy hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have hdiff : a ≠ b := by rintro rfl; exact hn rfl
      apply Finset.Subset.trans _ (hS a ha b hb hdiff)
      apply Nat.primeFactors_mono _ (show a+b≠0 by have := hApos _ ha; omega)
      use p; rw [add_mul,hm a ha,hm b hb]
    · intro a ha; obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact Nat.div_le_div_right (hH _ hb)
/-- Polynomial bound on cardinality in terms of the number of distinct primes in the pair sums. -/
lemma prime_count_bound (A : Finset ℕ) :
    A.card ≤ 6*((∏ i ∈ A.offDiag, (i.1+i.2)).primeFactors.card+2)^5 := by
  classical
  let P := ∏ i ∈ A.offDiag, (i.1+i.2)
  have hP : P ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi; have := (mem_offDiag.mp hi).2.2; omega
  let S := P.primeFactors
  have hpr : ∀ p∈S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hs : Supported (A.erase 0) S := by
    intro x hx y hy hne p hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_of_mem_primeFactors hp, hd.trans ?_, hP⟩
    exact dvd_prod_of_mem (fun i : ℕ × ℕ => i.1+i.2)
      (mem_offDiag.mpr (show (x,y).1∈A ∧ (x,y).2∈A ∧ (x,y).1≠(x,y).2 from ⟨mem_of_mem_erase hx,mem_of_mem_erase hy,hne⟩))
  have h := from_primitive hpr (fun _ => primitive_bound hpr) (A.erase 0)
    (fun x hx => Nat.pos_of_ne_zero (mem_erase.mp hx).1) hs
  have h₁ : A.card ≤ 1+(A.erase 0).card := by
    by_cases ha : 0 ∈ A
    · rw [card_erase_of_mem ha]; omega
    · rw [erase_eq_of_notMem ha]; omega
  calc A.card ≤ 1+bound S.card := h₁.trans (Nat.add_le_add_left h 1)
       _ ≤ 6*(S.card+2)^5 := by dsimp [bound,cutoff]; ring_nf; omega

open Filter
/-- A polynomial upper bound on the index forces superlogarithmic growth. -/
lemma polynomial_limit (f : ℕ → ℕ) (bound : ∀ n, n ≤ 6*(f n+2)^5) :
    Tendsto (fun n : ℕ => (f n:ℝ)/Real.log n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨M,hM⟩ := exists_nat_gt (max b 1)
  have hMb : b ≤ (M:ℝ) := ((le_max_left ..).trans_lt hM).le
  have hM₁ : (1:ℝ) < M := (le_max_right ..).trans_lt hM
  let K : ℕ := (16*M+1)^2
  refine ⟨6*(K+2)^5+2, fun n hn => ?_⟩
  have hn₂ : 1 < n := by omega
  have hk : K ≤ f n := by
    by_contra! hv
    have hh : 6*(f n+2)^5 ≤ 6*(K+2)^5 := by gcongr
    have := bound n; omega
  let r := Real.sqrt ((f n:ℝ)+2)
  have harg : 0 < (f n:ℝ)+2 := by positivity
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hsquare : r^2 = (f n:ℝ)+2 := Real.sq_sqrt harg.le
  have hr : 16*(M:ℝ)+1 ≤ r := by
    have hv : (16*(M:ℝ)+1)^2 ≤ f n := by exact_mod_cast hk
    exact (Real.le_sqrt (by positivity) harg.le).mpr (by linarith only [hv])
  have hr₂ : 2 ≤ r := by linarith
  have hnlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn₂)
  have h₁ : Real.log n ≤ Real.log 6 + 5*Real.log ((f n:ℝ)+2) := by
    calc _ ≤ Real.log (6*((f n:ℝ)+2)^5) := Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast bound n)
         _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have h₂ := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr harg)
  rw [Real.log_sqrt harg.le] at h₂
  change _ ≤ r-1 at h₂
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)
  have hlog : Real.log n ≤ 6+10*r := by linarith
  apply (le_div_iff₀ hnlogpos).2
  calc b * Real.log n ≤ (M:ℝ)*Real.log n := mul_le_mul_of_nonneg_right hMb hnlogpos.le
       _ ≤ (M:ℝ)*(6+10*r) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
       _ ≤ (M:ℝ)*(16*r) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
       _ ≤ (r-1)*r := by nlinarith only [mul_le_mul_of_nonneg_right hr hr₀]
       _ ≤ (f n:ℝ) := by nlinarith only [hr₂,hsquare]
end Erdos126.PairSumBound
