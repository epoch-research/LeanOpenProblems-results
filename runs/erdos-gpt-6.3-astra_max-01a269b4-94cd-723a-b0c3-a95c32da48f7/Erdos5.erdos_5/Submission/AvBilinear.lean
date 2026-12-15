import Submission.AvBase

/-!
# Synthesis and bilinear estimates for primitive tests

Cross terms from distinct prime sets vanish over complete periods. The resulting
second moment estimate applies both to dilated sums and to their duals.
-/

open Finset Real
noncomputable section

namespace Erdos5.Av

private def energy (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ x ∈ range (md s), (f x)^2) / (md s : ℝ)

private lemma energy_nonneg (s : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ energy s f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private lemma orthogonal {s u : Finset ℕ} {f g : ℕ → ℝ} (hp : Primes (s ∪ u)) (hne : s ≠ u)
    (hf : Centered s f) (hg : Centered u g) :
    ∑ i ∈ range (md (s ∪ u)), f i * g i = 0 := by
  induction hf with
  | zero => simp
  | add _ _ ih ik => simp_rw [add_mul, sum_add_distrib, ih, ik, add_zero]
  | scale c _ ih => simp_rw [mul_assoc, ← mul_sum, ih, mul_zero]
  | base a ha ma =>
    induction hg with
    | zero => simp
    | add _ _ ih ik => simp_rw [mul_add, sum_add_distrib, ih, ik, add_zero]
    | scale c _ ih => simp_rw [← mul_left_comm c, ← mul_sum, ih, mul_zero]
    | base b hb mb =>
      let w (p i : ℕ) := (if p ∈ s then a p i else 1) * (if p ∈ u then b p i else 1)
      have hw (i) : (∏ p ∈ s, a p i) * ∏ p ∈ u, b p i = ∏ p ∈ s ∪ u, w p i := by
        simp only [w, prod_mul_distrib, prod_ite_mem,
          inter_eq_right.mpr (subset_union_left (s₂ := u)),
          inter_eq_right.mpr (subset_union_right (s₁ := s))]
      have hwper (p) (_ : p ∈ s ∪ u) (x y) (h : x ≡ y [MOD p]) : w p x = w p y := by
        dsimp only [w]
        apply congrArg₂ (· * ·)
        · split_ifs with hs
          · exact ha p hs x y h
          · rfl
        · split_ifs with hu
          · exact hb p hu x y h
          · rfl
      simp_rw [hw]
      rw [md, Sift.crt_sum hp w hwper]
      by_cases h : s ⊆ u
      · obtain ⟨p, hu, hs⟩ := not_subset.mp (show ¬ u ⊆ s from fun h' => hne (Subset.antisymm h h'))
        exact prod_eq_zero (mem_union_right _ hu) (by simpa [w, hs, hu] using mb p hu)
      · obtain ⟨p, hs, hu⟩ := not_subset.mp h
        exact prod_eq_zero (mem_union_left _ hs) (by simpa [w, hs, hu] using ma p hs)

/-- Complete periods contribute their exact mean, and fewer than `q` terms remain. -/
private lemma partial_sum {q : ℕ} {v K : ℝ} (hq : 0 < q) (f : ℕ → ℝ)
    (hper : ∀ x y : ℕ, x ≡ y [MOD q] → f x = f y) (hbound : ∀ i, f i ≤ K)
    (hs : ∑ i ∈ range q, f i = q * v) (hv : 0 ≤ v) (hk : 0 ≤ K) (L : ℕ) :
    ∑ i ∈ range L, f i ≤ L * v + q * K := by
  have hh (n : ℕ) : ∑ i ∈ range (q*n), f i = (q : ℝ) * n * v := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h (x : ℕ) : f (q*n + x) = f x := hper _ _ (by simp)
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ]
      simp_rw [h, hs]
      ring
  nth_rw 1 [← Nat.div_add_mod L q]
  rw [sum_range_add, hh]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hv) ?_
  · exact_mod_cast Nat.mul_div_le L q
  · refine (sum_le_card_nsmul _ _ K (fun _ _ => hbound _)).trans ?_
    rw [card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt L hq).le) hk

private lemma pair {s u : Finset ℕ} {Q : ℕ} (hs : Primes s ∧ md s ≤ Q)
    (hu : Primes u ∧ md u ≤ Q) (f : Finset ℕ → ℕ → ℝ)
    (hf : Centered s (f s)) (hg : Centered u (f u)) {K : ℝ} (hk : 0 ≤ K)
    (hbound : ∀ i, f s i * f u i ≤ K) (L : ℕ) :
    ∑ i ∈ range L, f s i * f u i ≤
      L * (if s = u then energy s (f s) else 0) + (Q : ℝ)^2 * K := by
  have hp : Primes (s ∪ u) := fun p h => (mem_union.mp h).elim (hs.1 p) (hu.1 p)
  have hq : md (s ∪ u) ≤ Q^2 := calc
    _ ≤ md (s ∪ u) * md (s ∩ u) :=
      Nat.le_mul_of_pos_right _ (Primes.pos fun p h => hs.1 p (mem_inter.mp h).1)
    _ ≤ Q^2 := by unfold md; rw [prod_union_inter, pow_two]; exact Nat.mul_le_mul hs.2 hu.2
  refine (partial_sum hp.pos _ ?_ hbound ?_ ?_ hk L).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hk))
  · intro x y h
    rw [hf.per x y (h.of_dvd (prod_dvd_prod_of_subset _ _ _ subset_union_left)),
        hg.per x y (h.of_dvd (prod_dvd_prod_of_subset _ _ _ subset_union_right))]
  · split_ifs with he
    · subst u
      rw [union_idempotent, energy, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.1.pos.ne')]
      simp only [pow_two]
    · rw [mul_zero]; exact orthogonal hp he hf hg
  · split
    · exact energy_nonneg _ _
    · exact le_rfl

/-- Second moment bound for a sum of centered tests on small squarefree moduli. -/
theorem synthesis {S : Finset (Finset ℕ)} {Q M : ℕ} (hq : 1 ≤ Q) (hm : Q^8 ≤ M)
    (hs : ∀ s ∈ S, Primes s ∧ md s ≤ Q) (f : Finset ℕ → ℕ → ℝ)
    (hf : ∀ s ∈ S, Centered s (f s)) :
    ∑ m ∈ Icc 1 M, (∑ s ∈ S, f s m)^2 ≤
      3 * M * ∑ s ∈ S, (∑ x ∈ range (md s), (f s x)^2) / (md s : ℝ) := by
  let E := ∑ s ∈ S, energy s (f s)
  have he : 0 ≤ E := sum_nonneg fun _ _ => energy_nonneg _ _
  let K := (Q : ℝ) * E
  have hk : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) he
  have point (s) (h : s ∈ S) (i : ℕ) : (f s i)^2 ≤ K := by
    have hp := (hs s h).1.pos
    calc
      _ = (f s (i % md s))^2 := by rw [(hf s h).per i _ (Nat.mod_modEq _ _).symm]
      _ ≤ ∑ x ∈ range (md s), (f s x)^2 :=
        single_le_sum (f := fun x => (f s x)^2) (fun _ _ => sq_nonneg _)
          (mem_range.mpr (Nat.mod_lt i hp))
      _ = md s * energy s (f s) := (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')).symm
      _ ≤ K := mul_le_mul (Nat.cast_le.mpr (hs s h).2)
        (single_le_sum (f := fun u => energy u (f u)) (fun _ _ => energy_nonneg _ _) h)
        (energy_nonneg _ _) (Nat.cast_nonneg _)
  have hpair (s) (h : s ∈ S) (u) (hu : u ∈ S) (i : ℕ) : f s i * f u i ≤ K := by
    nlinarith only [point s h i, point u hu i, sq_nonneg (f s i - f u i)]
  have herr : (S.card : ℝ) * (S.card * ((Q : ℝ)^2 * K)) ≤ M * E := calc
    _ ≤ (Q : ℝ) * (Q * ((Q : ℝ)^2 * K)) := by gcongr <;> exact prime_sets_card hs
    _ = (Q : ℝ)^5 * E := by dsimp only [K]; ring
    _ ≤ M * E := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.pow_le_pow_right hq (show 5 ≤ 8 by decide)).trans hm) he
  have hrow (s) (h : s ∈ S) : ∑ i ∈ range (M+1), ∑ u ∈ S, f s i * f u i ≤
      ((M+1 : ℕ) : ℝ) * energy s (f s) + S.card * ((Q : ℝ)^2 * K) := by
    rw [sum_comm]
    refine (sum_le_sum (fun u hu => pair (hs s h) (hs u hu) f (hf s h) (hf u hu)
      hk (hpair s h u hu) (M+1))).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos h, sum_const, nsmul_eq_mul]
  have hsub : Icc 1 M ⊆ range (M+1) := fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
  change _ ≤ 3 * M * E
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  simp_rw [pow_two, sum_mul_sum]
  rw [sum_comm]
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hm1 : 1 ≤ M := (pow_pos (show 0 < Q from hq) 8).trans_le hm
  have hm1' : (1 : ℝ) ≤ M := by exact_mod_cast hm1
  change (M + 1 : ℝ) * E + _ ≤ _
  linarith only [herr, mul_le_mul_of_nonneg_right hm1' he]

private lemma weighted_synthesis {S : Finset (Finset ℕ)} {Q M : ℕ} (hq : 1 ≤ Q) (hm : Q^8 ≤ M)
    (hs : ∀ s ∈ S, Primes s ∧ md s ≤ Q) (f : Finset ℕ → ℕ → ℝ)
    (hf : ∀ s ∈ S, Centered s (f s)) (a : ℕ → ℝ) {C : ℝ} (ha : ∀ i ≤ M, |a i| ≤ C) :
    (∑ i ∈ Icc 1 M, a i * ∑ s ∈ S, f s i)^2 ≤
      3 * (C * M)^2 * ∑ s ∈ S, energy s (f s) := by
  have h : ∑ i ∈ Icc 1 M, a i ^ 2 ≤ M * C^2 := by
    refine (sum_le_card_nsmul _ _ (C^2) ?_).trans_eq ?_
    · intro i hi
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha i (mem_Icc.mp hi).2) 2
    · simp [nsmul_eq_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  calc
    _ ≤ (M * C^2) * (3 * M * ∑ s ∈ S, energy s (f s)) :=
      mul_le_mul h (synthesis hq hm hs f hf) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Schur's estimate for a symmetric matrix with bounded absolute row sums. -/
private lemma schur (d : ℕ) (k : ℕ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ n, ∑ x ∈ range d, |k (n*x)| ≤ A) (g : ℕ → ℝ) :
    ∑ n ∈ range d, (∑ x ∈ range d, g x * k (x*n))^2 ≤ A^2 * ∑ x ∈ range d, (g x)^2 := by
  have row (n : ℕ) : (∑ x ∈ range d, g x * k (x*n))^2 ≤
      A * ∑ x ∈ range d, (g x)^2 * |k (x*n)| := by
    have hw : ∑ x ∈ range d, |k (x*n)| ≤ A := by simpa only [Nat.mul_comm n] using h n
    have hn (x : ℕ) : 0 ≤ (g x)^2 * |k (x*n)| := mul_nonneg (sq_nonneg _) (abs_nonneg _)
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range d) (f := fun x => |k (x*n)|)
      (g := fun x => (g x)^2 * |k (x*n)|) (fun _ _ => abs_nonneg _) (fun x _ => hn x) ?_).trans
      (mul_le_mul_of_nonneg_right hw (sum_nonneg fun x _ => hn x))
    intro x _
    rw [mul_pow, mul_left_comm |k (x*n)|, ← sq, sq_abs]
  refine (sum_le_sum (fun n _ => row n)).trans ?_
  rw [← mul_sum, sum_comm, pow_two A, mul_assoc A A]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, mul_comm A]
  exact mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)

private def dual (s : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ range (md s), g x * (f (x*n) / (md s : ℝ))

private lemma dual_center {s : Finset ℕ} {f : ℕ → ℝ} (hs : Primes s) (hf : Test s f) (g : ℕ → ℝ) :
    Centered s (dual s f g) := by
  refine Centered.sum (range (md s)) (g := fun x n => g x * (f (x*n) / (md s : ℝ))) ?_
  intro x _
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using
    (hf.dilate hs x).scale (g x / (md s : ℝ))

private lemma dual_energy {s : Finset ℕ} {f : ℕ → ℝ} (hs : Primes s) (hf : Test s f)
    {A : ℝ} (ha : 0 ≤ A) (hl : ∑ x ∈ range (md s), |f x| ≤ A * md s) (g : ℕ → ℝ) :
    energy s (dual s f g) ≤ A^2 * energy s g := by
  have row (n : ℕ) : ∑ x ∈ range (md s), |f (n*x) / (md s : ℝ)| ≤ A := by
    simp_rw [abs_div, Nat.abs_cast, ← sum_div]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hs.pos : (0 : ℝ) < md s)).mpr
    by_cases hn : (md s).Coprime n
    · have he := Sift.affine_sum hs.pos hn 0 (fun x => |f x|)
        (fun _ _ h => congrArg abs (hf.center.per _ _ h))
      simpa only [zero_add] using he.trans_le hl
    · have hz (x : ℕ) : f (n*x) = 0 := hf.unit _ fun h => hn (Nat.coprime_mul_iff_right.mp h).1
      simp only [hz, abs_zero, sum_const_zero]
      exact mul_nonneg ha (Nat.cast_nonneg _)
  unfold energy
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (schur (md s) (fun t => f t / (md s : ℝ)) ha row g)
    (Nat.cast_nonneg _)

private lemma dual_pairing (s : Finset ℕ) (f g b : ℕ → ℝ) (I : Finset ℕ)
    (hg : ∀ x, g x = ∑ n ∈ I, b n * f (n*x)) :
    energy s g = ∑ n ∈ I, b n * dual s f g n := by
  unfold energy dual
  rw [sum_div]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = g x * (∑ n ∈ I, b n * f (n*x)) / (md s : ℝ) := by rw [← hg, pow_two]
    _ = _ := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun n _ => ?_
      rw [Nat.mul_comm n x]
      ring

/-- Bilinear estimate by two applications of synthesis, with duality on each period. -/
theorem bilinear {S : Finset (Finset ℕ)} {Q M N : ℕ} (hq : 1 ≤ Q) (hm : Q^8 ≤ M) (hn : Q^8 ≤ N)
    (hs : ∀ s ∈ S, Primes s ∧ md s ≤ Q) (f : Finset ℕ → ℕ → ℝ)
    (hf : ∀ s ∈ S, Test s (f s)) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : ∀ s ∈ S, ∑ x ∈ range (md s), |f s x| ≤ A * md s)
    (a b : ℕ → ℝ) (hua : ∀ i ≤ M, |a i| ≤ 1) (hub : ∀ i ≤ N, |b i| ≤ B) :
    |∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, a m * b n * (∑ s ∈ S, f s (m*n))| ≤
      10 * A * B * M * N := by
  let g (s : Finset ℕ) (x : ℕ) := ∑ n ∈ Icc 1 N, b n * f s (n*x)
  have hg (s) (h : s ∈ S) : Centered s (g s) :=
    Centered.sum (Icc 1 N) (g := fun n x => b n * f s (n*x))
      fun n _ => ((hf s h).dilate (hs s h).1 n).scale (b n)
  let u (s : Finset ℕ) := dual s (f s) (g s)
  have hu (s) (h : s ∈ S) : Centered s (u s) := dual_center (hs s h).1 (hf s h) (g s)
  let E := ∑ s ∈ S, energy s (g s)
  have he : 0 ≤ E := sum_nonneg fun _ _ => energy_nonneg _ _
  have heq : E = ∑ n ∈ Icc 1 N, b n * ∑ s ∈ S, u s n := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => dual_pairing s (f s) (g s) b (Icc 1 N) (fun _ => rfl)
  have hsch : ∑ s ∈ S, energy s (u s) ≤ A^2 * E := by
    dsimp only [E]
    rw [mul_sum]
    exact sum_le_sum fun s h => dual_energy (hs s h).1 (hf s h) ha (hl s h) (g s)
  have hE : E ≤ 3 * (B * N)^2 * A^2 := by
    rcases he.eq_or_lt with hzero | hpos
    · rw [← hzero]; positivity
    apply le_of_mul_le_mul_left _ hpos
    calc
      E * E = (∑ n ∈ Icc 1 N, b n * ∑ s ∈ S, u s n)^2 := by rw [← heq, pow_two]
      _ ≤ 3 * (B * N)^2 * ∑ s ∈ S, energy s (u s) := weighted_synthesis hq hn hs u hu b hub
      _ ≤ 3 * (B * N)^2 * (A^2 * E) := mul_le_mul_of_nonneg_left hsch (by positivity)
      _ = _ := by ring
  have hsum : (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, a m * b n * (∑ s ∈ S, f s (m*n))) =
      ∑ m ∈ Icc 1 M, a m * ∑ s ∈ S, g s m := by
    refine sum_congr rfl fun m _ => ?_
    dsimp only [g]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.mul_comm n m, ← mul_sum, mul_assoc]
  rw [hsum]
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ 3 * ((1 : ℝ) * M)^2 * E := weighted_synthesis hq hm hs g hg a hua
    _ ≤ 3 * ((1 : ℝ) * M)^2 * (3 * (B * N)^2 * A^2) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (3 * A * B * M * N)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end Erdos5.Av
