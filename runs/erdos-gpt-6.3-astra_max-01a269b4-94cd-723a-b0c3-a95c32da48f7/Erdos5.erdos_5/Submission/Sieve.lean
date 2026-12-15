import Submission.SieveMass

/-!
# An upper sieve for several forbidden residue classes

At each prime take the centered local factor which is `-1` on the forbidden
classes and `k / (p - k)` on the rest. Products indexed by distinct squarefree
divisors are orthogonal over a full period. We can bound the number of survivors
by the second moment of a sum of these products over small divisors.
-/

open Finset Real

namespace Erdos5.Sift

/-- Enumerate the residues in the order of an invertible affine transformation. -/
lemma affine_sum {p w : ℕ} (hp : 0 < p) (hw : p.Coprime w) (a : ℕ) (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, x ≡ y [MOD p] → f x = f y) :
    ∑ i ∈ range p, f (a + w*i) = ∑ i ∈ range p, f i := by
  let g := fun i => (a + w*i) % p
  have gi : Set.InjOn g (range p) := by
    intro x hx y hy h
    have he : a + w*x ≡ a + w*y [MOD p] := h
    exact (Nat.ModEq.cancel_left_of_coprime hw (Nat.ModEq.rfl.add_left_cancel he)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hsub : (range p).image g ⊆ range p := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have he := eq_of_subset_of_card_le hsub (card_image_iff.mpr gi).ge
  exact (sum_congr rfl (fun i _ => hf _ (g i) (Nat.mod_modEq _ _).symm)).trans
    ((sum_image gi (f := f)).symm.trans (congrArg (fun s => ∑ i ∈ s, f i) he))

private lemma sum_chunks (m n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*n), f i = ∑ i ∈ range n, ∑ j ∈ range m, f (j + m*i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp [add_comm]

private lemma add_cycle (i a w : ℕ) : a + w*i ≡ a [MOD w] := by
  simp

private theorem prod_period {F : Finset ℕ} (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ F, ∀ x y : ℕ, x ≡ y [MOD p] → f p x = f p y)
    (x y : ℕ) (h : x ≡ y [MOD ∏ p ∈ F, p]) :
    ∏ p ∈ F, f p x = ∏ p ∈ F, f p y := by
  exact prod_congr rfl fun p hp => hf p hp x y (h.of_dvd (dvd_prod_of_mem _ hp))

/-- Full-period independence for functions on distinct prime moduli. -/
theorem crt_sum {F : Finset ℕ} (hF : ∀ p ∈ F, Nat.Prime p) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ F, ∀ x y : ℕ, x ≡ y [MOD p] → f p x = f p y) :
    ∑ i ∈ range (∏ p ∈ F, p), ∏ p ∈ F, f p i = ∏ p ∈ F, ∑ i ∈ range p, f p i := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hp ih =>
    have hq (q) (hq : q ∈ F) := hF q (mem_insert_of_mem hq)
    have hqf (q) (hq : q ∈ F) := hf q (mem_insert_of_mem hq)
    have hprime := hF p (mem_insert_self ..)
    have hco : p.Coprime (∏ q ∈ F, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq' => ?_
      exact (Nat.coprime_primes hprime (hq q hq')).mpr (by rintro rfl; contradiction)
    simp only [prod_insert hp]
    rw [mul_comm p, sum_chunks, sum_comm, ← ih hq hqf, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← affine_sum hprime.pos hco j _ (hf p (mem_insert_self ..)), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [prod_period f hqf _ _ (add_cycle i j (∏ q ∈ F, q))]

private lemma partial_period {q : ℕ} {v : ℝ} (hq : 0 < q) (f : ℕ → ℝ)
    (hper : ∀ x y : ℕ, x ≡ y [MOD q] → f x = f y) (hn : ∀ i, f i ≤ 1)
    (hs : ∑ i ∈ range q, f i = q * v) (hv : 0 ≤ v) (M : ℕ) :
    ∑ i ∈ range M, f i ≤ M * v + q := by
  have he : ∑ i ∈ range (q * (M/q)), f i = (q : ℝ) * ↑(M/q) * v := by
    rw [sum_chunks]
    have hc (i : ℕ) : ∑ j ∈ range q, f (j + q*i) = q * v :=
      (sum_congr rfl (fun j _ => hper _ _ (add_cycle i j q))).trans hs
    simp only [hc, sum_const, card_range, nsmul_eq_mul]
    ring
  nth_rw 1 [← Nat.div_add_mod M q]
  rw [sum_range_add, he]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hv) ?_
  · exact_mod_cast Nat.mul_div_le M q
  · refine (sum_le_card_nsmul _ _ 1 (fun i _ => hn _)).trans ?_
    simpa using Nat.cast_le (α := ℝ) |>.mpr (Nat.mod_lt M hq).le

/-- The unnormalized local second moment is `p * r p`. -/
private structure System (F : Finset ℕ) (r : ℕ → ℝ) (f : ℕ → ℕ → ℝ) : Prop where
  prime : ∀ p ∈ F, Nat.Prime p
  nonneg : ∀ p ∈ F, 0 ≤ r p
  bound : ∀ p ∈ F, ∀ i, |f p i| ≤ 1
  per : ∀ p ∈ F, ∀ x y : ℕ, x ≡ y [MOD p] → f p x = f p y
  mean : ∀ p ∈ F, ∑ i ∈ range p, f p i = 0
  sq : ∀ p ∈ F, ∑ i ∈ range p, f p i * f p i = p * r p

namespace System

variable {F : Finset ℕ} {r : ℕ → ℝ} {f : ℕ → ℕ → ℝ} (H : System F r f)

include H in
private theorem orthog {A B : Finset ℕ} (ha : A ⊆ F) (hb : B ⊆ F) :
    ∑ i ∈ range (∏ p ∈ A ∪ B, p), (∏ p ∈ A, f p i) * ∏ p ∈ B, f p i =
      (↑(∏ p ∈ A ∪ B, p) : ℝ) * (if A = B then ∏ p ∈ A, r p else 0) := by
  let g (p i : ℕ) := (if p ∈ A then f p i else 1) * (if p ∈ B then f p i else 1)
  have hfg (i : ℕ) : (∏ p ∈ A, f p i) * ∏ p ∈ B, f p i = ∏ p ∈ A ∪ B, g p i := by
    simp only [g, prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr (subset_union_left (s₂ := B)),
      inter_eq_right.mpr (subset_union_right (s₁ := A))]
  have hu : A ∪ B ⊆ F := union_subset ha hb
  simp_rw [hfg]
  rw [crt_sum (fun p hp => H.prime p (hu hp)) g (by
    intro p hp x y h; simp only [g, H.per p (hu hp) x y h])]
  split_ifs with he
  · subst B
    rw [union_idempotent, Nat.cast_prod, ← prod_mul_distrib]
    exact prod_congr rfl (fun p hp => by simpa only [g, if_pos hp] using H.sq p (ha hp))
  · rw [mul_zero]
    by_cases h : A ⊆ B
    · obtain ⟨p, hp, hn⟩ := not_subset.mp (show ¬ B ⊆ A from fun hb => he (Subset.antisymm h hb))
      exact prod_eq_zero (mem_union_right _ hp) (by simpa [g, hn, hp] using H.mean p (hb hp))
    · obtain ⟨p, hp, hn⟩ := not_subset.mp h
      exact prod_eq_zero (mem_union_left _ hp) (by simpa [g, hn, hp] using H.mean p (ha hp))

include H in
private lemma pair {A B : Finset ℕ} {D : ℕ} (ha : A ⊆ F) (hb : B ⊆ F)
    (hda : ∏ p ∈ A, p ≤ D) (hdb : ∏ p ∈ B, p ≤ D) (M : ℕ) :
    ∑ i ∈ range M, (∏ p ∈ A, f p i) * ∏ p ∈ B, f p i ≤
      M * (if A = B then ∏ p ∈ A, r p else 0) + (D : ℝ)^2 := by
  have hu : A ∪ B ⊆ F := union_subset ha hb
  have pos (T : Finset ℕ) (ht : T ⊆ F) : 0 < ∏ p ∈ T, p :=
    prod_pos fun p hp => (H.prime p (ht hp)).pos
  have hq : ∏ p ∈ A ∪ B, p ≤ D^2 := calc
    _ ≤ (∏ p ∈ A ∪ B, p) * ∏ p ∈ A ∩ B, p :=
      Nat.le_mul_of_pos_right _ (pos _ (inter_subset_left.trans ha))
    _ ≤ D^2 := by rw [prod_union_inter, pow_two]; exact Nat.mul_le_mul hda hdb
  refine (partial_period (pos _ hu) _ ?_ ?_ (H.orthog ha hb) ?_ M).trans
    (add_le_add le_rfl (by exact_mod_cast hq))
  · intro x y h
    rw [prod_period f (fun p hp => H.per p (ha hp)) _ _
      (h.of_dvd (prod_dvd_prod_of_subset _ _ _ subset_union_left)),
        prod_period f (fun p hp => H.per p (hb hp)) _ _
      (h.of_dvd (prod_dvd_prod_of_subset _ _ _ subset_union_right))]
  · intro i
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_prod, abs_prod]
    exact mul_le_one₀ (prod_le_one (fun _ _ => abs_nonneg _) fun p hp => H.bound _ (ha hp) _)
      (prod_nonneg fun _ _ => abs_nonneg _) (prod_le_one (fun _ _ => abs_nonneg _)
        fun p hp => H.bound _ (hb hp) _)
  · split
    · exact prod_nonneg fun p hp => H.nonneg _ (ha hp)
    · exact le_rfl

include H in
private theorem moment {D : ℕ} {S : Finset (Finset ℕ)}
    (hs : ∀ A ∈ S, A ⊆ F ∧ (∏ p ∈ A, p) ≤ D) (M : ℕ) :
    ∑ i ∈ range M, (∑ A ∈ S, ∏ p ∈ A, f p i)^2 ≤
      M * (∑ A ∈ S, ∏ p ∈ A, r p) + (D : ℝ)^4 := by
  have hc : S.card ≤ D := by
    have hin : Set.MapsTo (fun A : Finset ℕ => ∏ p ∈ A, p) S (Icc 1 D) := by
      intro A hA
      obtain ⟨ha, hd⟩ := hs A hA
      exact mem_Icc.mpr ⟨prod_pos fun p hp => (H.prime p (ha hp)).pos, hd⟩
    have hcard := card_le_card_of_injOn _ hin (by
      intro A hA B hB he
      have h := congrArg Nat.primeFactors he
      exact (Nat.primeFactors_prod fun p hp => H.prime p ((hs A hA).1 hp)).symm.trans
        (h.trans (Nat.primeFactors_prod fun p hp => H.prime p ((hs B hB).1 hp))))
    simpa using hcard
  simp_rw [pow_two, sum_mul_sum]
  rw [sum_comm]
  have ha (A) (hA : A ∈ S) :
      ∑ i ∈ range M, ∑ B ∈ S, (∏ p ∈ A, f p i) * ∏ p ∈ B, f p i ≤
        M * (∏ p ∈ A, r p) + S.card * (D : ℝ)^2 := by
    rw [sum_comm]
    refine (sum_le_sum (fun B hB => H.pair (hs A hA).1 (hs B hB).1 (hs A hA).2
      (hs B hB).2 M)).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos hA, sum_const, nsmul_eq_mul]
  refine (sum_le_sum ha).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply add_le_add le_rfl
  have h : (S.card : ℝ) ≤ D := by exact_mod_cast hc
  calc
    _ ≤ (D : ℝ) * (D * (D : ℝ)^2) := by gcongr
    _ = _ := by ring

include H in
private theorem count {D M : ℕ} (hd : 1 ≤ D) (hm : D^4 ≤ M) (V : Finset ℕ)
    (hv : V ⊆ range M) (hu : ∀ i ∈ V, ∀ p ∈ F, f p i = r p) :
    (V.card : ℝ) * (∑ A ∈ F.powerset.filter (fun A => (∏ p ∈ A, p) ≤ D), ∏ p ∈ A, r p) ≤
      2 * M := by
  let S := F.powerset.filter (fun A => (∏ p ∈ A, p) ≤ D)
  let G := ∑ A ∈ S, ∏ p ∈ A, r p
  have hs (A) (hA : A ∈ S) : A ⊆ F ∧ (∏ p ∈ A, p) ≤ D := by simpa [S] using hA
  have hg : 1 ≤ G := by
    have he : ∅ ∈ S := by simp [S, hd]
    simpa only [prod_empty] using single_le_sum (f := fun A : Finset ℕ => ∏ p ∈ A, r p)
      (fun A hA => prod_nonneg fun p hp => H.nonneg p ((hs A hA).1 hp)) he
  have hsq : (V.card : ℝ) * G^2 = ∑ i ∈ V, (∑ A ∈ S, ∏ p ∈ A, f p i)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    exact sum_congr rfl (fun A hA => prod_congr rfl fun p hp => (hu i hi p ((hs A hA).1 hp)).symm)
  have hle : (V.card : ℝ) * G^2 ≤ M * G + (D : ℝ)^4 := by
    rw [hsq]
    exact (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => sq_nonneg _)).trans (H.moment hs M)
  have he : (D : ℝ)^4 ≤ M * G := (show (D : ℝ)^4 ≤ M by exact_mod_cast hm).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hg)
  change (V.card : ℝ) * G ≤ _
  apply (mul_le_mul_iff_left₀ (show 0 < G by linarith)).mp
  nlinarith only [hle, he]

end System

/-- Uniform upper bound for avoiding `k` residues at each sieving prime. -/
theorem sift_bound {F V : Finset ℕ} {R M k : ℕ} (hR : 1 < R) (hk : k ≤ 3)
    (hF : ∀ p ∈ F, Nat.Prime p ∧ 6 < p ∧ p ≤ R) (hm : R^48 ≤ M)
    (hv : V ⊆ range M) (bad : ℕ → ℕ → Prop) [∀ p, DecidablePred (bad p)]
    (hper : ∀ p ∈ F, ∀ x y : ℕ, x ≡ y [MOD p] → (bad p x ↔ bad p y))
    (hcount : ∀ p ∈ F, ((range p).filter (bad p)).card = k)
    (havoids : ∀ i ∈ V, ∀ p ∈ F, ¬bad p i) :
    (V.card : ℝ) ≤ 4 * M * ∏ p ∈ F, (1 - 1 / (p : ℝ)) ^ k := by
  let r (p : ℕ) := (k : ℝ) / ((p : ℝ) - k)
  let f (p i : ℕ) := if bad p i then (-1 : ℝ) else r p
  have hp (p) (h : p ∈ F) : 2 * (k : ℝ) < p := by
    have := (hF p h).2.1
    exact_mod_cast (show 2 * k < p by omega)
  have hsub (p) (h : p ∈ F) : 0 < (p : ℝ) - k := by linarith [hp p h]
  have hn (p) (h : p ∈ F) : 0 ≤ r p := div_nonneg (Nat.cast_nonneg _) (hsub _ h).le
  have hb (p) (h : p ∈ F) : r p ≤ 1 := by
    exact (div_le_one (hsub p h)).mpr (by linarith [hp p h])
  have hres (p) (h : p ∈ F) (a b : ℝ) :
      ∑ i ∈ range p, (if bad p i then a else b) = k * a + ((p : ℝ) - k) * b := by
    rw [← sum_filter_add_sum_filter_not _ (bad p)]
    have hle : k ≤ p := by have := (hF p h).2.1; omega
    have hcard := card_filter_add_card_filter_not (s := range p) (bad p)
    rw [card_range, hcount _ h, add_comm] at hcard
    have hrest : ((range p).filter (fun i => ¬bad p i)).card = p - k := by omega
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← hcount p h, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => if_pos (mem_filter.mp hi).2
    · rw [← Nat.cast_sub hle, ← hrest, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => if_neg (mem_filter.mp hi).2
  have hs : System F r f := by
    refine ⟨fun p h => (hF p h).1, hn, ?_, ?_, ?_, ?_⟩
    · intro p h i
      dsimp only [f]
      split
      · norm_num
      · rw [abs_of_nonneg (hn _ h)]; exact hb p h
    · intro p h x y he
      simp only [f, hper p h x y he]
    · intro p h
      dsimp only [f]
      rw [hres p h]
      dsimp only [r]
      rw [mul_div_cancel₀ _ (hsub p h).ne']
      ring
    · intro p h
      have he (i) : f p i * f p i = if bad p i then 1 else r p * r p := by
        simp only [f]; split <;> ring
      simp_rw [he, hres p h]
      have := hsub p h
      dsimp only [r]
      field_simp
      ring
  have hdl : 1 ≤ R^12 := Nat.one_le_pow _ _ hR.le
  have hdm : (R^12)^4 ≤ M := by simpa only [← pow_mul] using hm
  have hcount' := hs.count hdl hdm V hv (fun i hi p h => if_neg (havoids i hi p h))
  let v := ∏ p ∈ F, (1 - 1 / (p : ℝ))^k
  have hv' : 0 ≤ v := by
    refine prod_nonneg (fun p h => pow_nonneg (sub_nonneg.mpr ?_) _)
    exact div_le_one_of_le₀ (Nat.one_le_cast.mpr (hF p h).1.one_lt.le) (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (mass_lower hR hk hF) (Nat.cast_nonneg (α := ℝ) V.card)
  have h2 := mul_le_mul_of_nonneg_right hcount' hv'
  dsimp only [v, r] at h2
  linarith only [h1, h2]

end Erdos5.Sift
