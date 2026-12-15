import Submission.Residues
import Submission.PairUpper

/-!
# Averaging local factors over parallel lines

For a fixed product of slopes `D`, a line with determinant `k` coprime to `D`
loses a residue at each prime dividing `D*k`. Averaging over such `k` restores
the second power of the usual sifting density, even when `D` has many small
prime factors. The error estimates below only require `D = O(R²)` where
`1 ≤ k ≤ R` is the range being averaged.
-/

noncomputable section
namespace Erdos972.Sieve
open Finset

variable {s t : Finset ℕ} {p q R z D : ℕ}

private def inflate (t : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ p ∈ t, (1 + hit p k / ((p:ℝ)-1))

private def localSum (s t : Finset ℕ) (R : ℕ) :=
  ∑ k ∈ Icc 1 R, sift s (sample k) * inflate t k

private def primesIn (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

private lemma model_nn (hs : primesIn s) : 0 ≤ sift s model :=
  sift_nonneg (fun _ hp => (model_unit hs _ hp).2)

private lemma local_mul (hs : primesIn s) (ht : primesIn t) (hp : p.Prime)
    (hps : p ∉ s) (hpt : p ∉ t) (k : ℕ) :
    sift s (sample (k*p)) * inflate t (k*p) = sift s (sample k) * inflate t k := by
  have h (q : ℕ) (hq : q.Prime) (he : q ≠ p) : hit q (k*p) = hit q k := by
    have hd : ¬ q ∣ p := mt (Nat.prime_dvd_prime_iff_eq hq hp).mp he
    simp [hit,hq.dvd_mul,hd]
  congr 1
  · exact prod_congr rfl fun q hq => congrArg (1 - ·) (h q (hs q hq) (by rintro rfl; contradiction))
  · exact prod_congr rfl fun q hq => congrArg (fun v => 1 + v / ((q:ℝ)-1))
      (h q (ht q hq) (by rintro rfl; contradiction))

private lemma multiples (hs : primesIn s) (ht : primesIn t) (hp : p.Prime)
    (hps : p ∉ s) (hpt : p ∉ t) (R : ℕ) :
    (∑ k ∈ Icc 1 R, hit p k * (sift s (sample k) * inflate t k)) = localSum s t (R/p) := by
  simp only [hit, ite_mul, one_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij' (fun k _ => k*p) (fun k _ => k/p) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk₁ hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp hk₂⟩,dvd_mul_left ..⟩
  · intro k hk
    obtain ⟨hk,hpk⟩ := mem_filter.mp hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk₁ hpk) hp.pos,Nat.div_le_div_right hk₂⟩
  · exact fun _ _ => Nat.mul_div_cancel _ hp.pos
  · exact fun k hk => Nat.div_mul_cancel (mem_filter.mp hk).2
  exact fun k _ => (local_mul hs ht hp hps hpt k).symm

private lemma bare (hs : primesIn s) (R : ℕ) :
    |localSum s ∅ R - R*sift s model| ≤ (2:ℝ)^#s-1 := by
  induction s using Finset.induction_on generalizing R with
  | empty => simp [localSum, inflate, sift, Nat.card_Icc]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self ..)
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hs' : primesIn s := fun q hq => hs _ (mem_insert_of_mem hq)
    have h₁ := ih hs' R
    have h₂ := ih hs' (R/p)
    have h₃ := multiples hs' (t := ∅) (by simp [primesIn]) hp hps (by simp) R
    have h₄ : localSum (insert p s) ∅ R = localSum s ∅ R - localSum s ∅ (R/p) := by
      rw [← h₃,localSum,localSum,← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have e : sift (insert p s) (sample k) = (1-hit p k)*sift s (sample k) := prod_insert hps
      rw [e]; ring
    have h₅ : sift (insert p s) model = (1-(p:ℝ)⁻¹)*sift s model := prod_insert hps
    have h₆ : (↑(R/p:ℕ):ℝ) ≤ R*(p:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hp₀]
      exact_mod_cast Nat.div_mul_le_self _ _
    have h₇ : R*(p:ℝ)⁻¹ < (↑(R/p:ℕ):ℝ)+1 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hp₀, mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ R hp.pos
    have h₈ := model_nn hs'
    have h₉ := sift_le_one (model_unit hs')
    rw [h₄,h₅,card_insert_of_notMem hps,pow_succ]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₉,
      mul_le_mul_of_nonneg_right h₆ h₈,mul_le_mul_of_nonneg_right h₇.le h₈]

private def mainProd (t : Finset ℕ) := ∏ p ∈ t, (1 + 1 / ((p:ℝ)*(p-1)))
private def errProd (t : Finset ℕ) := ∏ p ∈ t, (p:ℝ)/(p-1)

private lemma local_bound (hs : primesIn s) (ht : primesIn t) (hd : Disjoint s t) (R : ℕ) :
    localSum s t R ≤ R*sift s model*mainProd t + 2^#s*errProd t := by
  induction t using Finset.induction_on generalizing R with
  | empty =>
    simp only [mainProd,errProd,prod_empty,mul_one]
    linarith only [(abs_le.mp (bare hs R)).2]
  | @insert p t hpt ih =>
    obtain ⟨hps,hd'⟩ := disjoint_insert_right.mp hd
    have hp := ht p (mem_insert_self ..)
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp₀ : 0 < (p:ℝ) := by linarith
    have hp₁ : 0 < (p:ℝ)-1 := by linarith
    have ht' : primesIn t := fun q hq => ht _ (mem_insert_of_mem hq)
    have h₁ := ih ht' hd' R
    have h₂ := ih ht' hd' (R/p)
    have h₃ := multiples hs ht' hp hps hpt R
    have h₄ : localSum s (insert p t) R = localSum s t R + localSum s t (R/p)/((p:ℝ)-1) := by
      rw [← h₃,localSum,localSum,sum_div,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [inflate,prod_insert hpt,inflate]
      ring
    have h₅ : (↑(R/p:ℕ):ℝ) ≤ (R:ℝ)/p := by
      rw [le_div_iff₀ hp₀]
      exact_mod_cast Nat.div_mul_le_self _ _
    have h₆ : 0 ≤ mainProd t := by
      apply prod_nonneg
      intro q hq
      have : (2:ℝ) ≤ q := by exact_mod_cast (ht' _ hq).two_le
      have : 0 < (q:ℝ)-1 := by linarith
      positivity
    have h₇ : mainProd (insert p t) = (1+1/((p:ℝ)*(p-1)))*mainProd t := prod_insert hpt
    have h₈ : errProd (insert p t) = ((p:ℝ)/(p-1))*errProd t := prod_insert hpt
    rw [h₄,h₇,h₈]
    refine (add_le_add h₁ (div_le_div_of_nonneg_right h₂ hp₁.le)).trans ?_
    refine (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ (model_nn hs)) h₆) _) hp₁.le)).trans ?_
    exact le_of_eq (by field_simp; ring)

private lemma mainProd_le (ht : ∀ p ∈ t, 5 ≤ p ∧ p ≤ R) : mainProd t ≤ 2 := by
  have hb (n : ℕ) (hn : 2 ≤ n) : mainProd (Icc 3 n) ≤ 2*((n:ℝ)-1)/n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [mainProd]
    | succ n hn ih =>
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hn₀ : 0 < (n:ℝ) := by linarith
      unfold mainProd at *
      rw [prod_Icc_succ_top (by omega : 3 ≤ n+1)]
      push_cast
      rw [add_sub_cancel_right]
      refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
      field_simp
      linarith
  let r := R+2
  have hr : 2 ≤ r := by unfold r; omega
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hs : t ⊆ Icc 3 r := fun p hp => mem_Icc.mpr ⟨by linarith [(ht p hp).1],
    (ht p hp).2.trans (Nat.le_add_right ..)⟩
  have hu (p : ℕ) (hp : p ∈ Icc 3 r) : 1 ≤ 1+1/((p:ℝ)*(p-1)) := by
    have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have h' : 0 < (p:ℝ)-1 := by linarith
    exact le_add_of_nonneg_right (by positivity)
  refine (prod_le_prod_of_subset_of_one_le hs (fun p hp => zero_le_one.trans (hu p (hs hp)))
    (fun p hp _ => hu p hp)).trans ((hb r hr).trans ?_)
  rw [div_le_iff₀ hr']
  linarith

private lemma errProd_nonneg (ht : primesIn t) : 0 ≤ errProd t := by
  apply prod_nonneg
  intro p hp
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (ht p hp).one_le))

private lemma errProd_sq (hR : 1 ≤ R) (ht : ∀ p ∈ t, Nat.Prime p ∧ 5 ≤ p ∧ p ≤ R) :
    (errProd t)^2 ≤ R := by
  induction t using Finset.strongInductionOn generalizing R with
  | _ t ih =>
    obtain ht₀ | ht₀ := t.eq_empty_or_nonempty
    · simpa [ht₀,errProd] using (show (1:ℝ) ≤ R by exact_mod_cast hR)
    let p := t.max' ht₀
    have hp : p ∈ t := max'_mem ..
    obtain ⟨hp',hp₅,hpR⟩ := ht p hp
    have hh : ∀ q ∈ t.erase p, Nat.Prime q ∧ 5 ≤ q ∧ q ≤ p-2 := by
      intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      obtain ⟨hq',hq₅,_⟩ := ht q hq
      have hqp : q ≤ p := le_max' t q hq
      obtain ⟨u,hu⟩ := hp'.odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩ := hq'.odd_of_ne_two (by omega)
      exact ⟨hq',hq₅,by omega⟩
    have h₁ := ih (t.erase p) (erase_ssubset hp) (by omega : 1 ≤ p-2) hh
    have he : errProd t = (p:ℝ)/(p-1)*errProd (t.erase p) := (mul_prod_erase t _ hp).symm
    have hp₀ : (5:ℝ) ≤ p := by exact_mod_cast hp₅
    have hp₁ : 0 < (p:ℝ)-1 := by linarith
    rw [he,mul_pow]
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans
      (le_trans ?_ (by exact_mod_cast hpR : (p:ℝ) ≤ R))
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
    field_simp
    linarith

private lemma div_count (hs : primesIn s) (hD : 0 < D) (hd : ∀ p ∈ s, p ∣ D) :
    (256:ℝ)^#s ≤ 256^256 * D := by
  let u := s.filter (· < 256)
  have hu : u ⊆ s := filter_subset _ _
  have h₁ : #u ≤ 256 := (card_le_card (show u ⊆ range 256 from
    fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range 256).le
  have h₂ : (256:ℝ)^#(s \ u) ≤ D := by
    rw [← prod_const]
    refine (prod_le_prod (f := fun _ : ℕ => (256:ℝ)) (s := s \ u) (fun _ _ => by positivity) (g := fun p => (p:ℝ)) ?_).trans ?_
    · intro p hp
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
      exact_mod_cast (le_of_not_gt (fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)) : 256 ≤ p)
    rw [← Nat.cast_prod (R := ℝ) (fun p : ℕ => p)]
    exact_mod_cast Nat.le_of_dvd hD (prod_prime_dvd
      (fun _ h => hs _ (mem_sdiff.mp h).1) (fun _ h => hd _ (mem_sdiff.mp h).1))
  rw [← card_sdiff_add_card_eq_card hu,add_comm,pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) h₁) h₂ (by positivity) (by positivity)

private lemma local_mean {B : ℕ} (hD : 0 < D) (hR : 1 ≤ R)
    (hDR : D ≤ B*R^2) (hs : primesIn s) (hd : ∀ p ∈ s, p ∣ D)
    (ht : ∀ p ∈ t, Nat.Prime p ∧ 5 ≤ p ∧ p ≤ R) (hj : Disjoint s t) :
    localSum s t R ≤ (2+4^256*(B:ℝ))*R*sift s model := by
  have ht' : primesIn t := fun p hp => (ht p hp).1
  have hv : (2:ℝ)^#s ≤ 4^#s*sift s model := by
    rw [sift, ← prod_const, ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => by norm_num) fun p hp => by linarith [model_le_half (hs p hp)]
  have h₁ : (4:ℝ)^#s*errProd t ≤ 4^256*B*R := by
    have he := errProd_sq hR ht
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (errProd_nonneg ht'))
      (by positivity) (by decide : 4 ≠ 0)).mp
    have he' := pow_le_pow_left₀ (sq_nonneg _) he 2
    have hdiv := div_count hs hD hd
    have hDB : (D:ℝ) ≤ B^4*(R:ℝ)^2 := by
      exact_mod_cast hDR.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 4 ≠ 0) B))
    rw [mul_pow, ← pow_mul, mul_comm #s, pow_mul, show (4:ℝ)^4 = 256 by norm_num,
      show (4:ℕ) = 2*2 by rfl, pow_mul]
    exact (mul_le_mul hdiv he' (by positivity) (by positivity)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDB (by positivity : (0:ℝ) ≤ 256^256)) (sq_nonneg _)).trans
      (le_of_eq (by ring)))
  have h₂ := mul_le_mul_of_nonneg_right hv (errProd_nonneg ht')
  have h₃ := mul_le_mul_of_nonneg_right h₁ (model_nn hs)
  have h₄ := mul_le_mul_of_nonneg_left (mainProd_le (t := t) (R := R) (fun p hp => (ht p hp).2))
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (model_nn hs))
  linarith only [local_bound hs ht' hj R,h₂,h₃,h₄]

private lemma big_upper (hz : 1 ≤ z) : sift (big z) model * Real.log z ≤ 4 := by
  have hb : big z ⊆ z.primesLE := filter_subset _ _
  let t := z.primesLE \ big z
  have h₁ : t ⊆ Icc 2 4 := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    refine mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE h, ?_⟩
    by_contra! h₅
    exact h' (mem_filter.mpr ⟨h,h₅⟩)
  have he : sift (Icc 2 4) model = 1/4 := by
    rw [show Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
    norm_num [sift,model]
  have h₂ : 1/4 ≤ sift t model := by
    rw [← he]
    refine prod_le_prod_of_subset_of_le_one h₁ (fun p hp => ?_) (fun p _ _ => ?_)
    · have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by linarith [(mem_Icc.mp hp).1])
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
    · exact sub_le_self _ (by unfold model; positivity)
  have h₃ : sift t model * sift (big z) model = sift z.primesLE model := prod_sdiff hb
  have h₄ := mul_le_mul_of_nonneg_right h₂ (model_nn (s := big z)
    (fun _ hp => (mem_big.mp hp).2.1))
  rw [h₃] at h₄
  linarith only [sift_upper hz, mul_le_mul_of_nonneg_right h₄ (Real.log_nonneg
    (show (1:ℝ) ≤ z by exact_mod_cast hz))]

lemma loss_nn (z D : ℕ) : 0 ≤ sift (big z) (loss D) := by
  refine sift_nonneg fun p hp => ?_
  unfold loss
  split <;> linarith [model_le_half (mem_big.mp hp).2.1]

private def fixedPrimes (z D : ℕ) := (big z).filter fun p => p ∣ D
private def movingPrimes (z D R : ℕ) := (big z).filter fun p => ¬p ∣ D ∧ p ≤ R

private lemma local_comp {k : ℕ} (hk : k ∈ Icc 1 R) (hc : D.Coprime k) (z : ℕ) :
    sift (big z) (loss (D*k)) * sift (fixedPrimes z D) model ≤
      sift (big z) model ^ 2 * (sift (fixedPrimes z D) (sample k) * inflate (movingPrimes z D R) k) := by
  have he : sift (fixedPrimes z D) (sample k) = 1 := by
    refine prod_eq_one fun p hp => ?_
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    have hp₀ := (mem_big.mp hp).2.1
    have hpk : ¬p ∣ k := fun h => hp₀.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd h)
    simp [sample,hit,hpk]
  rw [he,one_mul]
  unfold fixedPrimes movingPrimes sift inflate
  rw [prod_filter,prod_filter,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod ?_ ?_
  · intro p hp
    have h := model_le_half (mem_big.mp hp).2.1
    have hp₀ : 0 ≤ 1-loss (D*k) p := by unfold loss; split <;> linarith
    exact mul_nonneg hp₀ (by split <;> linarith)
  intro p hp
  obtain ⟨_,hp',hp₅⟩ := mem_big.mp hp
  have hp₅' : (5:ℝ) ≤ p := by exact_mod_cast hp₅
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hp₁ : 0 < (p:ℝ)-1 := by linarith
  by_cases hd : p ∣ D
  · simp [loss,hp'.dvd_mul,hd,sq]
  by_cases hpk : p ∣ k
  · have hpr := (Nat.le_of_dvd (mem_Icc.mp hk).1 hpk).trans (mem_Icc.mp hk).2
    simp [loss,hp'.dvd_mul,hd,hpk,hpr,model,hit]
    field_simp
    exact le_of_eq (by ring)
  simp [loss,hp'.dvd_mul,hd,hpk,hit]
  nlinarith [sq_nonneg (model p)]

/-- The loss at primes dividing the fixed slopes is cancelled by coprimality of the
moving determinant. The implied constant is independent of all factorisations. -/
theorem line_mean {B : ℕ} (hD : 0 < D) (hR : 1 ≤ R) (hDR : D ≤ B*R^2) (hz : 1 ≤ z) :
    (∑ k ∈ Icc 1 R with D.Coprime k, sift (big z) (loss (D*k))) * (Real.log z)^2 ≤
      16*(2+4^256*(B:ℝ))*R := by
  let s := fixedPrimes z D
  let t := movingPrimes z D R
  have hs : primesIn s := fun p hp => (mem_big.mp (mem_filter.mp hp).1).2.1
  have hd : ∀ p ∈ s, p ∣ D := fun _ hp => (mem_filter.mp hp).2
  have ht : ∀ p ∈ t, Nat.Prime p ∧ 5 ≤ p ∧ p ≤ R := by
    intro p hp
    have hh := (mem_big.mp (mem_filter.mp hp).1).2
    exact ⟨hh.1,hh.2,(mem_filter.mp hp).2.2⟩
  have hj : Disjoint s t := disjoint_left.mpr fun p hp ht => (mem_filter.mp ht).2.1 (hd p hp)
  have hh : 0 < sift s model := prod_pos fun p hp => by linarith [model_le_half (hs _ hp)]
  have hu : (∑ k ∈ Icc 1 R with D.Coprime k, sift (big z) (loss (D*k))) * sift s model ≤
      sift (big z) model ^ 2 * localSum s t R := by
    rw [sum_mul, localSum, mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset (D.Coprime ·)
      (Icc 1 R)) (fun k _ _ => ?_))
    · intro k hk
      exact local_comp (mem_filter.mp hk).1 (mem_filter.mp hk).2 z
    · apply mul_nonneg (sq_nonneg _)
      refine mul_nonneg (sift_nonneg fun p _ => (sample_unit k p).2) (prod_nonneg ?_)
      intro p hp
      have h : (5:ℝ) ≤ p := by exact_mod_cast (ht p hp).2.1
      have h' : 0 ≤ hit p k := (sample_unit k p).1
      exact add_nonneg zero_le_one (div_nonneg h' (by linarith))
  have h₁ := hu.trans (mul_le_mul_of_nonneg_left (local_mean hD hR hDR hs hd ht hj) (sq_nonneg _))
  rw [← mul_assoc] at h₁
  have h₂ := (le_of_mul_le_mul_right h₁ hh)
  have h₃ := pow_le_pow_left₀ (mul_nonneg (model_nn (s := big z)
    (fun _ hp => (mem_big.mp hp).2.1)) (Real.log_nonneg (by exact_mod_cast hz))) (big_upper hz) 2
  rw [mul_pow] at h₃
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (Real.log z)),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (2+4^256*(B:ℝ))*R by positivity)]

end Erdos972.Sieve
