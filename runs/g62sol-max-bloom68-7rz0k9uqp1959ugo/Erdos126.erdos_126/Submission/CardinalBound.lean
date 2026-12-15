import Submission.PrimePowers
import Submission.CongruenceCount

/-!
# A cubic bound in terms of the number of supporting primes

Use the maximum projective height `D` of a pair. Each element has a large height
relative to at least one diameter endpoint. At least one prime then accounts
for a significant part of that height in the reduced sum with the endpoint.
The elements in each such cluster have a large common congruence in their
prime-free parts. Comparing reduced differences and sums over a cluster bounds
its cardinality independently of `D`.
-/

namespace Erdos126

open Finset
open scoped BigOperators

private theorem log_factorization_on {n : ℕ} (S : Finset ℕ) (h : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  refine sum_subset h fun p _ hp => ?_
  have hz : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
  simp [hz]

private theorem partial_log_factorization_le (n : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [log_factorization_on (S ∪ n.primeFactors) subset_union_right]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- The excess of the total logarithmic `p`-weight of the reduced differences
above that of the reduced sums. We use ordered pairs throughout. -/
private noncomputable def score (B : Finset ℕ) (p : ℕ) : ℝ :=
  ((∑ z ∈ B.offDiag, ((normDiff z.1 z.2).factorization p : ℝ)) -
    (∑ z ∈ B.offDiag, ((normSum z.1 z.2).factorization p : ℝ))) * Real.log p

/-- If `S` supports the reduced sums, the total excess is nonpositive by
prime factorization and the pointwise comparison of difference with sum. -/
private theorem sum_score_nonpos (B S : Finset ℕ) (hB : ∀ b ∈ B, 0 < b)
    (hsupport : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (normSum a b).primeFactors ⊆ S) :
    ∑ p ∈ S, score B p ≤ 0 := by
  calc
    _ = ∑ z ∈ B.offDiag,
        ((∑ p ∈ S, ((normDiff z.1 z.2).factorization p : ℝ) * Real.log p) -
          (∑ p ∈ S, ((normSum z.1 z.2).factorization p : ℝ) * Real.log p)) := by
      simp_rw [score, sub_mul, sum_mul, sum_sub_distrib]
      congr 1 <;> exact sum_comm
    _ ≤ 0 := by
      apply sum_nonpos
      intro z hz
      obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hz
      rw [← log_factorization_on S (hsupport z.1 ha z.2 hb hne)]
      apply sub_nonpos.mpr
      refine (partial_log_factorization_le _ S).trans (Real.log_le_log ?_ ?_)
      · exact_mod_cast normDiff_pos (hB _ ha) (hB _ hb) hne
      · exact_mod_cast (normDiff_lt_normSum (hB _ ha) (hB _ hb)).le

private theorem factorization_le_log {p n d : ℕ} (hp : p.Prime) (hn : 0 < n) (hnd : n ≤ d) :
    n.factorization p ≤ Nat.log p d :=
  Nat.le_log_of_pow_le hp.one_lt
    ((Nat.le_of_dvd hn ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)).trans hnd)

/-- The full-product congruence count is favorable at every level. The cost of
restricting to distinct pairs is at most `B.card * log (2 * D)` at each prime. -/
private theorem score_lower_bound (B : Finset ℕ) {p D : ℕ} (hp : p.Prime) (hD : 0 < D)
    (hB : ∀ b ∈ B, 0 < b) (hH : ∀ a ∈ B, ∀ b ∈ B, height a b ≤ D) :
    -(B.card : ℝ) * Real.log (2 * D : ℕ) ≤ score B p := by
  let K := Nat.log p (2 * D)
  have hn : ∀ a ∈ B, ∀ b ∈ B, normSum a b ≤ 2 * D := fun a ha b hb =>
    (normSum_le_twice_height a b).trans (Nat.mul_le_mul_left _ (hH a ha b hb))
  have hv : ∀ z ∈ B.offDiag, (normSum z.1 z.2).factorization p ≤ K := by
    intro z hz
    obtain ⟨ha, hb, _⟩ := mem_offDiag.mp hz
    exact factorization_le_log hp (normSum_pos (hB _ ha) (hB _ hb)) (hn _ ha _ hb)
  have hw : ∀ z ∈ B.offDiag, (normDiff z.1 z.2).factorization p ≤ K := by
    intro z hz
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hz
    exact factorization_le_log hp (normDiff_pos (hB _ ha) (hB _ hb) hne)
      ((normDiff_lt_normSum (hB _ ha) (hB _ hb)).le.trans (hn _ ha _ hb))
  have hcount := offDiag_sum_le_of_involutions B _ _ K hv hw (by
    intro k hk _
    let key (a : ℕ) : ℕ × ZMod (p ^ k) := (a.factorization p, ↑(ordCompl[p] a))
    let opp (t : ℕ × ZMod (p ^ k)) : ℕ × ZMod (p ^ k) := (t.1, -t.2)
    refine ⟨_, opp, key, fun t => by simp [opp], ?_⟩
    intro z hz
    obtain ⟨ha', hb', hne⟩ := mem_offDiag.mp hz
    have ha := hB _ ha'
    have hb := hB _ hb'
    have hk' : 0 < k := hk
    constructor
    · rw [← hp.pow_dvd_iff_le_factorization (normSum_pos ha hb).ne',
        pow_dvd_normSum_iff hp ha hb hk']
      simp only [key, opp, Prod.mk.injEq]
    · rw [← hp.pow_dvd_iff_le_factorization (normDiff_pos ha hb hne).ne',
        pow_dvd_normDiff_iff hp ha hb hk']
      simp only [key, Prod.mk.injEq])
  have hpow : (p : ℝ) ^ K ≤ ((2 * D : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p (Nat.mul_ne_zero (by decide) hD.ne')
  have hKlog : (K : ℝ) * Real.log p ≤ Real.log (2 * D : ℕ) := by
    simpa only [Real.log_pow] using
      Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) K) hpow
  calc
    -(B.card : ℝ) * Real.log (2 * D : ℕ) ≤ -(B.card : ℝ) * ((K : ℝ) * Real.log p) :=
      mul_le_mul_of_nonpos_left hKlog (neg_nonpos.mpr (Nat.cast_nonneg _))
    _ = (-(B.card : ℝ) * (K : ℝ)) * Real.log p := by ring
    _ ≤ score B p := by
      unfold score
      exact mul_le_mul_of_nonneg_right (by linarith only [hcount]) (Real.log_natCast_nonneg p)

private def excess (p a b : ℕ) : ℕ := (normSum a b).factorization p - (2 : ℕ).factorization p

private noncomputable def weight (p a b : ℕ) : ℝ := (excess p a b : ℝ) * Real.log p

private theorem half_log_height_le_sum_weight (S : Finset ℕ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (h : (normSum a b).primeFactors ⊆ S) :
    Real.log (height a b) / 2 ≤ ∑ p ∈ S, weight p a b := by
  have hsq : 4 * (height a b : ℝ) ≤ (normSum a b : ℝ) ^ 2 := by
    exact_mod_cast four_mul_height_le_normSum_sq ha hb
  have hh : (0 : ℝ) < height a b := by exact_mod_cast height_pos ha hb
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 4) hh) hsq
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) hh.ne', Real.log_pow, hlog4] at hlog
  have hsum : (∑ p ∈ S, ((normSum a b).factorization p : ℝ) * Real.log p) ≤
      ∑ p ∈ S, (weight p a b + ((2 : ℕ).factorization p : ℝ) * Real.log p) := by
    apply sum_le_sum
    intro p _
    rw [weight, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    exact_mod_cast (show (normSum a b).factorization p ≤ excess p a b + (2 : ℕ).factorization p by
      simp only [excess]; omega)
  rw [sum_add_distrib, ← log_factorization_on S h] at hsum
  have htwo := partial_log_factorization_le 2 S
  norm_num only [Nat.cast_ofNat] at hlog htwo
  linarith only [hlog, hsum, htwo]

/-- If the prime `p` contributes at least `log D / (4 * S.card)` to every
reduced sum with an anchor `a`, the cluster has at most `1 + 8 * S.card^2` points. -/
private theorem cluster_card_le (B S : Finset ℕ) {a p D : ℕ} (ha : 0 < a) (hp : p ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) (hD : 2 ≤ D) (hB : ∀ b ∈ B, 0 < b)
    (hH : ∀ b ∈ B, ∀ c ∈ B, height b c ≤ D)
    (hsupport : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (normSum b c).primeFactors ⊆ S)
    (hlarge : ∀ b ∈ B, Real.log D ≤ 4 * (S.card : ℝ) * weight p a b) :
    B.card ≤ 1 + 8 * S.card ^ 2 := by
  classical
  by_cases hne : B.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hne]
  have hDpos : 0 < D := by omega
  have hlogD : 0 < Real.log D := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  obtain ⟨b, hb, hmin⟩ := exists_mem_eq_inf' hne (excess p a)
  let k := excess p a b
  have hkmin (c : ℕ) (hc : c ∈ B) : k ≤ excess p a c := by
    change excess p a b ≤ excess p a c
    rw [← hmin]
    exact inf'_le (excess p a) hc
  have hlarge_k : Real.log D ≤ 4 * (S.card : ℝ) * ((k : ℝ) * Real.log p) := hlarge b hb
  have hk : 0 < k := by
    by_contra! hk0
    have he : k = 0 := Nat.eq_zero_of_le_zero hk0
    simp only [he, Nat.cast_zero, zero_mul, mul_zero] at hlarge_k
    exact hlogD.not_ge hlarge_k
  have hthreshold (c : ℕ) (hc : c ∈ B) :
      k + (2 : ℕ).factorization p ≤ (normSum a c).factorization p := by
    have h := hkmin c hc
    change k ≤ (normSum a c).factorization p - (2 : ℕ).factorization p at h
    omega
  have hgap : (∑ z ∈ B.offDiag, (k : ℝ)) ≤
      ∑ z ∈ B.offDiag, (((normDiff z.1 z.2).factorization p : ℝ) -
        ((normSum z.1 z.2).factorization p : ℝ)) := by
    apply sum_le_sum
    intro z hz
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hz
    have h := cluster_gap (hprime p hp) ha (hB _ hx) (hB _ hy) hxy hk
      (hthreshold _ hx) (hthreshold _ hy)
    have hcast : (k : ℝ) + ((normSum z.1 z.2).factorization p : ℝ) ≤
        ((normDiff z.1 z.2).factorization p : ℝ) := by exact_mod_cast h
    linarith only [hcast]
  have hscorep : (B.offDiag.card : ℝ) * ((k : ℝ) * Real.log p) ≤ score B p := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hgap
    rw [score, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hgap (Real.log_natCast_nonneg p)
  have hothers : -(S.card : ℝ) * ((B.card : ℝ) * Real.log (2 * D : ℕ)) ≤
      ∑ q ∈ S.erase p, score B q := by
    calc
      _ ≤ -((S.erase p).card : ℝ) * ((B.card : ℝ) * Real.log (2 * D : ℕ)) :=
        mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast card_erase_le))
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
      _ = ∑ q ∈ S.erase p, (-(B.card : ℝ) * Real.log (2 * D : ℕ)) := by
        rw [sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := sum_le_sum fun q hq =>
        score_lower_bound B (hprime q (mem_of_mem_erase hq)) hDpos hB hH
  have hsum := add_le_add hothers hscorep
  rw [sum_erase_add S (score B) hp] at hsum
  have htotal := hsum.trans (sum_score_nonpos B S hB hsupport)
  have hcard : (B.offDiag.card : ℝ) = (B.card : ℝ) * ((B.card : ℝ) - 1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  have hmpos : (0 : ℝ) < B.card := by exact_mod_cast hne.card_pos
  have hm1 : (1 : ℝ) ≤ B.card := by exact_mod_cast one_le_card.mpr hne
  have hmbound : ((B.card : ℝ) - 1) * ((k : ℝ) * Real.log p) ≤
      (S.card : ℝ) * Real.log (2 * D : ℕ) := by
    apply le_of_mul_le_mul_left _ hmpos
    rw [hcard] at htotal
    linarith only [htotal]
  have h2log : Real.log (2 * D : ℕ) ≤ 2 * Real.log D := by
    push_cast
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hDpos.ne')]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hD : (2 : ℝ) ≤ D)
    linarith only [h]
  have hmul : ((B.card : ℝ) - 1) * Real.log D ≤ 8 * (S.card : ℝ) ^ 2 * Real.log D := by
    calc
      _ ≤ ((B.card : ℝ) - 1) * (4 * (S.card : ℝ) * ((k : ℝ) * Real.log p)) :=
        mul_le_mul_of_nonneg_left hlarge_k (sub_nonneg.mpr hm1)
      _ = (4 * (S.card : ℝ)) * (((B.card : ℝ) - 1) * ((k : ℝ) * Real.log p)) := by ring
      _ ≤ (4 * (S.card : ℝ)) * ((S.card : ℝ) * Real.log (2 * D : ℕ)) :=
        mul_le_mul_of_nonneg_left hmbound (by positivity)
      _ ≤ (4 * (S.card : ℝ)) * ((S.card : ℝ) * (2 * Real.log D)) := by gcongr
      _ = _ := by ring
  have hm := le_of_mul_le_mul_right hmul hlogD
  exact_mod_cast (show (B.card : ℝ) ≤ 1 + 8 * (S.card : ℝ) ^ 2 by linarith only [hm])

private theorem some_large_weight (S : Finset ℕ) {a b D : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hsupport : (normSum a b).primeFactors ⊆ S) (hD : 0 < Real.log D)
    (hlarge : Real.log D / 2 ≤ Real.log (height a b)) :
    ∃ p ∈ S, Real.log D ≤ 4 * (S.card : ℝ) * weight p a b := by
  have hsum := half_log_height_le_sum_weight S ha hb hsupport
  have hmean : Real.log D ≤ 4 * (∑ p ∈ S, weight p a b) := by
    linarith only [hlarge, hsum]
  have hne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero] at hmean
    exact hD.not_ge hmean
  apply exists_le_of_sum_le hne
  rw [sum_const, nsmul_eq_mul, ← mul_sum]
  calc
    _ ≤ (S.card : ℝ) * (4 * (∑ p ∈ S, weight p a b)) :=
      mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem log_height_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (height a c) ≤ Real.log (height a b) + Real.log (height c b) := by
  have hpos : (0 : ℝ) < height a c := by exact_mod_cast height_pos ha hc
  have hmul : (height a c : ℝ) ≤ (height a b : ℝ) * (height b c : ℝ) := by
    exact_mod_cast height_mul_le ha hb hc
  have h := Real.log_le_log hpos hmul
  rw [Real.log_mul (by exact_mod_cast (height_pos ha hb).ne')
    (by exact_mod_cast (height_pos hb hc).ne'), height_comm b c] at h
  exact h

/-- The two endpoints of a diameter, together with the supporting primes,
index clusters covering the whole set. -/
private theorem card_le_clusters (A S : Finset ℕ) (hcard : 1 < A.card)
    (hA : ∀ a ∈ A, 0 < a) (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (normSum a b).primeFactors ⊆ S) :
    A.card ≤ 2 * (S.card * (1 + 8 * S.card ^ 2)) := by
  classical
  let H (z : ℕ × ℕ) : ℕ := height z.1 z.2
  let D := (A ×ˢ A).sup H
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hH (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : height a b ≤ D :=
    le_sup (f := H) (show (a, b) ∈ A ×ˢ A from mem_product.mpr ⟨ha, hb⟩)
  have hD : 2 ≤ D := by
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp hcard
    exact (Nat.succ_le_of_lt (height_one_lt (hA _ ha) (hA _ hb) hab)).trans (hH _ ha _ hb)
  have hlogD : 0 < Real.log D := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  obtain ⟨⟨x, y⟩, hxy, hDxy⟩ := exists_mem_eq_sup _ (hne.product hne) H
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  change D = height x y at hDxy
  let C (a p : ℕ) := A.filter (fun b => a ≠ b ∧ Real.log D ≤ 4 * (S.card : ℝ) * weight p a b)
  have hsub {a p : ℕ} : C a p ⊆ A := filter_subset _ _
  have hC {a p : ℕ} (ha : a ∈ A) (hp : p ∈ S) : (C a p).card ≤ 1 + 8 * S.card ^ 2 :=
    cluster_card_le (C a p) S (hA _ ha) hp hprime hD
      (fun b hb => hA b (hsub hb))
      (fun b hb c hc => hH b (hsub hb) c (hsub hc))
      (fun b hb c hc => hsupport b (hsub hb) c (hsub hc))
      (fun _ hb => (mem_filter.mp hb).2.2)
  have hEndpoint (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A)
      (hlarge : Real.log D / 2 ≤ Real.log (height a b)) : b ∈ S.biUnion (C a) := by
    have hab : a ≠ b := by
      intro he
      subst b
      rw [height_self (hA _ ha), Nat.cast_one, Real.log_one] at hlarge
      linarith only [hlarge, hlogD]
    obtain ⟨p, hp, hw⟩ := some_large_weight S (hA _ ha) (hA _ hb) (hsupport _ ha _ hb hab)
      hlogD hlarge
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hb, hab, hw⟩⟩
  have hcover : A ⊆ S.biUnion (C x) ∪ S.biUnion (C y) := by
    intro b hb
    have htri := log_height_triangle (hA _ hx) (hA _ hb) (hA _ hy)
    rw [← hDxy] at htri
    rcases le_or_gt (Real.log D / 2) (Real.log (height x b)) with h | h
    · exact mem_union_left _ (hEndpoint x hx b hb h)
    · exact mem_union_right _ (hEndpoint y hy b hb (by linarith only [htri, h]))
  calc
    _ ≤ (S.biUnion (C x) ∪ S.biUnion (C y)).card := card_le_card hcover
    _ ≤ (S.biUnion (C x)).card + (S.biUnion (C y)).card := card_union_le _ _
    _ ≤ _ := by
      rw [two_mul]
      exact Nat.add_le_add (card_biUnion_le_card_mul _ _ _ (fun _ => hC hx))
        (card_biUnion_le_card_mul _ _ _ (fun _ => hC hy))

/-- Every finite set of natural numbers is bounded cubically in the number of
primes dividing its product of restricted pairwise sums (including possibly `0` in the set). -/
theorem card_le_cubic_primeFactors (A : Finset ℕ) :
    A.card ≤ 20 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1) ^ 3 := by
  let P := ∏ z ∈ A.offDiag, (z.1 + z.2)
  let S := P.primeFactors
  let B := A.erase 0
  change A.card ≤ 20 * (S.card + 1) ^ 3
  have hAB : A.card ≤ B.card + 1 := by
    by_cases h : 0 ∈ A
    · have hcard := card_erase_of_mem h
      change B.card = A.card - 1 at hcard
      omega
    · simp [B, erase_eq_of_notMem h]
  have hP : 0 < P := by
    apply prod_pos
    intro z hz
    have hne := (mem_offDiag.mp hz).2.2
    omega
  have hB : ∀ b ∈ B, 0 < b := by
    intro b hb
    exact Nat.pos_of_ne_zero (ne_of_mem_erase hb)
  have hprime : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hsupport : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (normSum a b).primeFactors ⊆ S := by
    intro a ha b hb hab
    have hmem : (a, b) ∈ A.offDiag := mem_offDiag.mpr ⟨mem_of_mem_erase ha, mem_of_mem_erase hb, hab⟩
    have hdvd : a + b ∣ P := dvd_prod_of_mem (fun z => z.1 + z.2) hmem
    exact Nat.primeFactors_mono ((normSum_dvd_add a b).trans hdvd) hP.ne'
  have hBc : B.card ≤ 2 * (S.card * (1 + 8 * S.card ^ 2)) + 1 := by
    by_cases h : 1 < B.card
    · exact (card_le_clusters B S h hB hprime hsupport).trans (Nat.le_add_right _ _)
    · omega
  have hnum (r : ℕ) : 2 * (r * (1 + 8 * r ^ 2)) + 2 ≤ 20 * (r + 1) ^ 3 := by
    have h : (2 : ℝ) * ((r : ℝ) * (1 + 8 * (r : ℝ) ^ 2)) + 2 ≤ 20 * ((r : ℝ) + 1) ^ 3 := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) r, sq_nonneg (r : ℝ),
        pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]
    exact_mod_cast h
  exact (by omega : A.card ≤ 2 * (S.card * (1 + 8 * S.card ^ 2)) + 2).trans (hnum S.card)

end Erdos126
