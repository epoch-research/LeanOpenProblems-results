import Submission.Amplify
import Submission.Phase
import Submission.Select

/-!
# Choosing a tuple with good cancellation

A character which fails to mix on the original prime set yields a divisor
of the fresh modulus with a near-constant phase. Large such divisors have
small total weight. To handle small divisors, multiply characters with
pairwise coprime fresh conductors until a large conductor is reached. This
leaves only a small weight of exceptions and the prime factors of one
integer `R`, which are also inexpensive because of the roughness cutoff.
-/

namespace Erdos1057
open Finset

private lemma union_weight (C : ℕ) (S T : Finset ℕ) :
    (∑ f ∈ S ∪ T, divWeight C f) ≤ (∑ f ∈ S, divWeight C f) + ∑ f ∈ T, divWeight C f := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => divWeight_nonneg ..)

private lemma prime_weight (C : ℕ) (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ 16 * C * S.card ≤ p) :
    (∑ p ∈ S, divWeight C p) ≤ 1 / 16 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · norm_num
  have hpos : (0:ℝ) < S.card := Nat.cast_pos.mpr hs.card_pos
  calc
    _ ≤ ∑ _p ∈ S, 1 / (16 * (S.card:ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpr, hle⟩ := h p hp
      rw [divWeight_prime _ hpr, div_le_div_iff₀ (Nat.cast_pos.mpr hpr.pos) (by positivity)]
      have hh : 16 * (C:ℝ) * S.card ≤ p := by exact_mod_cast hle
      linarith
    _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp

private lemma factor_count {R n J : ℕ} (hR0 : 0 < R) (hR : R < n ^ J) :
    R.primeFactors.card ≤ n * J := by
  have h : 2 ^ R.primeFactors.card ≤ R := calc
    _ = ∏ _p ∈ R.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ R.primeFactors, p := prod_le_prod' fun _ hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := Nat.le_of_dvd hR0 (Nat.prod_primeFactors_dvd R)
  have h' : 2 ^ R.primeFactors.card < 2 ^ (n * J) := by
    rw [pow_mul]
    exact (h.trans_lt hR).trans_le (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le _)
  by_contra! hh
  exact (not_le_of_gt h') (Nat.pow_le_pow_right (by decide) hh.le)

/-- Joint selection of the auxiliary primes. Only upper bounds for
individual divisibility events are needed, not asymptotics. -/
theorem mixing_tuple {n C B J W V T L s F : ℕ} {e : ℝ}
    (P : Finset ℕ) (U : Fin s → Finset ℕ) (d : ℕ → ℕ)
    (hn : 2 ≤ n) (hL : 0 < L) (hT : n ≤ T) (hW : W = n ^ J) (hV : W ^ 2 ≤ V)
    (hB : 1 ≤ B) (hsF : s ≤ F) (hF : 4 * (C*s) * J ≤ F)
    (hR : 16 * (C*s) * (n*J) ≤ T)
    (he : 0 < e) (he' : e ≤ 1 / 2) (heJ : (J:ℝ)*e ≤ 1 / 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime L ∧ p ≤ W ∧ 16 * (C*s) * P.card ≤ p)
    (hsize : ∀ i, 4*s^2+1 ≤ (U i).card)
    (hsmall : ∀ i, ∀ f : ℕ, 0<f → f≤W →
      (#{q ∈ U i | f ∣ d q} : ℝ) ≤ (U i).card * divWeight C f)
    (hlarge : ∀ i, ∀ f : ℕ, 0<f →
      (#{q ∈ U i | f ∣ d q} : ℝ) ≤ (U i).card * B * divWeight 1 f)
    (hD : ∀ q : Fin s → ℕ, (∀ i, q i ∈ U i) →
      Rough T (∏ i, d (q i)) ∧ L.Coprime (∏ i, d (q i)) ∧ (∏ i, d (q i)) ≤ V)
    (hbig : ∀ G : Finset ℕ, (∀ f ∈ G, W ≤ f ∧ f ≤ V ∧ Rough T f ∧ f.Coprime L ∧
      NearPhase P L f (1/2)) → (∑ f ∈ G, divWeight F f) * (B:ℝ)^s ≤ 1/16) :
    ∃ q : Fin s → ℕ, (∀ i, q i ∈ U i) ∧ Function.Injective q ∧
      (∀ p ∈ P, p.Coprime (L * (∏ i, d (q i)))) ∧
      ∀ χ : DirichletCharacter ℂ (L * (∏ i, d (q i))), ¬χ.FactorsThrough L →
        ‖∑ p ∈ P, χ p‖ ≤ (1 - e^2/2) * P.card := by
  classical
  let G := (Icc W V).filter fun f => Rough T f ∧ f.Coprime L ∧ NearPhase P L f (1/2)
  let A := (Icc 2 W).filter fun f => Rough T f ∧ f.Coprime L ∧ NearPhase P L f e
  have hg := hbig G (fun f hf => by
    obtain ⟨h, h'⟩ := mem_filter.mp hf
    exact ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2, h'⟩)
  have hg' : (∑ f ∈ G, divWeight (4 * (C*s) * J) f) < 1 := by
    calc
      _ ≤ ∑ f ∈ G, divWeight F f := sum_le_sum fun _ _ => divWeight_mono hF
      _ ≤ (∑ f ∈ G, divWeight F f) * (B:ℝ)^s := le_mul_of_one_le_right
        (sum_nonneg fun _ _ => divWeight_nonneg ..) (one_le_pow₀ (by exact_mod_cast hB))
      _ < 1 := hg.trans_lt (by norm_num)
  let step := fun (i R : ℕ) => R ≤ W^2 ∧ Rough T R ∧ R.Coprime L ∧ NearPhase P L R (i*e)
  have ha : ∀ f ∈ A, n ≤ f := by
    intro f hf
    obtain ⟨h, hf, _⟩ := mem_filter.mp hf
    have : 2 ≤ f := (mem_Icc.mp h).1
    exact hT.trans (hf.lt (by omega)).le
  have hW0 : 0 < W := hW.symm ▸ pow_pos (by omega : 0 < n) J
  have h0 : step 0 1 := by
    refine ⟨one_le_pow₀ hW0, Rough.one T, Nat.coprime_one_left _, ?_⟩
    simpa only [Nat.cast_zero, zero_mul] using
      NearPhase.one hL (P := P) (fun p hp => (hP p hp).2.1)
  have hstep (i R : ℕ) (_ : i < J) (hR0 : 0 < R) (hRW : R < W) (hi : step i R)
      (f : ℕ) (hf : f ∈ A) (hc : R.Coprime f) : step (i+1) (R*f) := by
    obtain ⟨_, hr, hrL, hrp⟩ := hi
    obtain ⟨h, hfr, hfL, hfp⟩ := mem_filter.mp hf
    refine ⟨by rw [sq]; exact Nat.mul_le_mul hRW.le (mem_Icc.mp h).2,
      hr.mul hfr, hrL.mul_left hfL, ?_⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact NearPhase.mul hL hR0 hfr.pos hrL hfL hc hrp hfp
  have hend (i R : ℕ) (hi : i ≤ J) (_ : 0 < R) (hw : W ≤ R) (h : step i R) : R ∈ G := by
    obtain ⟨hle, hr, hc, hp⟩ := h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hw, hle.trans hV⟩, hr, hc,
      hp.mono <| (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) he.le).trans heJ⟩
  obtain ⟨R, hR0, hRW, hcov⟩ := weight_cover hn hW.le A G step ha h0 hstep hend hg'
  let M := R.primeFactors.filter (T < ·)
  let S := (A.filter fun f => R.Coprime f) ∪ (M ∪ P)
  have hM : M.card ≤ n * J := (card_filter_le ..).trans (factor_count hR0 (hRW.trans_eq hW))
  have hm := prime_weight (C*s) M (fun p hp => by
    obtain ⟨hp, hle⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.mul_le_mul_left _ hM).trans (hR.trans hle.le)⟩)
  have hp := prime_weight (C*s) P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2.2⟩)
  have hsum : (∑ f ∈ S, divWeight (C*s) f) + (B:ℝ)^s * (∑ g ∈ G, divWeight s g) ≤ 1/2 := by
    have hu : (∑ f ∈ S, divWeight (C*s) f) ≤
        (∑ f ∈ A with R.Coprime f, divWeight (C*s) f) +
        ((∑ p ∈ M, divWeight (C*s) p) + ∑ p ∈ P, divWeight (C*s) p) :=
      (union_weight ..).trans (add_le_add le_rfl (union_weight ..))
    have hv := (mul_le_mul_of_nonneg_right
      (sum_le_sum (s := G) fun _ _ => divWeight_mono hsF) (by positivity : 0 ≤ (B:ℝ)^s)).trans hg
    linarith only [hu, hv, hcov, hm, hp]
  have hS (f : ℕ) (hf : f ∈ S) : 0 < f ∧ f ≤ W := by
    rcases mem_union.mp hf with hf | hf
    · have h := mem_Icc.mp (mem_filter.mp (mem_filter.mp hf).1).1
      omega
    rcases mem_union.mp hf with hf | hf
    · exact ⟨Nat.pos_of_mem_primeFactors (mem_filter.mp hf).1,
        (Nat.le_of_mem_primeFactors (mem_filter.mp hf).1).trans hRW.le⟩
    · exact ⟨(hP f hf).1.pos, (hP f hf).2.2.1⟩
  obtain ⟨q, hq, hqi, hav⟩ := select_tuple U d hsize hsmall hlarge S G hS
    (fun _ hf => (mem_filter.mp hf).2.1.pos) hsum
  let D := ∏ i, d (q i)
  have ⟨hrt, hLD, hl⟩ := hD q hq
  have hpc : ∀ p ∈ P, p.Coprime (L*D) := by
    intro p hp
    obtain ⟨hpr, hpc, _⟩ := hP p hp
    exact hpc.mul_right (hpr.coprime_iff_not_dvd.mpr
      (hav _ (mem_union_left _ (mem_union_right _ (mem_union_right _ hp)))))
  refine ⟨q, hq, hqi, hpc, ?_⟩
  intro χ hχ
  by_contra! hχ'
  obtain ⟨f, hf, hd, heq⟩ := nearPhase_of_large hL hrt.pos hLD hpc he
    (he'.trans (by norm_num)) χ hχ hχ'
  have hfr := hrt.of_dvd hd
  have hfL := hLD.symm.of_dvd_left hd
  by_cases hw : W ≤ f
  · have hfg : f ∈ G := mem_filter.mpr ⟨mem_Icc.mpr ⟨hw,
      (Nat.le_of_dvd hrt.pos hd).trans hl⟩, hfr, hfL, heq.mono he'⟩
    exact hav f (mem_union_right _ hfg) hd
  have hfa : f ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hf, (lt_of_not_ge hw).le⟩, hfr, hfL, heq⟩
  have hc : R.Coprime f := by
    apply Nat.coprime_of_dvd
    intro p hp hpR hpf
    have hm : p ∈ M := mem_filter.mpr ⟨hp.mem_primeFactors hpR hR0.ne', hfr.2 p hp hpf⟩
    exact hav p (mem_union_left _ (mem_union_right _ (mem_union_left _ hm))) (hpf.trans hd)
  exact hav f (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hfa, hc⟩))) hd

end Erdos1057
