import Submission.Penalty

/-!
# A lower bound on the simultaneous amplification factors

Use all squarefree denominators through `Q`. To obtain the gain of a centered
term indexed by `J`, insert the primes of `J` into the prime factor set of a
squarefree number coprime to them. A union bound suffices to deal with the
losses due to nonsquarefree numbers, common factors, and the individual
sieve factors smaller than one.
-/

namespace Erdos431
open Finset Real
noncomputable section

/-- The full family of squarefree denominators. -/
def sqFamily (Q : ℕ) := Q.primesLE.powerset.filter fun D ↦ (∏ p ∈ D, p) ≤ Q

theorem sqFamily_prime {Q : ℕ} {D : Finset ℕ} (hD : D ∈ sqFamily Q) (p : ℕ) (hp : p ∈ D) :
    p.Prime := Nat.prime_of_mem_primesLE ((mem_powerset.mp (mem_filter.mp hD).1) hp)

theorem sqFamily_bound {Q : ℕ} {D : Finset ℕ} (hD : D ∈ sqFamily Q) :
    (∏ p ∈ D, p) ≤ Q := (mem_filter.mp hD).2

theorem mem_sqFamily {Q : ℕ} {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime)
    (hq : (∏ p ∈ D, p) ≤ Q) : D ∈ sqFamily Q := by
  refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp ↦ Nat.mem_primesLE.mpr ⟨?_, hD p hp⟩, hq⟩
  exact (Nat.le_of_dvd (prod_pos (fun i hi ↦ (hD i hi).pos)) (dvd_prod_of_mem _ hp)).trans hq

private theorem sum_inv_squares (H : ℕ) :
    ∑ p ∈ H.primesLE, (1:ℝ) / (p * p : ℕ) ≤ 3 / 4 := by
  have hsub : H.primesLE ⊆ Ico 2 (H+3) := by
    intro p hp
    exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le,
      (Nat.le_of_mem_primesLE hp).trans_lt (by omega)⟩
  let f (n : ℕ) : ℝ := -(1 / ((n:ℝ)-1))
  have hs : ∑ i ∈ Ico 3 (H+3), (1:ℝ) / (i*i:ℕ) ≤ (1:ℝ)/2 := by
    calc
      _ ≤ ∑ i ∈ Ico 3 (H+3), (f (i+1) - f i) := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi' : (3:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
        have hi0 : 0 < (i:ℝ) := by linarith
        have hi1 : 0 < (i:ℝ) - 1 := by linarith
        unfold f; push_cast; rw [add_sub_cancel_right]; field_simp; linarith
      _ = f (H+3) - f 3 := sum_Ico_sub f (by omega)
      _ ≤ _ := by
        have ht : f (H+3) ≤ 0 := neg_nonpos.mpr (by
          apply one_div_nonneg.mpr; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) H])
        have hh : f 3 = -(1/2) := by norm_num [f]
        linarith
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ by positivity)).trans ?_
  rw [← sum_Ico_consecutive _ (n := 3) (by decide) (by omega)]
  have ht : ∑ i ∈ Ico 2 3, (1:ℝ) / (i*i:ℕ) = 1 / 4 := by norm_num
  linarith

/-- A count of multiples, with weights. -/
private theorem multiples (H : ℕ) (P : Finset ℕ) (q : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ a ∈ Ioc 0 H, ∑ p ∈ P, if q p ∣ a then w p else 0) ≤
      (H:ℝ) * ∑ p ∈ P, w p / q p := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
  exact (mul_le_mul_of_nonneg_right Nat.cast_div_le (hw p hp)).trans (le_of_eq (by ring))

private theorem mass_first_moment (H : ℕ) {J P : Finset ℕ} {w : ℕ → ℝ}
    (hJ : ∑ p ∈ J, 1 / (p : ℝ) ≤ 1/16)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hs : ∑ p ∈ P, w p / p ≤ 1/16) :
    (H:ℝ) / 8 ≤ ∑ a ∈ Ioc 0 H, (1 -
      (∑ p ∈ H.primesLE, if p*p ∣ a then (1:ℝ) else 0) -
      (∑ p ∈ J, if p ∣ a then (1:ℝ) else 0) -
      (∑ p ∈ P, if p ∣ a then w p else 0)) := by
  have h1 := (multiples H H.primesLE (fun p ↦ p*p) (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).trans
    (mul_le_mul_of_nonneg_left (sum_inv_squares H) (by positivity))
  have h2 := (multiples H J (fun p ↦ p) (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).trans
    (mul_le_mul_of_nonneg_left hJ (by positivity))
  have h3 := (multiples H P (fun p ↦ p) w hw).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  simp only [sum_sub_distrib, sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_one]
  linarith only [h1,h2,h3]

private theorem prod_loss (D : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ D, 0 ≤ w p ∧ w p ≤ 1) :
    1 - ∑ p ∈ D, w p ≤ ∏ p ∈ D, (1 - w p) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
    have hw' (q : ℕ) (hq : q ∈ D) := hw q (mem_insert_of_mem hq)
    have ho := hw p (mem_insert_self _ _)
    rw [sum_insert hp, prod_insert hp]
    linarith only [mul_le_mul_of_nonneg_left (ih hw') (sub_nonneg.mpr ho.2),
      mul_nonneg ho.1 (sum_nonneg (fun q hq ↦ (hw' q hq).1))]

private def seedFactor (r : ℕ) : ℝ := ∏ p ∈ r.primesLE, 1 / (p:ℝ)

private theorem seedFactor_pos (r : ℕ) : 0 < seedFactor r :=
  prod_pos fun _ hp ↦ one_div_pos.mpr (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos)

variable {A B : Set ℕ} {k H Q r : ℕ} {U J : Finset ℕ}

private theorem Decomposition.factor_lower (h : Decomposition A B k) (hB : B.Infinite)
    (hu : U.Nonempty) (hU : ∀ u ∈ U, u ∈ A) {a : ℕ} (ha : a ∈ Ioc 0 H) (r : ℕ) :
    seedFactor r * (1 - ∑ p ∈ H.primesLE \ r.primesLE, if p ∣ a then penalty U p else 0) ≤
      ∏ p ∈ a.primeFactors, biasFactor U p := by
  let T := a.primeFactors ∩ r.primesLE
  have ht : T ⊆ r.primesLE := inter_subset_right
  have hs : T ⊆ a.primeFactors := inter_subset_left
  have hsub : a.primeFactors \ T ⊆ H.primesLE \ r.primesLE := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primeFactors h1
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors h1).trans
      (mem_Ioc.mp ha).2, hpr⟩, fun hh ↦ h2 (mem_inter.mpr ⟨h1,hh⟩)⟩
  have h1 : seedFactor r ≤ ∏ p ∈ T, biasFactor U p := by
    refine le_trans (b := ∏ p ∈ T, 1 / (p:ℝ)) ?_ (prod_le_prod (fun p _ ↦ by positivity)
      (fun p hp ↦ h.bias_pos hB (Nat.prime_of_mem_primesLE (ht hp)) hu hU))
    unfold seedFactor
    rw [← prod_sdiff ht]
    refine mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ by positivity) ?_
    exact prod_le_one (fun _ _ ↦ by positivity) (fun p hp ↦ one_div_le_one_div_of_le
      (by norm_num : (0:ℝ)<1) (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).one_le)
      |>.trans (by simp))
  have h2 : 1 - ∑ p ∈ H.primesLE \ r.primesLE, (if p ∣ a then penalty U p else 0) ≤
      ∏ p ∈ a.primeFactors \ T, biasFactor U p := by
    rw [← sum_filter]
    have he := prod_loss (a.primeFactors \ T) (penalty U) fun p hp ↦
      ⟨penalty_nonneg U p, penalty_le_one hu (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)⟩
    apply le_trans _ (he.trans (prod_le_prod (fun p hp ↦ sub_nonneg.mpr (penalty_le_one hu
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1))) (fun p _ ↦ by
        have h := le_max_right (0:ℝ) (1 - biasFactor U p); unfold penalty; linarith)))
    exact sub_le_sub_left (sum_le_sum_of_subset_of_nonneg
      (fun p hp ↦ mem_filter.mpr ⟨hsub hp, (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).2.1⟩)
      (fun p _ _ ↦ penalty_nonneg U p)) _
  rw [← prod_sdiff hs, mul_comm (∏ p ∈ a.primeFactors \ T, biasFactor U p)]
  exact (mul_le_mul_of_nonneg_left h2 (seedFactor_pos _).le).trans
    (mul_le_mul_of_nonneg_right h1 (prod_nonneg (fun _ hp ↦
      biasFactor_nonneg hu (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1))))

private def usable (J : Finset ℕ) (a : ℕ) := Squarefree a ∧ Disjoint a.primeFactors J

open Classical in
private def available (H : ℕ) (J : Finset ℕ) := (Ioc 0 H).filter (usable J)

private theorem Decomposition.factor_sum (h : Decomposition A B k) (hB : B.Infinite)
    (hu : U.Nonempty) (hU : ∀ u ∈ U, u ∈ A)
    (_hJ : ∀ p ∈ J, p.Prime) (hc : ∑ p ∈ J, 1 / (p : ℝ) ≤ 1/16)
    (hs : ∑ p ∈ H.primesLE \ r.primesLE, penalty U p / p ≤ 1/16) :
    seedFactor r * ((H:ℝ)/8) ≤
      ∑ a ∈ available H J, ∏ p ∈ a.primeFactors, biasFactor U p := by
  classical
  have hm := mass_first_moment H hc (fun p _ ↦ penalty_nonneg U p) hs
  refine (mul_le_mul_of_nonneg_left hm (seedFactor_pos _).le).trans ?_
  rw [mul_sum, available, sum_filter]
  refine sum_le_sum fun a ha ↦ ?_
  let s := ∑ p ∈ H.primesLE, if p*p ∣ a then (1:ℝ) else 0
  let t := ∑ p ∈ J, if p ∣ a then (1:ℝ) else 0
  let b := ∑ p ∈ H.primesLE \ r.primesLE, if p ∣ a then penalty U p else 0
  have hs0 : 0 ≤ s := sum_nonneg fun p _ ↦ by split <;> norm_num
  have ht0 : 0 ≤ t := sum_nonneg fun p _ ↦ by split <;> norm_num
  have hb0 : 0 ≤ b := sum_nonneg fun p _ ↦ by split; exact penalty_nonneg U p; exact le_rfl
  change seedFactor r * (1 - s - t - b) ≤ _
  split_ifs with ha'
  · refine le_trans ?_ (h.factor_lower hB hu hU ha r)
    change _ ≤ seedFactor r * (1 - b)
    exact mul_le_mul_of_nonneg_left (by linarith) (seedFactor_pos _).le
  · apply mul_nonpos_of_nonneg_of_nonpos (seedFactor_pos _).le
    by_contra! hl
    apply ha'
    constructor
    · refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd ↦ ?_
      have hpa := Nat.le_of_dvd (mem_Ioc.mp ha).1 (dvd_of_mul_right_dvd hd)
      have hpH := Nat.mem_primesLE.mpr ⟨hpa.trans (mem_Ioc.mp ha).2,hp⟩
      have hh : 1 ≤ s := by
        unfold s
        rw [sum_boole]
        exact_mod_cast card_pos.mpr ⟨p,mem_filter.mpr ⟨hpH,hd⟩⟩
      linarith
    · refine disjoint_left.mpr fun p hp hpJ ↦ ?_
      have hh : 1 ≤ t := by
        unfold t
        rw [sum_boole]
        exact_mod_cast card_pos.mpr ⟨p,mem_filter.mpr ⟨hpJ,(Nat.mem_primeFactors.mp hp).2.1⟩⟩
      linarith

open Classical in
private theorem available_props {a : ℕ} (ha : a ∈ available H J) :
    (∏ p ∈ a.primeFactors, p) = a ∧ a ≤ H ∧ Disjoint a.primeFactors J :=
  ⟨Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.1,
    (mem_Ioc.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2.2⟩

private theorem amplify (hu : U.Nonempty) (hJ : ∀ p ∈ J, p.Prime)
    (hq : H * (∏ p ∈ J, p) ≤ Q) :
    ((∏ p ∈ J, p : ℕ) : ℝ) * (∑ a ∈ available H J, ∏ p ∈ a.primeFactors, biasFactor U p) ≤
      totalGain U (sqFamily Q) J := by
  let g (a : ℕ) := a.primeFactors ∪ J
  have hprod (a : ℕ) (ha : a ∈ available H J) : (∏ p ∈ g a, p) = a * (∏ p ∈ J, p) := by
    unfold g
    rw [prod_union (available_props ha).2.2, (available_props ha).1]
  have hsub : (available H J).image g ⊆ sqFamily Q := by
    intro D hD
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hD
    apply mem_sqFamily
    · exact fun p hp ↦ (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors (hJ p)
    rw [hprod a ha]
    exact (Nat.mul_le_mul_right _ (available_props ha).2.1).trans hq
  have hinj : Set.InjOn g (available H J) := by
    intro a ha b hb h
    have he := (hprod a ha).symm.trans ((congrArg (fun D ↦ ∏ p ∈ D, p) h).trans (hprod b hb))
    exact mul_right_cancel₀ (prod_pos (fun p hp ↦ (hJ p hp).pos)).ne' he
  unfold totalGain
  refine le_trans (b := ∑ D ∈ (available H J).image g, if J ⊆ D then gain U D J else 0) ?_ ?_
  · rw [sum_image hinj, mul_sum]
    refine sum_le_sum fun a ha ↦ ?_
    have hm : J ⊆ g a := subset_union_right
    rw [if_pos hm, gain, Nat.cast_prod, show g a \ J = a.primeFactors from
      union_sdiff_cancel_right (available_props ha).2.2]
  · refine sum_le_sum_of_subset_of_nonneg hsub fun D hd _ ↦ ?_
    split
    · exact gain_nonneg hu (sqFamily_prime hd) J
    · exact le_rfl

/-- A uniform positive gain proportional to the full sieve level. -/
theorem Decomposition.gain_bound (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Finset ℕ, U.Nonempty → (∀ u ∈ U, u ∈ A) →
      ∀ Q : ℕ, ∀ J ∈ sqFamily Q, (∑ p ∈ J, 1 / (p:ℝ)) ≤ 1/16 →
        c * Q ≤ totalGain U (sqFamily Q) J := by
  obtain ⟨r,hr⟩ := h.penalty_tail hA hB (by norm_num : (0:ℝ) < 1/16)
  have hc := seedFactor_pos r
  refine ⟨seedFactor r / 16, by positivity, ?_⟩
  intro U hu hU Q J hJ hs
  let j := ∏ p ∈ J, p
  let H := Q/j
  have hj : 0 < j := prod_pos (fun p hp ↦ (sqFamily_prime hJ p hp).pos)
  have hH : 0 < H := Nat.div_pos (sqFamily_bound hJ) hj
  have hd : (Q:ℝ) ≤ 2 * (H:ℝ) * j := by
    have he : Q < H * j + j := Nat.lt_div_mul_add hj
    have hf : j ≤ H * j := Nat.le_mul_of_pos_left j hH
    exact_mod_cast (by nlinarith : Q ≤ 2 * H * j)
  have hl := h.factor_sum hB hu hU (sqFamily_prime hJ) hs (hr U hu hU H)
  apply le_trans _ (amplify hu (sqFamily_prime hJ) (Nat.div_mul_le_self Q j))
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j))
  linarith only [mul_le_mul_of_nonneg_left hd hc.le]

end
end Erdos431
