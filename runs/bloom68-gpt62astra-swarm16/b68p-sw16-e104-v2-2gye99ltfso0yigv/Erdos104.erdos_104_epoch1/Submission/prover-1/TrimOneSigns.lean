import Submission.E104Bisect

/-! TrimOneSigns. -/

noncomputable section
namespace Erdos104.TrimOneSigns
open Finset Polynomial
open scoped Polynomial ComplexConjugate
attribute [local instance low] Classical.propDecidable

abbrev Poly := MvPolynomial (Fin 2) ℝ
variable {m : ℕ}

def value (p : Poly) (z : ℂ) := MvPolynomial.eval ![z.re, z.im] p
def wall (P : Fin m → Poly) := ∏ i, P i
def signs (P : Fin m → Poly) (z : ℂ) (i : Fin m) := SignType.sign (value (P i) z)

theorem off_wall (P : Fin m → Poly) (z : ℂ) :
    value (wall P) z ≠ 0 ↔ ∀ i, signs P z i ≠ 0 := by
  simp only [signs, sign_ne_zero, value, wall, E104Partition.eval_wall_ne_zero_iff]

/-! TrimOneSigns. -/
private lemma exponent_le {p : Poly} {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) :
    e 0 + e 1 ≤ p.totalDegree := by
  simpa only [e.sum_fintype (fun _ n => n) (fun _ => rfl), Fin.sum_univ_two] using
    MvPolynomial.le_totalDegree he

private def cleared (p : Poly) (A B T : ℝ[X]) :=
  ∑ e ∈ p.support, C (p.coeff e) * (A^(e 0) * B^(e 1) * T^(p.totalDegree - (e 0 + e 1)))

private lemma degree_cleared (p : Poly) {A B T : ℝ[X]}
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 2) (hT : T.natDegree ≤ 2) :
    (cleared p A B T).natDegree ≤ 2 * p.totalDegree := by
  apply natDegree_sum_le_of_forall_le
  intro e he
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hA)
    (natDegree_pow_le_of_le _ hB)) (natDegree_pow_le_of_le _ hT)).trans
  rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le (exponent_le he), Nat.mul_comm]

private lemma eval_cleared (p : Poly) (A B T : ℝ[X]) (t x y : ℝ)
    (hx : A.eval t = x * T.eval t) (hy : B.eval t = y * T.eval t) :
    (cleared p A B T).eval t = (T.eval t)^p.totalDegree * MvPolynomial.eval ![x, y] p := by
  simp only [cleared, eval_finsetSum, MvPolynomial.eval_eq', Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_sum]
  apply sum_congr rfl; intro e he
  simp only [eval_mul, eval_pow, eval_C, hx, hy, mul_pow]
  let d := T.eval t
  have hd : d^(e 0) * d^(e 1) * d^(p.totalDegree - (e 0 + e 1)) = d^p.totalDegree := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (exponent_le he)]
  change _ = d^p.totalDegree * _
  rw [← hd]; dsimp only [d]; ring

private def denom : ℝ[X] := 1 + X^2
private def numX (q : ℂ) := C q.re * denom + (1 - X^2)
private def numY (q : ℂ) := C q.im * denom + C 2 * X
private def restriction (p : Poly) (q : ℂ) := cleared p (numX q) (numY q) denom

private lemma degree_restriction (p : Poly) (q : ℂ) :
    (restriction p q).natDegree ≤ 2 * p.totalDegree := by
  have hD : denom.natDegree ≤ 2 := natDegree_add_le_of_degree_le (by simp) (by simp)
  apply degree_cleared (hT := hD)
  · apply natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans hD)
    exact (natDegree_sub_le ..).trans (by simp)
  · apply natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans hD)
    exact (natDegree_C_mul_le ..).trans (by simp)

private def chart (q : ℂ) (t : ℝ) : ℂ :=
  ⟨q.re + (1-t^2)/(1+t^2), q.im + 2*t/(1+t^2)⟩
private def pole (q : ℂ) : ℂ := ⟨q.re-1, q.im⟩
private lemma den_pos (t : ℝ) : 0 < 1 + t^2 := by positivity

private lemma eval_restriction (p : Poly) (q : ℂ) (t : ℝ) :
    (restriction p q).eval t = (1+t^2)^p.totalDegree * value p (chart q t) := by
  have hd : denom.eval t = 1 + t^2 := by simp [denom]
  rw [← hd]
  apply eval_cleared
  · simp [numX, hd, chart]; field_simp [(den_pos t).ne']
  · simp [numY, hd, chart]; field_simp [(den_pos t).ne']

private lemma parameter {q z : ℂ} (hc : (q-z)*(conj q-conj z) = 1) (hn : z ≠ pole q) :
    ∃ t, chart q t = z := by
  let a := z.re-q.re
  let b := z.im-q.im
  have h : a^2 + b^2 = 1 := by
    rw [← map_sub, Complex.mul_conj] at hc
    simpa only [a,b,Complex.ofReal_re,Complex.one_re,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im, ← sq,sub_sq_comm q.re,sub_sq_comm q.im] using congrArg Complex.re hc
  have ha : 1+a ≠ 0 := by
    intro he; apply hn; apply Complex.ext
    · change z.re = q.re-1; dsimp only [a] at he; linarith
    · change z.im = q.im; rw [show a = -1 by linarith] at h
      dsimp only [b] at h; nlinarith [sq_nonneg (z.im-q.im)]
  let t := b/(1+a)
  have hs : t^2 = (1-a)/(1+a) := by
    dsimp only [t]; rw [div_pow, show b^2 = (1-a)*(1+a) by linear_combination h, sq]; field_simp
  have hd : 1+t^2 = 2/(1+a) := by rw [hs]; field_simp; ring
  refine ⟨t, Complex.ext ?_ ?_⟩
  · change q.re + (1-t^2)/(1+t^2) = z.re
    rw [hd,hs]; field_simp; dsimp only [a]; ring
  · change q.im + 2*t/(1+t^2) = z.im
    rw [hd]; dsimp only [t]; field_simp; dsimp only [a,b]; ring

/-! TrimOneSigns. -/
private def rank (R : Finset ℝ) (t : ℝ) := (R.filter (· ≤ t)).card

private lemma rank_lt {R : Finset ℝ} {a b u : ℝ} (hu : u ∈ R) (ha : a < u) (hb : u ≤ b) :
    rank R a < rank R b := by
  apply card_lt_card
  apply (ssubset_iff_of_subset (monotone_filter_right R (fun _ _ h => h.trans (ha.le.trans hb)))).mpr
  exact ⟨u, mem_filter.mpr ⟨hu,hb⟩, fun h => ha.not_ge (mem_filter.mp h).2⟩

private lemma same_sign {f : ℝ → ℝ} (hf : Continuous f) {R : Finset ℝ}
    (hR : ∀ u, f u = 0 → u ∈ R) {a b : ℝ} (ha : f a ≠ 0) (hb : f b ≠ 0)
    (hr : rank R a = rank R b) : SignType.sign (f a) = SignType.sign (f b) := by
  by_contra hne
  have hm : (0 : ℝ) ∈ Set.uIcc (f a) (f b) := by
    rcases lt_or_gt_of_ne ha with h₁ | h₁ <;> rcases lt_or_gt_of_ne hb with h₂ | h₂
    · exact (hne ((sign_neg h₁).trans (sign_neg h₂).symm)).elim
    · exact Set.mem_uIcc_of_le h₁.le h₂.le
    · exact Set.mem_uIcc_of_ge h₂.le h₁.le
    · exact (hne ((sign_pos h₁).trans (sign_pos h₂).symm)).elim
  obtain ⟨u,hu,he⟩ := intermediate_value_uIcc hf.continuousOn hm
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hu
    exact (rank_lt (hR u he) (lt_of_le_of_ne hu.1 (fun e => ha (e ▸ he))) hu.2).ne hr
  · rw [Set.uIcc_of_ge hba] at hu
    exact (rank_lt (hR u he) (lt_of_le_of_ne hu.1 (fun e => hb (e ▸ he))) hu.2).ne hr.symm

private lemma circle_visits (P : Fin m → Poly) (q : ℂ) (S : Finset ℂ)
    (hc : ∀ z ∈ S, (q-z)*(conj q-conj z) = 1) (hw : ∀ z ∈ S, value (wall P) z ≠ 0) :
    (S.image (signs P)).card ≤ 2*(wall P).totalDegree + 2 := by
  let V := (S.image (signs P)).erase (signs P (pole q))
  have par (v : V) : ∃ t, value (wall P) (chart q t) ≠ 0 ∧ signs P (chart q t) = v.val := by
    obtain ⟨hn,hv⟩ := mem_erase.mp v.property
    obtain ⟨z,hz,he⟩ := mem_image.mp hv
    obtain ⟨t,rfl⟩ := parameter (hc z hz) (fun e => hn (he.symm.trans (congrArg (signs P) e)))
    exact ⟨t,hw _ hz,he⟩
  choose t ht hv using par
  let F := restriction (wall P) q
  let R := F.roots.toFinset
  let enc (v : V) : Fin (R.card+1) := ⟨rank R (t v), Nat.lt_succ_of_le (card_filter_le ..)⟩
  have inj : Function.Injective enc := by
    intro v w eq
    have hn : F ≠ 0 := by
      intro h; have hh := eval_restriction (wall P) q (t v)
      change F.eval (t v) = _ at hh
      rw [h, eval_zero] at hh
      exact (mul_ne_zero (pow_ne_zero _ (den_pos _).ne') (ht v)) hh.symm
    apply Subtype.ext; rw [← hv v, ← hv w]; funext i
    let f (u : ℝ) := value (P i) (chart q u)
    have hcont : Continuous f := by
      apply (P i).continuous_eval.comp
      apply continuous_pi; intro j
      fin_cases j <;> simp only [chart] <;> fun_prop (disch := intro u; exact (den_pos u).ne')
    apply same_sign hcont (R := R) _ ((E104Partition.eval_wall_ne_zero_iff ..).mp (ht v) i)
      ((E104Partition.eval_wall_ne_zero_iff ..).mp (ht w) i) (congrArg Fin.val eq)
    intro u hu
    have hz : value (wall P) (chart q u) = 0 := by
      by_contra h; exact ((E104Partition.eval_wall_ne_zero_iff ..).mp h i) hu
    apply Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_)
    change (restriction (wall P) q).eval u = 0
    rw [eval_restriction, hz, mul_zero]
  have hV : V.card ≤ R.card+1 := by simpa using Fintype.card_le_of_injective enc inj
  have hd := (Multiset.toFinset_card_le F.roots).trans ((card_roots' F).trans (degree_restriction ..))
  have hpred : (S.image (signs P)).card - 1 ≤ V.card := pred_card_le_card_erase
  change R.card ≤ _ at hd
  omega

theorem cut (r : ℕ) (hr : 0 < r) (X : Finset ℂ) :
    ∃ (m : ℕ) (P : Fin m → Poly), (∀ i, P i ≠ 0) ∧
      (∑ i, (P i).totalDegree) ≤ 16*r ∧ wall P ≠ 0 ∧ (wall P).totalDegree ≤ 16*r ∧
      (∀ τ : Fin m → SignType, (∀ i, τ i ≠ 0) →
        r^2 * (X.filter (fun z => signs P z = τ)).card ≤ X.card) ∧
      (∀ τ : Fin m → SignType,
        r^2 * ((X.filter (fun z => value (wall P) z ≠ 0)).filter (fun z => signs P z = τ)).card ≤ X.card) ∧
      ∀ (q : ℂ) (S : Finset ℂ), (∀ z ∈ S, (q-z)*(conj q-conj z) = 1) →
        (∀ z ∈ S, value (wall P) z ≠ 0) → (S.image (signs P)).card ≤ 32*r := by
  obtain ⟨P,hn,hd,hc⟩ := E104Partition.exists_partition_signs E104Partition.finite_ham_sandwich
    (k := 2) (by decide) r X (fun z => ![z.re,z.im])
  change (∑ i, (P i).totalDegree) ≤ 16*(r-1) at hd
  obtain ⟨hW,hdW⟩ := E104Partition.product_wall hn
  change (wall P).totalDegree ≤ _ at hdW
  refine ⟨_,P,hn,by omega,hW,by omega,hc,?_,?_⟩
  · intro τ
    let B := (X.filter (fun z => value (wall P) z ≠ 0)).filter (fun z => signs P z = τ)
    change r^2 * B.card ≤ X.card
    by_cases h : B.Nonempty
    · obtain ⟨z,hz⟩ := h
      obtain ⟨hw,he⟩ := mem_filter.mp hz
      apply le_trans _ (hc τ (he ▸ (off_wall P z).mp (mem_filter.mp hw).2))
      exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (filter_subset ..)))
    · simp [not_nonempty_iff_eq_empty.mp h]
  · intro q S hs hw
    have := circle_visits P q S hs hw
    omega

end Erdos104.TrimOneSigns
