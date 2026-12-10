import Submission.LocalBounds

/-! # Positive semidefinite kernels from prime-power congruences

At modulus `p^(t+1)` the kernel for congruence minus opposite congruence
is a Gram matrix. A local valuation cutoff on each row bounds the diagonal
without changing any off-diagonal valuation difference.
-/

namespace E126

open Finset Matrix

private lemma signedPSD {α ι : Type*} [AddGroup α] [DecidableEq α] [Fintype α] [Fintype ι]
    (z : ι → α) (w : ι → ℝ) : Matrix.PosSemidef (fun i j => w i * w j *
      ((if z i=z j then 1 else 0)-(if z i= -z j then 1 else 0)) : Matrix ι ι ℝ) := by
  classical
  let B : Matrix α ι ℝ := fun r i => (if z i = r then w i else 0) - (if -z i = r then w i else 0)
  have h := (Matrix.posSemidef_conjTranspose_mul_self B).smul (show 0 ≤ (1/2:ℝ) by norm_num)
  suffices hh : (fun i j => w i * w j * ((if z i=z j then 1 else 0)-(if z i= -z j then 1 else 0)) : Matrix ι ι ℝ) = (1/2:ℝ) • (Bᴴ * B) from hh ▸ h
  ext i j
  rw [Matrix.smul_apply]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply]
  simp only [B, star_trivial,
    smul_eq_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [neg_neg, neg_eq_iff_eq_neg]
  split_ifs <;> ring

private lemma same_mod (a b q : ℕ) : ((a:ZMod q) = b) ↔ q ∣ Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le h]
  · rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le_right h]

private lemma opp_mod (a b q : ℕ) : ((a:ZMod q) = -b) ↔ q ∣ a+b := by
  rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private noncomputable def mask (p L t a : ℕ) : ℝ := if t < a.factorization p + L then 1 else 0

private noncomputable def level (A : Finset ℕ) (p L t : ℕ) : Matrix A A ℝ := fun a b =>
  mask p L t a * mask p L t b *
   ((if p^(t+1) ∣ Nat.dist a b then 1 else 0)-(if p^(t+1) ∣ a.val + b.val then 1 else 0))

private lemma level_psd (A : Finset ℕ) {p : ℕ} (hp : p.Prime) (L t : ℕ) : (level A p L t).PosSemidef := by
  let q := p^(t+1)
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold level
  simp only [← same_mod, ← opp_mod]
  exact signedPSD (fun a : A => (a.val : ZMod q)) (fun a : A => mask p L t a)

private def cap (A : Finset ℕ) (p L : ℕ) := A.sup (fun a => a.factorization p) + L
private noncomputable def K (A : Finset ℕ) (p M : ℕ) :=
  Real.log p • (∑ t ∈ range (cap A p (Nat.log p M)), level A p (Nat.log p M) t)

private lemma count_levels {d n : ℕ} (hd : n ≤ d) :
    (∑ t ∈ range d, if t<n then (1:ℝ) else 0) = n := by
  have he : (range d).filter (· < n) = range n := by ext t; simp; omega
  rw [← sum_filter, he]; simp

private lemma fac_plus {d g : ℕ} (p : ℕ) (hd : 0 < d) (hg : g ∣ d) :
    d.factorization p = (d/g).factorization p + g.factorization p := by
  have h := Nat.div_mul_cancel hg
  have he := congrArg (fun x : ℕ => x.factorization p) h.symm
  simpa only [Nat.factorization_mul (show d/g ≠ 0 by intro h0; rw [h0, zero_mul] at h; omega)
    (show g ≠ 0 by intro h0; rw [h0, mul_zero] at h; omega), Finsupp.add_apply] using he

private lemma fac_cap {p d M : ℕ} (hp : p.Prime) (hd : 0 < d) (hM : d ≤ M) :
    d.factorization p ≤ Nat.log p M :=
  (Nat.le_log_iff_pow_le hp.one_lt (by omega : M ≠ 0)).mpr <| (Nat.le_of_dvd hd (Nat.ordProj_dvd ..)).trans hM

private lemma K_entry (A : Finset ℕ) {p M : ℕ} (hp : p.Prime) {a b : A} (ha : 0 < a.val) (hb : 0 < b.val)
    (hne : a ≠ b) (hM : (a.val + b.val) / (a.val.gcd b.val) ≤ M) :
    K A p M a b = ((((Nat.dist a.val b.val)/(a.val.gcd b.val)).factorization p : ℝ) -
      (((a.val+b.val)/(a.val.gcd b.val)).factorization p : ℝ)) * Real.log p := by
  let g := Nat.gcd a.val b.val
  let d := Nat.dist a.val b.val
  let s := a.val + b.val
  have hd : 0 < d := Nat.dist_pos_of_ne (Subtype.val_injective.ne hne)
  have hs : 0 < s := by dsimp [s]; omega
  have hg := Nat.gcd_pos_of_pos_left b.val ha
  have hdvd : g ∣ d := by
    rcases le_total a.val b.val with h|h
    · rw [show d = b.val - a.val from Nat.dist_eq_sub_of_le h]
      exact Nat.dvd_sub (a.val.gcd_dvd_right b.val) (a.val.gcd_dvd_left b.val)
    · rw [show d = a.val - b.val from Nat.dist_eq_sub_of_le_right h]
      exact Nat.dvd_sub (a.val.gcd_dvd_left b.val) (a.val.gcd_dvd_right b.val)
  have hsvd : g ∣ s := dvd_add (a.val.gcd_dvd_left b.val) (a.val.gcd_dvd_right b.val)
  have hdpos : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd hdvd) hg
  have hspos : 0 < s/g := Nat.div_pos (Nat.le_of_dvd hs hsvd) hg
  have hds : d/g ≤ s/g := Nat.div_le_div_right (show d ≤ s by dsimp [d,s,Nat.dist]; omega)
  have fd := fac_plus p hd hdvd
  have fs := fac_plus p hs hsvd
  let L := Nat.log p M
  have f1 : (d/g).factorization p ≤ L := fac_cap hp hdpos (hds.trans hM)
  have f2 : (s/g).factorization p ≤ L := fac_cap hp hspos hM
  have hg' : g.factorization p = min (a.val.factorization p) (b.val.factorization p) := by
    simp only [g, Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
  have cut (t : ℕ) : level A p L t a b =
      (if t < d.factorization p then 1 else 0) - (if t < s.factorization p then 1 else 0) := by
    change mask p L t a.val * mask p L t b.val * ((if p^(t+1) ∣ d then 1 else 0) - (if p^(t+1) ∣ s then 1 else 0)) = _
    simp only [hp.pow_dvd_iff_le_factorization hd.ne', hp.pow_dvd_iff_le_factorization hs.ne']
    simp only [Nat.succ_le_iff, mask]
    split_ifs <;> (first | rfl | norm_num)
    all_goals (exfalso; omega)
  have haC : a.val.factorization p ≤ A.sup (fun z => z.factorization p) := Finset.le_sup (f:=fun z : ℕ => z.factorization p) a.property
  have hdc : d.factorization p ≤ cap A p L := by dsimp [cap]; omega
  have hsc : s.factorization p ≤ cap A p L := by dsimp [cap]; omega
  change ((Real.log p) • ∑ t ∈ range (cap A p L), level A p L t) a b = _
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp_rw [cut]
  rw [Finset.sum_sub_distrib, count_levels hdc, count_levels hsc, fd, fs]
  change _ = (((d/g).factorization p : ℝ) - ((s/g).factorization p : ℝ)) * _
  push_cast
  simp only [smul_eq_mul]
  ring

private lemma K_diag (A : Finset ℕ) {p M : ℕ} (hp : p.Prime) (hM : M ≠ 0)
    (a : A) (ha : 0 < a.val) : K A p M a a ≤ Real.log M := by
  let L := Nat.log p M
  let v := a.val.factorization p
  have hC : v+L ≤ cap A p L := Nat.add_le_add_right (Finset.le_sup (f:=fun z : ℕ => z.factorization p) a.property) L
  have bound (t : ℕ) : level A p L t a a ≤ (if t<v+L then 1 else 0) - (if t<v then 1 else 0) := by
    change mask p L t a.val * mask p L t a.val * ((if p^(t+1) ∣ a.val.dist a.val then 1 else 0) -
      (if p^(t+1) ∣ a.val+a.val then 1 else 0)) ≤ _
    simp only [Nat.dist_self, dvd_zero, if_true, mask, ← show v=a.val.factorization p from rfl]
    by_cases ht : t < v
    · have hx : p^(t+1) ∣ a.val := (hp.pow_dvd_iff_le_factorization ha.ne').mpr ht
      simp [ht, (show t < v+L by omega), dvd_add hx hx]
    · simp only [if_neg ht, sub_zero]
      split_ifs <;> norm_num
  have hsum := Finset.sum_le_sum (s:=range (cap A p L)) (fun t _ => bound t)
  rw [sum_sub_distrib, count_levels hC, count_levels (by omega : v ≤ cap A p L), Nat.cast_add,
    add_sub_cancel_left] at hsum
  change ((Real.log p) • ∑ t ∈ range (cap A p L), level A p L t) a a ≤ _
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  calc
    _ ≤ Real.log p * L := mul_le_mul_of_nonneg_left hsum (Real.log_natCast_nonneg _)
    _ = Real.log ((p:ℝ)^L) := by rw [Real.log_pow]; ring
    _ ≤ _ := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast Nat.pow_log_le_self p hM)


/-- The sum of the local PSD kernels has nonpositive off-diagonal entries,
while their absolute values detect logarithmic heights. -/
theorem local_kernels (A S : Finset ℕ) (M : ℕ) (hpos : ∀a∈A, 0<a) (hprime : ∀p∈S, p.Prime)
    (hc : ∀a∈A, ∀b∈A, a≠b → (a+b).primeFactors ⊆ S)
    (hM : ∀a∈A, ∀b∈A, a≠b → (a+b)/(a.gcd b) ≤ M) (hMpos : 0 < M) :
    ∃ K : ℕ → Matrix A A ℝ, (∀p∈S, (K p).PosSemidef) ∧
      (∀ p∈S, ∀a:A, K p a a ≤ Real.log M) ∧
      (∀ a b : A, a ≠ b → -(Real.log M) ≤ ∑ p ∈ S, K p a b ∧ (∑ p ∈ S, K p a b) ≤ 0) ∧
      (∀ a b : A, a ≠ b → Real.log (((a:ℕ)+(b:ℕ))/((a:ℕ).gcd b) : ℕ) /4 ≤ ∑ p ∈ S, |K p a b|) := by
  classical
  refine ⟨fun p => K A p M, fun p hp => (Matrix.posSemidef_sum _ (fun t _ =>
    level_psd A (hprime p hp) _ t)).smul (Real.log_natCast_nonneg p),
    fun p hp a => K_diag A (hprime _ hp) hMpos.ne' a (hpos _ a.property), ?_, ?_⟩
  all_goals
    intro a b hne
    have hne' := Subtype.val_injective.ne hne
    have thisM := hM a.val a.property b.val b.property hne'
    have he (p : ℕ) (hp : p∈S) := K_entry A (hprime p hp) (hpos _ a.property) (hpos _ b.property) hne thisM
    obtain ⟨hs,hl⟩ := local_entry_bounds a.val b.val M S (hpos _ a.property) (hpos _ b.property)
      hne' thisM (hc _ a.property _ b.property hne')
    simp +contextual only [he] at *
    first | exact hs | exact hl

end E126
