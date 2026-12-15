import Submission.Spread

/-! Expand walks into finite linear combinations of product atoms. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma mask_atom (s : b.Labels ι) : b.atom 1 (fun x => (b.mask s x : ℂ)) := by
  let c (p : b.Pr) : ℂ := if p ∈ b.active s then 0 else 1
  let g (p : b.Pr) (x : ZMod p.val) : ℂ :=
    if p ∈ b.active s then (if x = 0 then 1 else 0) else (if x = 0 then 2⁻¹ else 1)
  refine ⟨c, g, ?_, ?_, ?_, ?_⟩
  · intro p; unfold c; split <;> simp
  · intro p x; unfold g; split_ifs <;> norm_num
  · intro p
    calc
      _ ≤ (b.unif p).r (fun x => if x = 0 then 1 else 0) := by
        apply Law.mono
        intro x
        have ht : (2:ℂ)⁻¹ - 1 = -(2:ℂ)⁻¹ := by norm_num
        by_cases hp : p ∈ b.active s <;> by_cases hx : x = 0 <;> norm_num [c, g, hp, hx, ht]
      _ = _ := by simp [Law.r, unif, mul_ite]
  · intro x
    dsimp only [g]
    rw [← prod_mul_prod_compl (b.active s), prod_ite_of_true (fun p hp => hp),
      prod_ite_of_false (fun p hp => mem_compl.mp hp), prod_ite_zero, prod_const_one,
      ← prod_filter, prod_const]
    simp only [mask, hit, Law.zeros, Pi.zero_apply, ite_mul, one_mul, zero_mul]
    split <;> simp [inv_pow]

section
variable {b : Band} {a d : ℝ} {f g : b.Res → ℂ}

private lemma atom.shift (hf : b.atom a f) (u : b.Res) : b.atom a (fun x => f (x + u)) := by
  obtain ⟨c, v, hc, hv, hr, h⟩ := hf
  refine ⟨c, fun p x => v p (x + u p), hc, fun p x => hv p _, fun p => ?_, fun x => h _⟩
  exact (Equiv.sum_comp (Equiv.addRight (u p))
    (fun x => (p.val:ℝ)⁻¹ * ‖v p x - c p‖)).le.trans (hr p)

private lemma atom.conjugate (hf : b.atom a f) : b.atom a (fun x => conj (f x)) := by
  obtain ⟨c, v, hc, hv, hr, h⟩ := hf
  refine ⟨fun p => conj (c p), fun p x => conj (v p x), ?_, ?_, ?_, ?_⟩
  · simpa using hc
  · simpa using hv
  · simpa only [← map_sub, Complex.norm_conj] using hr
  · intro x; simp only [h, map_prod]

private lemma atom.mul (hf : b.atom a f) (hg : b.atom d g) :
    b.atom (a + d) (fun x => f x * g x) := by
  obtain ⟨c, v, hc, hv, hr, h⟩ := hf
  obtain ⟨c', v', hc', hv', hr', h'⟩ := hg
  refine ⟨fun p => c p * c' p, fun p x => v p x * v' p x, ?_, ?_, ?_, ?_⟩
  · intro p; rw [norm_mul]; exact mul_le_one₀ (hc p) (norm_nonneg _) (hc' p)
  · intro p x; rw [norm_mul]; exact mul_le_one₀ (hv p x) (norm_nonneg _) (hv' p x)
  · intro p
    rw [add_mul]
    refine le_trans ((b.unif p).mono (g := fun x => ‖v p x - c p‖ + ‖v' p x - c' p‖) ?_) ?_
    · intro x
      rw [show v p x * v' p x - c p * c' p =
        (v p x - c p) * v' p x + c p * (v' p x - c' p) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hv' p x))
        (mul_le_of_le_one_left (norm_nonneg _) (hc p))
    · rw [Law.r_add]; exact add_le_add (hr p) (hr' p)
  · intro x; simp only [h, h', prod_mul_distrib]

end

/-- A finite linear combination of atoms, with an upper bound for the ℓ¹ cost. -/
private inductive Poly (b : Band) (a : ℝ) : ℝ → (b.Res → ℂ) → Prop where
  | single {f} (hf : b.atom a f) : Poly b a 1 f
  | scale {k m : ℝ} {f} (z : ℂ) (hk : 0 ≤ k) (hz : ‖z‖ ≤ k) (hf : Poly b a m f) :
      Poly b a (k * m) (fun x => z * f x)
  | sum {α : Type} {m : ℝ} (S : Finset α) {F : b.Res → α → ℂ}
      (hf : ∀ i, Poly b a m (fun x => F x i)) :
      Poly b a (S.card * m) (fun x => ∑ i ∈ S, F x i)

namespace Poly
variable {b : Band} {a d m n : ℝ} {f g : b.Res → ℂ}

private lemma shift (hf : Poly b a m f) (u : b.Res) : Poly b a m (fun x => f (x + u)) := by
  induction hf with
  | single h => exact .single (h.shift u)
  | scale z hk hz _ ih => exact .scale z hk hz ih
  | sum S _ ih => exact .sum S ih

private lemma conjugate (hf : Poly b a m f) : Poly b a m (fun x => conj (f x)) := by
  induction hf with
  | single h => exact .single h.conjugate
  | scale z hk hz _ ih =>
    simp only [map_mul]
    exact .scale (conj z) hk (by simpa using hz) ih
  | sum S _ ih =>
    simp only [map_sum]
    exact .sum S ih

private lemma mul (hf : Poly b a m f) (hg : Poly b d n g) :
    Poly b (a + d) (m * n) (fun x => f x * g x) := by
  induction hf with
  | single h =>
    rw [one_mul]
    induction hg with
    | single h' => exact .single (h.mul h')
    | scale z hk hz _ ih =>
      simp only [mul_left_comm _ z]
      exact .scale z hk hz ih
    | sum S _ ih =>
      simp only [mul_sum]
      exact .sum S ih
  | scale z hk hz _ ih =>
    simp only [mul_assoc]
    exact .scale z hk hz ih
  | sum S _ ih =>
    simp only [mul_assoc, sum_mul]
    exact .sum S ih

private lemma gap_le (hf : Poly b a m f) (A : ℤ) (H : ℕ) (E : ℝ)
    (hE : ∀ v : b.Res → ℂ, b.atom a v → ‖b.gap A H v‖ ≤ E) : ‖b.gap A H f‖ ≤ m * E := by
  induction hf with
  | single h => rw [one_mul]; exact hE _ h
  | scale z hk hz _ ih =>
    rw [gap, Law.c_mul, ← mul_sum, mul_left_comm (H:ℂ) z, ← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul hz ih (norm_nonneg _) hk
  | sum S _ ih =>
    rw [gap, Law.c_sum, mul_sum, sum_comm, ← sum_sub_distrib, mul_assoc]
    apply (norm_sum_le _ _).trans
    simpa only [gap, sum_const, nsmul_eq_mul] using sum_le_sum (s := S) (fun i _ => ih i)

end Poly

private lemma walk_poly (C : b.Coef ι) (D j : ℕ) (θ : ℝ) (rev : Bool) (s z : b.Labels ι)
    (K : ℝ) (hk : 0 ≤ K) (hK : ∀ s z d, ‖C s z d‖ ≤ K) :
    Poly b (2*j) (((Fintype.card (b.Labels ι):ℝ)*D*K)^j) (b.walk C D θ j rev (b.vac z) s) := by
  induction j generalizing rev s with
  | zero =>
    have ha : b.atom 0 (fun _ => (1:ℂ)) := by
      refine ⟨fun _ => 1, fun _ _ => 1, ?_, ?_, ?_, ?_⟩ <;> simp
    simpa [walk, vac] using! Poly.scale (if s = z then 1 else 0) zero_le_one
      (by split <;> simp) (Poly.single ha)
  | succ j ih =>
    rw [walk, Nat.cast_succ, show (2:ℝ) * (j+1) = (1+1) + 2*j by ring,
      pow_succ', mul_assoc, mul_assoc]
    unfold hop
    refine .sum univ (fun t => ?_)
    nth_rw 1 [← card_range D]
    refine .sum (range D) (fun d => ?_)
    have hz : ‖b.face C rev s t d * e (θ * jump rev d)‖ ≤ K := by
      rw [norm_mul, norm_e, mul_one]
      cases rev <;> simp [face, hK]
    have hm := (b.mask_atom s).mul ((b.mask_atom t).shift (jump rev d))
    have hp := (Poly.single hm).mul ((ih (!rev) t).shift (jump rev d))
    simpa only [entry, Complex.ofReal_mul, one_mul, mul_assoc, mul_left_comm, mul_comm] using
      Poly.scale _ hk hz hp

theorem walk_discrep (C : b.Coef ι) (D j : ℕ) (θ : ℝ) (rev : Bool) (s z : b.Labels ι)
    (A : ℤ) (H : ℕ) (K E : ℝ) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hK : ∀ s z d, ‖C s z d‖ ≤ K)
    (hE : ∀ f : b.Res → ℂ, b.atom (4*j) f → ‖b.gap A H f‖ ≤ E) :
    ‖b.gap A H (fun x => ((‖b.walk C D θ j rev (b.vac z) s x‖^2 : ℝ):ℂ))‖ ≤
      ((((Fintype.card (b.Labels ι):ℝ)*D*K)^j)^2)*E := by
  have p := b.walk_poly C D j θ rev s z K hk hK
  have h := p.conjugate.mul p
  rw [show (2:ℝ)*j + 2*j = 4*j by ring] at h
  simp only [Complex.conj_mul', ← Complex.ofReal_pow] at h
  exact (h.gap_le A H E hE).trans (mul_le_mul_of_nonneg_right (pow_two _).symm.le he)

end E821.Band
