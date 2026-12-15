import Submission.Spread

/-! Dyadic amplification for alternating finite-range operators. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

private def pairing (R : ℕ) (f g : b.Labels ι → ℤ → ℂ) : ℂ :=
  ∑ s, ∑ t ∈ Icc (-(R:ℤ)) R, conj (f s t) * g s t

private lemma sq_nn (R : ℕ) (f : b.Labels ι → ℤ → ℂ) : 0 ≤ b.sq R f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private lemma pairing_self (R : ℕ) (f : b.Labels ι → ℤ → ℂ) :
    ‖b.pairing R f f‖ = b.sq R f := by
  have h : b.pairing R f f = (b.sq R f : ℂ) := by
    simp [pairing, sq, Complex.conj_mul']
  rw [h, Complex.norm_real, Real.norm_of_nonneg (b.sq_nn R f)]

private lemma pairing_le {R S : ℕ} (hRS : R ≤ S) (f g : b.Labels ι → ℤ → ℂ)
    {F a : ℝ} (ha : 0 ≤ a) (hf : b.sq R f ≤ F) (hg : b.sq S g ≤ a^2 * F) :
    ‖b.pairing R f g‖ ≤ a * F := by
  have hF := (b.sq_nn R f).trans hf
  have h : b.sq R g ≤ b.sq S g := by
    refine sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro t ht
    simp only [mem_Icc] at ht ⊢
    omega
  have hc := ccs ((univ : Finset (b.Labels ι)) ×ˢ Icc (-(R:ℤ)) R)
    (fun p => conj (f p.1 p.2)) (fun p => g p.1 p.2)
  simp only [sum_product, Complex.norm_conj] at hc
  apply le_of_sq_le_sq _ (mul_nonneg ha hF)
  calc
    _ ≤ b.sq R f * b.sq R g := hc
    _ ≤ F * (a^2 * F) := mul_le_mul hf (h.trans hg) (b.sq_nn R g) hF
    _ = _ := by ring

private lemma jump_bound (rev : Bool) {d D : ℕ} (hd : d ∈ range D) :
    -(D:ℤ) ≤ jump rev d ∧ jump rev d ≤ (D:ℤ) := by
  rw [mem_range] at hd
  cases rev <;> simp only [jump, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma boxed_stroll (C : b.Coef ι) (D R n : ℕ) (rev : Bool)
    (g : b.Labels ι → ℤ → ℂ) (hbox : b.boxed R g) :
    b.boxed (R+n*D) (b.stroll C D n rev g) := by
  induction n generalizing rev with
  | zero => simpa [stroll]
  | succ n ih =>
    rw [Nat.succ_mul, ← add_assoc, stroll]
    intro s t ht
    refine sum_eq_zero fun z _ => sum_eq_zero fun d hd => mul_eq_zero_of_right _ ?_
    apply ih (!rev) z
    have := jump_bound rev hd
    rw [← not_le, abs_le] at ht ⊢
    omega

private lemma reorder (I : Finset ℤ) (D : ℕ) (u : b.Labels ι → ℤ → b.Labels ι → ℕ → ℂ) :
    (∑ s, ∑ t ∈ I, ∑ z, ∑ d ∈ range D, u s t z d) =
      ∑ s, ∑ z, ∑ d ∈ range D, ∑ t ∈ I, u s t z d := by
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_comm

private lemma shop_adj (C : b.Coef ι) (D R : ℕ) (rev : Bool)
    (f g : b.Labels ι → ℤ → ℂ) (hf : b.boxed R f) :
    b.pairing (R+D) (b.shop C D rev f) g = b.pairing R f (b.shop C D (!rev) g) := by
  simp only [pairing, shop, map_sum, sum_mul, mul_sum]
  rw [b.reorder, b.reorder, sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun s _ => sum_congr rfl fun d hd => ?_
  have hj (t : ℤ) : t + jump (!rev) d + jump rev d = t := by
    cases rev <;> simp [jump]
  symm
  refine sum_of_injOn (fun t => t + jump (!rev) d) (add_left_injective _).injOn ?_ ?_ ?_
  · intro t ht
    have := jump_bound (!rev) hd
    simp only [SetLike.mem_coe, mem_Icc] at ht ⊢
    omega
  · intro t _ ht
    have hout : (R:ℤ) < |t + jump rev d| := by
      by_contra! h
      apply ht
      refine ⟨t + jump rev d, mem_Icc.mpr (abs_le.mp h), ?_⟩
      dsimp
      rw [add_right_comm, hj]
    simp [hf _ _ hout]
  · intro t _
    have he : conj (b.entry C rev s z d (↑(t + jump (!rev) d) : b.Res)) =
        b.entry C (!rev) z s d t := by
      simp only [entry, ← Int.cast_add, hj, map_mul, Complex.conj_ofReal]
      cases rev <;> simp [face, mul_comm]
    rw [hj, map_mul, he]
    ring

-- Move the left stroll across the pairing, accumulating steps on the right.
private lemma stroll_adj (C : b.Coef ι) (D R n : ℕ) (rev : Bool)
    (g : b.Labels ι → ℤ → ℂ) (hbox : b.boxed R g) :
    ∃ w, ∀ m, b.pairing (R+n*D) (b.stroll C D n rev g) (b.stroll C D m rev g) =
      b.pairing R g (b.stroll C D (n+m) w g) := by
  induction n generalizing rev with
  | zero => exact ⟨rev, fun m => by simp [stroll]⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (!rev)
    refine ⟨w, fun m => ?_⟩
    rw [Nat.succ_mul, ← add_assoc, stroll, b.shop_adj _ _ _ _ _ _ (b.boxed_stroll C D R n _ g hbox),
      Nat.succ_add, ← Nat.add_succ]
    simpa only [stroll, Bool.not_not] using hw (m+1)

/-- Bounds on dyadic alternating strolls control the original test. -/
theorem amplify (C : b.Coef ι) (D R r : ℕ) (f g : b.Labels ι → ℤ → ℂ) (F a : ℝ)
    (ha : 0 ≤ a) (hf : b.sq R f ≤ F) (hg : b.sq R g ≤ F) (hbox : b.boxed R g)
    (hh : ∀ rev : Bool, b.sq (R+2^r*D) (b.stroll C D (2^r) rev g) ≤ (a^(2^r))^2 * F) :
    ‖b.test C D R f g‖ ≤ a*F := by
  induction r with
  | zero =>
    have h : b.sq (R+D) (b.shop C D false g) ≤ a^2 * F := by
      simpa [stroll] using hh false
    exact b.pairing_le (Nat.le_add_right R D) f _ ha hf h
  | succ r ih =>
    apply ih
    intro rev
    obtain ⟨w, hw⟩ := b.stroll_adj C D R (2^r) rev g hbox
    rw [← b.pairing_self, hw, ← pow_mul, Nat.mul_two]
    rw [pow_succ (2:ℕ), Nat.mul_two] at hh
    exact b.pairing_le (Nat.le_add_right R _) g _ (by positivity) hg (hh w)

end E821.Band
