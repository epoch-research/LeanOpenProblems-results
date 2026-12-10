import Submission.Common

open scoped BigOperators

namespace Erdos126Proof

noncomputable section

variable {ι κ : Type*}

/-- The quadratic form of a kernel, restricted to a finite set. -/
def qform (A : Finset ι) (G : ι → ι → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, v a * v b * G a b

/-- The trace of a kernel, restricted to a finite set. -/
def kernelTrace (A : Finset ι) (G : ι → ι → ℝ) : ℝ :=
  ∑ a ∈ A, G a a

/-- Quadratic forms commute with finite sums of kernels. -/
theorem qform_sum_kernel (A : Finset ι) (S : Finset κ)
    (G : κ → ι → ι → ℝ) (v : ι → ℝ) :
    qform A (fun a b => ∑ p ∈ S, G p a b) v =
      ∑ p ∈ S, qform A (G p) v := by
  unfold qform
  simp only [Finset.mul_sum]
  calc
    (∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, v a * v b * G p a b) =
        ∑ a ∈ A, ∑ p ∈ S, ∑ b ∈ A, v a * v b * G p a b := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = ∑ p ∈ S, ∑ a ∈ A, ∑ b ∈ A, v a * v b * G p a b :=
      Finset.sum_comm

/-- A finite sum of positive semidefinite kernels is positive semidefinite. -/
theorem psdOn_sum_kernel (A : Finset ι) (S : Finset κ)
    (G : κ → ι → ι → ℝ) (hPSD : ∀ p ∈ S, PSDOn A (G p)) :
    PSDOn A (fun a b => ∑ p ∈ S, G p a b) := by
  intro v
  change 0 ≤ qform A (fun a b => ∑ p ∈ S, G p a b) v
  rw [qform_sum_kernel]
  exact Finset.sum_nonneg fun p hp => hPSD p hp v

/-- Adding positive semidefinite kernels can only increase a quadratic form. -/
theorem qform_le_sum_kernel (A : Finset ι) (S : Finset κ)
    (G : κ → ι → ι → ℝ) (hPSD : ∀ p ∈ S, PSDOn A (G p))
    {p : κ} (hp : p ∈ S) (v : ι → ℝ) :
    qform A (G p) v ≤ qform A (fun a b => ∑ q ∈ S, G q a b) v := by
  rw [qform_sum_kernel]
  exact Finset.single_le_sum (fun q hq => hPSD q hq v) hp

/-- For a kernel with nonpositive off-diagonal entries, a sign vector has
quadratic form at most twice the trace minus the quadratic form of `1`. -/
theorem qform_sign_le_two_trace_sub (A : Finset ι) (H : ι → ι → ℝ)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → H a b ≤ 0)
    (σ : ι → ℝ) (hσ : ∀ a ∈ A, σ a = 1 ∨ σ a = -1) :
    qform A H σ ≤ 2 * kernelTrace A H - qform A H (fun _ => 1) := by
  classical
  have hrow (a : ι) (ha : a ∈ A) :
      (∑ b ∈ A, σ a * σ b * H a b) ≤ 2 * H a a - ∑ b ∈ A, H a b := by
    calc
      (∑ b ∈ A, σ a * σ b * H a b) ≤
          ∑ b ∈ A, (2 * (if b = a then H a a else 0) - H a b) := by
        apply Finset.sum_le_sum
        intro b hb
        by_cases hba : b = a
        · subst b
          rcases hσ a ha with h | h <;> simp [h] <;> linarith
        · have hab : a ≠ b := Ne.symm hba
          have hH := hoff a ha b hb hab
          rcases hσ a ha with haσ | haσ <;>
            rcases hσ b hb with hbσ | hbσ <;>
            simp [hba, haσ, hbσ] <;> linarith
      _ = 2 * H a a - ∑ b ∈ A, H a b := by
        simp [Finset.sum_sub_distrib, ha]
  calc
    qform A H σ ≤ ∑ a ∈ A, (2 * H a a - ∑ b ∈ A, H a b) :=
      Finset.sum_le_sum hrow
    _ = 2 * kernelTrace A H - qform A H (fun _ => 1) := by
      simp [kernelTrace, qform, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The elementary signed trace bound for a positive semidefinite kernel. -/
theorem qform_sign_le_two_trace (A : Finset ι) (H : ι → ι → ℝ)
    (hPSD : PSDOn A H)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → H a b ≤ 0)
    (σ : ι → ℝ) (hσ : ∀ a ∈ A, σ a = 1 ∨ σ a = -1) :
    qform A H σ ≤ 2 * kernelTrace A H := by
  have hbound := qform_sign_le_two_trace_sub A H hoff σ hσ
  have hnonneg : 0 ≤ qform A H (fun _ => 1) := hPSD _
  linarith

/-- Twice the negative part is the absolute value minus the original value. -/
theorem two_mul_max_neg (t : ℝ) : 2 * max (-t) 0 = |t| - t := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right (neg_nonpos.mpr ht), abs_of_nonneg ht]
    ring
  · rw [max_eq_left (neg_nonneg.mpr ht), abs_of_nonpos ht]
    ring

/-- Switching a kernel to its entrywise absolute value identifies its total
negative part with a difference of quadratic forms. -/
theorem qform_switching_negativePart (A : Finset ι)
    (G c : ι → ι → ℝ) (σ : ι → ℝ)
    (hc : ∀ a ∈ A, ∀ b ∈ A, c a b = max (-(G a b)) 0)
    (hswitch : ∀ a ∈ A, ∀ b ∈ A, σ a * σ b * G a b = |G a b|) :
    2 * (∑ a ∈ A, ∑ b ∈ A, c a b) =
      qform A G σ - qform A G (fun _ => 1) := by
  calc
    2 * (∑ a ∈ A, ∑ b ∈ A, c a b) =
        ∑ a ∈ A, ∑ b ∈ A, (σ a * σ b * G a b - G a b) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [hc a ha b hb, hswitch a ha b hb]
      exact two_mul_max_neg (G a b)
    _ = qform A G σ - qform A G (fun _ => 1) := by
      simp [qform, Finset.sum_sub_distrib]

/-- Each switchable PSD summand has total negative part at most the trace of
the sum kernel. Only the sum kernel needs nonpositive off-diagonal entries. -/
theorem sum_negativePart_le_total_trace (A : Finset ι) (S : Finset κ)
    (G c : κ → ι → ι → ℝ)
    (hPSD : ∀ p ∈ S, PSDOn A (G p))
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (∑ p ∈ S, G p a b) ≤ 0)
    {p : κ} (hp : p ∈ S)
    (hc : ∀ a ∈ A, ∀ b ∈ A, c p a b = max (-(G p a b)) 0)
    (hswitch : ∃ σ : ι → ℝ,
      (∀ a ∈ A, σ a = 1 ∨ σ a = -1) ∧
      (∀ a ∈ A, ∀ b ∈ A, σ a * σ b * G p a b = |G p a b|)) :
    (∑ a ∈ A, ∑ b ∈ A, c p a b) ≤
      kernelTrace A (fun a b => ∑ q ∈ S, G q a b) := by
  obtain ⟨σ, hσ, habs⟩ := hswitch
  have hdom := qform_le_sum_kernel A S G hPSD hp σ
  have htrace := qform_sign_le_two_trace A (fun a b => ∑ q ∈ S, G q a b)
    (psdOn_sum_kernel A S G hPSD) hoff σ hσ
  have heq := qform_switching_negativePart A (G p) (c p) σ hc habs
  have hnonneg : 0 ≤ qform A (G p) (fun _ => 1) := hPSD p hp _
  linarith

/-- Summing the per-kernel bound costs one factor of the number of kernels. -/
theorem total_negativePart_le_card_mul_trace (A : Finset ι) (S : Finset κ)
    (G c : κ → ι → ι → ℝ)
    (hPSD : ∀ p ∈ S, PSDOn A (G p))
    (hc : ∀ p ∈ S, ∀ a ∈ A, ∀ b ∈ A, c p a b = max (-(G p a b)) 0)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (∑ p ∈ S, G p a b) ≤ 0)
    (hswitch : ∀ p ∈ S, ∃ σ : ι → ℝ,
      (∀ a ∈ A, σ a = 1 ∨ σ a = -1) ∧
      (∀ a ∈ A, ∀ b ∈ A, σ a * σ b * G p a b = |G p a b|)) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, c p a b) ≤
      (S.card : ℝ) * kernelTrace A (fun a b => ∑ p ∈ S, G p a b) := by
  calc
    (∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, c p a b) =
        ∑ p ∈ S, ∑ a ∈ A, ∑ b ∈ A, c p a b := by
      simpa [qform] using qform_sum_kernel A S c (fun _ => 1)
    _ ≤ ∑ _p ∈ S, kernelTrace A (fun a b => ∑ q ∈ S, G q a b) := by
      apply Finset.sum_le_sum
      intro p hp
      exact sum_negativePart_le_total_trace A S G c hPSD hoff hp
        (hc p hp) (hswitch p hp)
    _ = (S.card : ℝ) * kernelTrace A (fun a b => ∑ p ∈ S, G p a b) := by
      simp

/-- A uniform bound on the diagonal entries bounds the trace of the sum. -/
theorem total_kernel_trace_le (A : Finset ι) (S : Finset κ)
    (G : κ → ι → ι → ℝ) (β : ℝ)
    (hdiag : ∀ p ∈ S, ∀ a ∈ A, G p a a ≤ β) :
    kernelTrace A (fun a b => ∑ p ∈ S, G p a b) ≤
      (A.card : ℝ) * (S.card : ℝ) * β := by
  calc
    kernelTrace A (fun a b => ∑ p ∈ S, G p a b) ≤
        ∑ _a ∈ A, ∑ _p ∈ S, β := by
      apply Finset.sum_le_sum
      intro a ha
      exact Finset.sum_le_sum fun p hp => hdiag p hp a ha
    _ = (A.card : ℝ) * (S.card : ℝ) * β := by
      simp [mul_assoc]

/-- Lower-bounding every ordered distinct pair gives the expected
`m * (m - 1)` lower bound; only nonnegativity is needed on the diagonal. -/
theorem sum_pair_lower_bound (A : Finset ι) (C : ι → ι → ℝ) (α : ℝ)
    (hdiag : ∀ a ∈ A, 0 ≤ C a a)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → α ≤ C a b) :
    (A.card : ℝ) * ((A.card : ℝ) - 1) * α ≤
      ∑ a ∈ A, ∑ b ∈ A, C a b := by
  classical
  have hrow (a : ι) (ha : a ∈ A) :
      (A.card : ℝ) * α ≤ (∑ b ∈ A, C a b) + α := by
    calc
      (A.card : ℝ) * α = ∑ _b ∈ A, α := by simp
      _ ≤ ∑ b ∈ A, (C a b + if b = a then α else 0) := by
        apply Finset.sum_le_sum
        intro b hb
        by_cases hba : b = a
        · subst b
          simpa using hdiag a ha
        · simpa [hba] using hoff a ha b hb (Ne.symm hba)
      _ = (∑ b ∈ A, C a b) + α := by
        simp [Finset.sum_add_distrib, ha]
  have hsum := Finset.sum_le_sum hrow
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
  nlinarith only [hsum]

/-- The elementary finite-kernel cardinality bound.

No symmetry assumption, spectral theorem, or square root is needed. The
negative-part identity is assumed on all pairs; a separate zero-diagonal
assumption on `c` is unnecessary. -/
theorem gram_card_bound (A : Finset ι) (S : Finset κ)
    (G c : κ → ι → ι → ℝ) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hPSD : ∀ p ∈ S, PSDOn A (G p))
    (hc : ∀ p ∈ S, ∀ a ∈ A, ∀ b ∈ A, c p a b = max (-(G p a b)) 0)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (∑ p ∈ S, G p a b) ≤ 0)
    (hswitch : ∀ p ∈ S, ∃ σ : ι → ℝ,
      (∀ a ∈ A, σ a = 1 ∨ σ a = -1) ∧
      (∀ a ∈ A, ∀ b ∈ A, σ a * σ b * G p a b = |G p a b|))
    (hdiag : ∀ p ∈ S, ∀ a ∈ A, G p a a ≤ β)
    (hlower : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → α ≤ ∑ p ∈ S, c p a b) :
    (A.card : ℝ) ≤ 1 + (S.card : ℝ) ^ 2 * β / α := by
  have hlow : (A.card : ℝ) * ((A.card : ℝ) - 1) * α ≤
      ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, c p a b := by
    apply sum_pair_lower_bound A (fun a b => ∑ p ∈ S, c p a b) α _ hlower
    intro a ha
    apply Finset.sum_nonneg
    intro p hp
    rw [hc p hp a ha a ha]
    exact le_max_right _ _
  have htrace := total_kernel_trace_le A S G β hdiag
  have hupp : (∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, c p a b) ≤
      (A.card : ℝ) * (S.card : ℝ) ^ 2 * β := by
    calc
      (∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, c p a b) ≤
          (S.card : ℝ) * kernelTrace A (fun a b => ∑ p ∈ S, G p a b) :=
        total_negativePart_le_card_mul_trace A S G c hPSD hc hoff hswitch
      _ ≤ (S.card : ℝ) * ((A.card : ℝ) * (S.card : ℝ) * β) :=
        mul_le_mul_of_nonneg_left htrace (Nat.cast_nonneg S.card)
      _ = (A.card : ℝ) * (S.card : ℝ) ^ 2 * β := by ring
  have hcombined := hlow.trans hupp
  by_cases hA : A.card = 0
  · have hquot : 0 ≤ (S.card : ℝ) ^ 2 * β / α :=
      div_nonneg (mul_nonneg (sq_nonneg _) hβ) (le_of_lt hα)
    simp only [hA, Nat.cast_zero]
    linarith
  · have hmpos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
    have hcancel : ((A.card : ℝ) - 1) * α ≤ (S.card : ℝ) ^ 2 * β := by
      apply le_of_mul_le_mul_left (a := (A.card : ℝ)) _ hmpos
      simpa only [mul_assoc] using hcombined
    have hdiv : (A.card : ℝ) - 1 ≤ (S.card : ℝ) ^ 2 * β / α :=
      (le_div_iff₀ hα).mpr hcancel
    linarith

/-- If a finite sum is negative, its total negative part is strictly larger
than every individual summand. This uses only nonnegativity of positive parts. -/
theorem entry_lt_sum_negativePart_of_sum_neg (S : Finset κ) (g c : κ → ℝ)
    (hc : ∀ p ∈ S, c p = max (-(g p)) 0)
    (hneg : (∑ p ∈ S, g p) < 0) {p : κ} (hp : p ∈ S) :
    g p < ∑ q ∈ S, c q := by
  have hcp : 0 ≤ c p := by
    rw [hc p hp]
    exact le_max_right _ _
  have hnonneg (q : κ) (hq : q ∈ S) : 0 ≤ g q + c q := by
    rw [hc q hq]
    have hmax := le_max_left (-(g q)) 0
    linarith
  have hsingle := Finset.single_le_sum hnonneg hp
  rw [Finset.sum_add_distrib] at hsingle
  linarith

/-- A close cluster, viewed from a point far from all of it, has at most as
many elements as there are kernels.

The fork assumption is needed only at the displayed threshold `δ`. The
closeness assumption is needed only on distinct pairs. No PSD or switching
assumption is used in this pigeonhole argument. -/
theorem far_cluster_card_le (A B : Finset ι) (S : Finset κ)
    (G c : κ → ι → ι → ℝ) (x : ι) (δ : ℝ)
    (hBA : B ⊆ A) (hx : x ∈ A) (hxB : x ∉ B) (hδ : 0 ≤ δ)
    (hc : ∀ p ∈ S, ∀ a ∈ A, ∀ b ∈ A, c p a b = max (-(G p a b)) 0)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (∑ p ∈ S, G p a b) < 0)
    (hfork : ∀ p ∈ S, ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
      u ≠ v → u ≠ w → v ≠ w → 0 ≤ δ →
      δ < c p u v → δ < c p u w → δ < G p v w)
    (hclose : ∀ y ∈ B, ∀ z ∈ B, y ≠ z → (∑ p ∈ S, c p y z) ≤ δ)
    (hfar : ∀ b ∈ B, (S.card : ℝ) * δ < ∑ p ∈ S, c p x b) :
    B.card ≤ S.card := by
  classical
  have hex : ∀ b : B, ∃ p : S, δ < c p x b := by
    intro b
    have hp : ∃ p ∈ S, δ < c p x b := by
      by_contra h
      push Not at h
      have hsum : (∑ p ∈ S, c p x b) ≤ (S.card : ℝ) * δ := by
        calc
          (∑ p ∈ S, c p x b) ≤ ∑ _p ∈ S, δ := Finset.sum_le_sum h
          _ = (S.card : ℝ) * δ := by simp
      exact (not_lt_of_ge hsum) (hfar b b.property)
    obtain ⟨p, hpS, hplt⟩ := hp
    exact ⟨⟨p, hpS⟩, hplt⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro y z hyz
    apply Subtype.ext
    by_contra hne
    have hyA : (y : ι) ∈ A := hBA y.property
    have hzA : (z : ι) ∈ A := hBA z.property
    have hxy : x ≠ (y : ι) := fun h => hxB (h.symm ▸ y.property)
    have hxz : x ≠ (z : ι) := fun h => hxB (h.symm ▸ z.property)
    have hfz : δ < c (f y) x z := by
      rw [hyz]
      exact hf z
    have hpositive : δ < G (f y) y z :=
      hfork (f y) (f y).property x hx y hyA z hzA hxy hxz hne hδ (hf y) hfz
    have hentry : G (f y) y z < ∑ p ∈ S, c p y z :=
      entry_lt_sum_negativePart_of_sum_neg S (fun p => G p y z) (fun p => c p y z)
        (fun p hp => hc p hp y hyA z hzA) (hoff y hyA z hzA hne) (f y).property
    have hclose' := hclose y y.property z z.property hne
    linarith
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

end

end Erdos126Proof

#print axioms Erdos126Proof.qform_sign_le_two_trace_sub
#print axioms Erdos126Proof.sum_negativePart_le_total_trace
#print axioms Erdos126Proof.gram_card_bound
#print axioms Erdos126Proof.far_cluster_card_le
