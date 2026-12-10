import Submission.E773.Ensemble
import Submission.E773.GramSelection

/-! Angular multiplicity and weighted selection for the offdiagonal prime ensemble.
Use signed spin (before taking the absolute value of its imaginary coordinate).
The collinearity count only needs injectivity in the second prime at fixed first prime.
-/
namespace E773.GramElim
noncomputable section
open scoped BigOperators

/-- Complex product of `a` with the conjugate of `b`. -/
def signedSpin (a b : Ang) : Ang := (a.1*b.1+a.2*b.2, a.2*b.1-a.1*b.2)

theorem signedSpin_norm (a b : Ang) : D (signedSpin a b) = D a * D b := by
  simp [D, signedSpin]; ring

theorem signedSpin_abs (a b : Ang) : ((signedSpin a b).1, |(signedSpin a b).2|) = spin a b := rfl

private theorem prime_prod_square {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (h : n^2 = p*q) : p=q := by
  have hpn : p∣n := hp.dvd_of_dvd_pow (h ▸ dvd_mul_right _ _)
  obtain ⟨k,rfl⟩ := hpn
  have hq' : p*k^2=q := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    convert h using 1; ring
  exact ((Nat.dvd_prime hq).mp ⟨_,hq'.symm⟩).resolve_left hp.ne_one

theorem reps_eq_of_parallel {l : ℕ} (B : PrimeBand l) {a b : Ang}
    (ha : a ∈ B.reps) (hb : b ∈ B.reps) (hdet : a.1*b.2-b.1*a.2=0) : a=b := by
  have hs : (a.1*b.1 + a.2*b.2)^2 = D a * D b := by
    have h := signedSpin_norm a b
    dsimp [signedSpin, D] at h ⊢
    rw [show a.2*b.1 - a.1*b.2 = 0 by linarith] at h
    simpa using h
  have hDa : 0 ≤ D a := by dsimp [D]; positivity
  have hDb : 0 ≤ D b := by dsimp [D]; positivity
  have hN : (a.1*b.1 + a.2*b.2).natAbs^2 = (D a).toNat * (D b).toNat := by
    apply Nat.cast_injective (R:=ℤ)
    push_cast
    rw [sq_abs, Int.toNat_of_nonneg hDa, Int.toNat_of_nonneg hDb, hs]
  apply B.norm_inj a ha b hb
  have heq := prime_prod_square (B.prime a ha) (B.prime b hb) hN
  simpa [Int.toNat_of_nonneg hDa,Int.toNat_of_nonneg hDb] using congrArg ((↑):ℕ→ℤ) heq

theorem signedSpin_box {l : ℕ} (B : PrimeBand l) {a b : Ang} (ha : a∈B.reps) (hb : b∈B.reps)
    (hne : a ≠ b) :
    0 < |(signedSpin a b).2| ∧ |(signedSpin a b).2| < (signedSpin a b).1 ∧
      |(signedSpin a b).1| ≤ (short l:ℤ) := by
  obtain ⟨ha₂,hba⟩ := B.octant a ha
  obtain ⟨hb₂,hbb⟩ := B.octant b hb
  have ha₁ := ha₂.trans hba
  have hb₁ := hb₂.trans hbb
  have hc : 0 < (signedSpin a b).1 := by dsimp [signedSpin]; positivity
  constructor
  · apply abs_pos.mpr
    intro he
    apply hne (reps_eq_of_parallel B ha hb ?_)
    dsimp [signedSpin] at he
    linarith
  constructor
  · apply abs_lt.mpr
    dsimp [signedSpin]
    constructor
    · nlinarith [mul_pos ha₁ (sub_pos.mpr hbb), mul_pos ha₂ (add_pos hb₁ hb₂)]
    · nlinarith [mul_pos (sub_pos.mpr hba) hb₁, mul_pos (add_pos ha₁ ha₂) hb₂]
  · have haD : 0 ≤ D a := by unfold D; positivity
    have hbD : 0 ≤ D b := by unfold D; positivity
    have h := mul_le_mul (B.band a ha).2 (B.band b hb).2 hbD (by positivity)
    rw [← signedSpin_norm] at h
    dsimp [D] at h
    rw [abs_of_pos hc]
    exact (mul_self_le_mul_self_iff hc.le (Nat.cast_nonneg (short l))).mpr
      (by nlinarith [sq_nonneg (signedSpin a b).2])

private theorem parallel_trans {u v d e p q : ℤ} (hu : u ≠ 0)
    (h : u*e-d*v = 0) (h' : u*q-p*v =0) : d*q-p*e=0 := by
  apply (mul_eq_zero.mp ?_).resolve_left hu
  linear_combination d * h' - p * h

theorem signedSpin_row_det (a b c : Ang) :
    linDet (signedSpin a b).1 (signedSpin a b).2 (signedSpin a c).1 (signedSpin a c).2 =
      -D a * (b.1*c.2-c.1*b.2) := by dsimp [linDet,D,signedSpin]; ring

/-- At most one second vertex can land in a given angular line for each first vertex. -/
theorem signedSpin_parallel_cap {l : ℕ} (B : PrimeBand l) (u v : ℤ) (hu : u ≠ 0) :
    (B.reps.offDiag.filter fun ij => linDet u v (signedSpin ij.1 ij.2).1
      (signedSpin ij.1 ij.2).2 = 0).card ≤ B.reps.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro ij hi
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hi).1).1
  rintro ⟨i,j⟩ hab ⟨i',j'⟩ hab' hi'
  dsimp at hi'
  subst i'
  obtain ⟨h,hcol⟩ := Finset.mem_filter.mp hab
  obtain ⟨h',hcol'⟩ := Finset.mem_filter.mp hab'
  obtain ⟨hi,hj,_⟩ := Finset.mem_offDiag.mp h
  obtain ⟨_,hj',_⟩ := Finset.mem_offDiag.mp h'
  change linDet u v (signedSpin i j).1 (signedSpin i j).2 = 0 at hcol
  change linDet u v (signedSpin i j').1 (signedSpin i j').2 = 0 at hcol'
  have heq : linDet (signedSpin i j).1 (signedSpin i j).2 (signedSpin i j').1
      (signedSpin i j').2 = 0 := parallel_trans hu hcol hcol'
  rw [signedSpin_row_det] at heq
  have hD : D i ≠ 0 := by
    intro hd
    have hp := B.prime i hi
    simp [hd] at hp
  have hjj : j=j' := reps_eq_of_parallel B hj hj' ((mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr hD))
  simp [hjj]

theorem ineligible_spin_sum {l Q : ℕ} (B : PrimeBand l) (p p' : PlanarAtom)
    (w : Ang × Ang → ℝ) {H η ε₁ ε₂ : ℝ} (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hw : ∀ ij ∈ B.reps.offDiag, w ij ≤ H)
    (hs : ∀ ij ∈ B.reps.offDiag, η < w ij → Measured Q ε₂ ε₁ p p' (signedSpin ij.1 ij.2))
    (hn : ¬ (Eligible (Q*(2*(short l)^2)^3) (4*Q^2*(short l)^2) ε₂
        (2*(short l:ℝ)*ε₁) p ∧ Eligible (Q*(2*(short l)^2)^3) (4*Q^2*(short l)^2) ε₂
        (2*(short l:ℝ)*ε₁) p')) :
    ∑ ij ∈ B.reps.offDiag, w ij ≤ (B.reps.offDiag.card:ℝ) * η + B.reps.card * H := by
  apply sum_le_of_few_large B.reps.offDiag w H η B.reps.card hH hη hw
  apply ineligible_small B.reps.offDiag (fun ij => signedSpin ij.1 ij.2) w _ hs _ hn
  · intro ij hi
    obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hi
    exact signedSpin_box B ha hb hne
  · intro ij hi
    obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hi
    obtain ⟨he,hed,-⟩ := signedSpin_box B ha hb hne
    exact signedSpin_parallel_cap B _ _ (he.trans hed).ne'

/-- Square-normalized off-diagonal version. The right side is `η + H/J`, not
an average on just the successful entries. -/
theorem ineligible_spin_offMean {l Q : ℕ} (B : PrimeBand l) (p p' : PlanarAtom)
    (w : Ang × Ang → ℝ) {H η ε₁ ε₂ : ℝ} (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hw : ∀ ij ∈ B.reps.offDiag, w ij ≤ H)
    (hs : ∀ ij ∈ B.reps.offDiag, η < w ij → Measured Q ε₂ ε₁ p p' (signedSpin ij.1 ij.2))
    (hn : ¬ (Eligible (Q*(2*(short l)^2)^3) (4*Q^2*(short l)^2) ε₂
        (2*(short l:ℝ)*ε₁) p ∧ Eligible (Q*(2*(short l)^2)^3) (4*Q^2*(short l)^2) ε₂
        (2*(short l:ℝ)*ε₁) p')) :
    (∑ ij ∈ B.reps.offDiag, w ij) / (B.reps.card:ℝ)^2 ≤ η + H/B.reps.card := by
  obtain hJ|hJ := Nat.eq_zero_or_pos B.reps.card
  · simp [hJ, hη]
  have hJr : 0 < (B.reps.card:ℝ) := by exact_mod_cast hJ
  apply (div_le_iff₀ (sq_pos_of_pos hJr)).mpr
  have h1 := ineligible_spin_sum B p p' w hH hη hw hs hn
  have hcap : B.reps.offDiag.card ≤ B.reps.card*B.reps.card := by simp
  have hcap' : (B.reps.offDiag.card:ℝ) ≤ (B.reps.card:ℝ)^2 := by
    rw [pow_two]; exact_mod_cast hcap
  calc
    _ ≤ _ := h1
    _ ≤ (B.reps.card:ℝ)^2*η + B.reps.card*H := by gcongr
    _ = _ := by field_simp

end
end E773.GramElim
