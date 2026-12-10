import Submission.ChirpDict773
import Submission.LiftKernel773

/-! Independent checks of normalization, a purely imaginary correlation, signed masses,
and the two family-level adapters into the existing scalar lift. No analytic premise is assumed true. -/
namespace ChirpDict773Consumer
noncomputable section
open ChirpDict773 Finset Filter Scales773 Erdos773.Native Finish773 P773Kernel LiftKernel773
open scoped ComplexConjugate

example (n : ℕ) : Dict (H n) := dict n
example {n : ℕ} (x : I n → ℝ) : extend x = extC x := rfl
example (n : ℕ) : (-1 : I n → ℝ) ∈ H n := neg_one_mem n

private def spike : I 1 → ℝ := fun i => if i = 2 then 3 else 0

private lemma spike_corr (t h : ℝ) : corr spike t h = chirp t h 1 := by
  simp [corr, I, spike, apply_ite Complex.ofReal, ite_mul, coord, mul_div_cancel_left₀]

private lemma quarter : P773Osc1D.e (1/4) = Complex.I := by
  unfold P773Osc1D.e
  rw [show 2*Real.pi*(1/4) = Real.pi / 2 by ring]
  push_cast; rw [mul_comm, Complex.exp_pi_div_two_mul_I]

private lemma imag_spike : corr spike 0 (1/4) = Complex.I := by
  rw [spike_corr, chirp]; simpa only [zero_mul, Int.cast_one, mul_one, zero_add] using quarter

example : nativeCorr spike 0 (1/4) = 3 * Complex.I := by rw [nativeCorr_eq, imag_spike]; norm_num [nativeScale]
example : ∃ θ, ip spike (atom 1 θ 0 (1/4)) = 1 := by
  simpa only [imag_spike, Complex.norm_I] using exists_ip_atom_eq_norm_corr spike 0 (1/4)
example : Gamma spike = 1 := by
  have hg := norm_corr_le_Gamma spike 0 (1/4)
  rw [imag_spike, Complex.norm_I] at hg
  refine le_antisymm (biasLe_iff_Gamma.mp (biasLe_iff_corr.mpr fun t h => ?_)) hg
  simp only [spike_corr, chirp, P773Osc1D.norm_e, le_refl]

-- A genuine atom in the zero-length-root case: probability mean 1, kernel μ=0.
example : corr (1 : I 0 → ℝ) 0 0 = 1 := by simp [corr, I, chirp, P773Osc1D.e]
example : nativeCorr (1 : I 0 → ℝ) 0 0 = 0 := by simp [nativeCorr_eq, nativeScale]
example (n : ℕ) : ∃ p : ChirpDict773.Poly, p.mass = 1 ∧ p.Matches (-1 : I n → ℝ) := by
  have h : AtMass (H n) (-1) (-1 : I n → ℝ) := ⟨1, one_mem _, by simp⟩
  obtain ⟨p,_,hm,hp⟩ := atMass_poly_abs h
  exact ⟨p, by simpa using hm, hp⟩

abbrev X {α : Type*} (k : α → ℕ) (i : α) : ℝ := N (k i)
abbrev HD {α : Type*} (k : α → ℕ) (i : α) := H (N (k i))

/-- A mixed inverse need only be supplied for the native scalar chirp bias. -/
theorem mixed_of_nativeGamma {α : Type*} {U : Ultrafilter α} {k : α → ℕ} (hN : Tendsto (fun i => N (k i)) U atTop)
    (inv : ∀ y g z : (i : α) → V (k i), (∀ i, Box (y i) 1) → (∀ i, Box (g i) 1) → (∀ i, Box (z i) 1) →
      Tiny U (X k) (fun i => nativeGamma (y i)) →
      Tiny U (X k) (fun i => B (k i) (y i) (z i) (g i) (z i)) ∧ Tiny U (X k) (fun i => B (k i) (z i) (y i) (z i) (g i))) :
    SequentialMixedInv U (X k) (fun i => slices (k i)) (HD k) := by
  refine sequentialMixedInv_of_raw hN (Eventually.of_forall fun i => one_mem _) ?_
  intro y g z hy hg hz hcut
  exact inv y g z hy hg hz (tiny_nativeGamma_of_bias hN y hcut)

/-- An unstructured finite pair-symbol list. It can vary arbitrarily with the scale. -/
structure PairList where
  m : ℕ
  a : Fin m → ℂ
  t : Fin m → ℝ
  h : Fin m → ℝ
  u : Fin m → ℝ
  l : Fin m → ℝ

def PairList.mass (v : PairList) : ℝ := ∑ j, ‖v.a j‖

def PairList.mean (v : PairList) (n : ℕ) : ℂ :=
  ∑ j, v.a j * (mu n (chirp (v.t j) (v.h j)) * mu n (chirp (v.u j) (v.l j)))

def PairList.matrix (v : PairList) (k : ℕ) : ℂ :=
  ∑ i, ∑ j, (v.a i * conj (v.a j)) * form (P k) (N k) (S k) true
    (chirp (v.t i) (v.h i)) (chirp (v.u i) (v.l i)) (chirp (v.t j) (v.h j)) (chirp (v.u j) (v.l j))

/-- A structured positivity estimate on the stated native chirp matrices is precisely
sufficient for the atomic input. No bound on list *length* is used in this transfer. -/
theorem atomic_of_matrix {α : Type*} {U : Ultrafilter α} {k : α → ℕ} (hN : Tendsto (fun i => N (k i)) U atTop)
    (pos : ∀ v : α → PairList, Subpow U (X k) (fun i => (v i).mass) →
      ∃ e : α → ℝ, Tiny U (X k) e ∧ ∀ᶠ i in U,
        c * ‖(v i).mean (N (k i))‖^2 - e i ≤ ((v i).matrix (k i)).re) :
    AtomicNegTiny U (X k) (fun i => slices (k i)) (HD k) := by
  apply atomicNegTiny_of_raw
  rintro x y ⟨J,hJ1,hJ,hx⟩ ⟨R,hR1,hR,hy⟩
  have data (i : α) : ∃ v : PairList, v.mass ≤ J i * R i ∧
      mu (N (k i)) (extC (x i)) * mu (N (k i)) (extC (y i)) = v.mean (N (k i)) ∧
      B (k i) (x i) (y i) (x i) (y i) = (v.matrix (k i)).re := by
    obtain ⟨m,a,t,h,u,l,hm,hμ,hK⟩ := atMass_pair_form (zero_le_one.trans (hJ1 i)) (zero_le_one.trans (hR1 i)) (hx i) (hy i)
    exact ⟨⟨m,a,t,h,u,l⟩,hm,hμ,congrArg Complex.re (hK (P (k i)) (S (k i)) true)⟩
  choose v hm hμ hK using data
  have hM : Subpow U (X k) (fun i => (v i).mass) := by
    apply (hJ.mul hR (tendsto_natCast_atTop_atTop.comp hN)).of_eventually_le
    refine Eventually.of_forall fun i => ?_
    rw [abs_of_nonneg (show 0 ≤ (v i).mass from sum_nonneg fun _ _ => norm_nonneg _)]
    exact (hm i).trans (le_abs_self _)
  obtain ⟨e,he,hl⟩ := pos v hM
  exact ⟨e,he,hl.mono fun i hi => by simpa only [hμ i, hK i] using hi⟩

end
end ChirpDict773Consumer
