import Submission.E773.WigCore

/-! True affine Wigner-ray data on row-local, signed sample sets. Includes the
loss conversion after taking a bounded-multiplicity physical image of labels. -/

noncomputable section
namespace E773.RayInput
open Finset

/-- The slope, intercept and actual samples may all depend on the row. There is
no global choice requirement, fitted-frequency error, or analytic conclusion in this input. -/
def LocalRays (Y K : ℕ) (v : Wave) (X : Finset ℤ) : Prop :=
  ∀ x ∈ X, ∃ (θ b : ℝ) (M : Finset ℤ), M ⊆ Icc 0 (Y:ℤ) ∧ Y ≤ K*M.card ∧
    ∀ m ∈ M, 1/(K:ℝ) ≤ ‖Wig.W Y v (m*x) ((m:ℝ)*θ+b)‖

lemma select_local {Y K : ℕ} {v : Wave} {X : Finset ℤ} (h : LocalRays Y K v X) :
    ∃ (M : ℤ → Finset ℤ) (t b : ℤ → ℝ),
      (∀ x ∈ X, M x ⊆ Icc 0 (Y:ℤ)) ∧ (∀ x ∈ X, Y ≤ K*(M x).card) ∧
      ∀ x ∈ X, ∀ m ∈ M x, 1/(K:ℝ) ≤ ‖Wig.W Y v (m*x) ((m:ℝ)*t x+b x)‖ := by
  classical
  unfold LocalRays at h
  choose! t b M hM hc hhit using h
  exact ⟨M,t,b,hM,hc,hhit⟩

/-- `J` controls the original row count, `H` the number of true samples per
retained row, and `K` the original peak height before its factor-of-two transfer. -/
def rowCost (J H K : ℕ) := max (6400*J) (max H (2*K))

lemma rowCost_pos {J H K : ℕ} (hK : 0 < K) : 0 < rowCost J H K :=
  (show 0 < 2*K by omega).trans_le ((le_max_right ..).trans (le_max_right ..))

/-- Consume the literal conclusions `#R ≤ 400 #X`, `X ⊆ ...erase 0`, and
the pointwise data from `Lines.rays`. The scalar height is `η/2`, not `η`.
The cardinality `n` can be from an arbitrary label type. -/
theorem physical_output {Y J H K n : ℕ} {η : ℝ} {v : Wave} {X : Finset ℤ}
    (hK : 0 < K) (hη : 1 ≤ η*(K:ℝ)) (hrows : longU Y ≤ J*n)
    (hd : n ≤ 400*X.card) (hbox : X ⊆ (intBox (16*longU Y)).erase 0)
    (t b : ℤ → ℝ) (M : ℤ → Finset ℤ)
    (hh : ∀ x ∈ X, M x ⊆ Icc 0 (Y:ℤ) ∧ Y < H*(M x).card ∧
      ∀ m ∈ M x, η/2 ≤ ‖Wig.W Y v (m*x) ((m:ℝ)*t x+b x)‖) :
    X ⊆ intBox (16*longU Y) ∧ 16*longU Y ≤ rowCost J H K*X.card ∧
      LocalRays Y (rowCost J H K) v X := by
  have hJ : 6400*J ≤ rowCost J H K := le_max_left ..
  have hH : H ≤ rowCost J H K := (le_max_left ..).trans (le_max_right ..)
  have hK' : 2*K ≤ rowCost J H K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨hbox.trans (erase_subset ..), ?_, ?_⟩
  · calc
      16*longU Y ≤ 16*(J*(400*X.card)) := Nat.mul_le_mul_left _
        (hrows.trans (Nat.mul_le_mul_left J hd))
      _ = 6400*J*X.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hJ
  · intro x hx
    rcases hh x hx with ⟨hm,hc,hw⟩
    refine ⟨t x,b x,M x,hm,hc.le.trans (Nat.mul_le_mul_right _ hH),fun m hm ↦ ?_⟩
    apply le_trans _ (hw m hm)
    have hkR : 0 < (K:ℝ) := by exact_mod_cast hK
    have hge : 2*(K:ℝ) ≤ (rowCost J H K:ℝ) := by exact_mod_cast hK'
    have h1 := one_div_le_one_div_of_le (show 0 < 2*(K:ℝ) by positivity) hge
    exact h1.trans ((div_le_iff₀ (by positivity : 0 < 2*(K:ℝ))).mpr (by linarith only [hη]))

end E773.RayInput
