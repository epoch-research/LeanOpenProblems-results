import Submission.PrimeCutBudget773

/-! # Geometry on the separated dyadic prime pairs
The integer half-sum/half-difference chart and the actual signed slots match
`MiddleInput.chart_minors`. In particular no `m=n` default row contributes.
-/

namespace Erdos773.PrimeCut
noncomputable section
open Finset Filter GenuinePrimeCut MiddleInput

/-- Original ordered dyadic primes as integer coordinates in the primitive frame. -/
abbrev half (b : ℕ × ℕ) := (u (lab b 0), v (lab b 0))

/-- Signed determinants, matched definitionally to the three individual f219
`FrameLag.coeff i (half b).1 (half b).2` slots. -/
def determinant : Fin 3 → (ℤ × ℤ) → ℤ
  | 0, z => z.1^2 - z.2^2
  | 1, z => 2*z.1*z.2
  | 2, z => z.1^2 + z.2^2

lemma gap {P : Finset ℕ} {b : ℕ × ℕ} {D : ℝ} (hD : 0<D) (hb : b ∈ cutPairs P D) :
    (P.card:ℝ)/(32*D) ≤ |(b.1:ℝ)-b.2| := by
  have h := (cut_mem.mp hb).2.2
  rw [Int.abs_eq_natAbs] at h
  have hf := (Nat.floor_lt (show 0 ≤ (P.card:ℝ)/(32*D) by positivity)).mp
    (show cutRadius P.card D < ((b.1:ℤ)-b.2).natAbs by exact_mod_cast h)
  rw [← Int.cast_natCast (R:=ℝ) ((b.1:ℤ)-b.2).natAbs, ← Int.abs_eq_natAbs, Int.cast_abs,
    Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hf
  exact hf.le

/-- The useful estimate before replacing the pool cardinality by its asymptotic bound. -/
private theorem gap_envelope {M J : ℕ} (hM : 0 < M) (hJ : 0 < J) (hJM : J ≤ M)
    {D : ℝ} (hD : 1≤D) : (M:ℝ)^2 / geom M J D ≤ (M:ℝ)*(J/(32*D)) := by
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have hd : 0<D := zero_lt_one.trans_le hD
  have h : (J:ℝ) ≤ M := by exact_mod_cast hJM
  dsimp [geom, ratio]; field_simp; linarith

/-- Pointwise minor and coordinate bounds on the actual retained short pairs.
The difficult lower bound is on the signed difference, so use the *absolute*
value of the integer gap rather than choosing one order of primes. -/
theorem minor_bounds {P : Finset ℕ} {M : ℕ} (hM : 0<M) (hJ : 0<P.card) (hJM : P.card ≤ M)
    {D : ℝ} (hD : 1≤D) (hP : ∀ p ∈ P, M ≤ p ∧ p ≤ 2*M)
    (hp : ∀ p ∈ P, p.Prime ∧ p≠2) {b : ℕ × ℕ} (hb : b∈cutPairs P D) (i : Fin 3) :
    let K := geom M P.card D
    (M:ℝ)^2/K ≤ ((determinant i (half b)).natAbs:ℝ) ∧
      ((determinant i (half b)).natAbs:ℝ) ≤ K*(M:ℝ)^2 := by
  let K := geom M P.card D
  change (M:ℝ)^2/K ≤ _ ∧ _ ≤ K*(M:ℝ)^2
  have h64 : 64 ≤ K := geom_ge hJ hJM hD
  have hlow : (M:ℝ)^2/K ≤ (M:ℝ)^2 := div_le_self (sq_nonneg _) (by linarith)
  have htop : 4*(M:ℝ)^2 ≤ K*(M:ℝ)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hgood := good hp hb 0
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := chart_minors hgood.parity
  have hfirst : determinant 0 (half b) = (b.1:ℤ)*b.2 := h₁
  have hminus : 2*determinant 1 (half b) = (b.1:ℤ)^2 - (b.2:ℤ)^2 := (congrArg (2*·) h₂).trans h₄
  have hplus : 2*determinant 2 (half b) = (b.1:ℤ)^2 + (b.2:ℤ)^2 := (congrArg (2*·) h₃).trans h₅
  have hm := hP _ (cut_mem.mp hb).1; have hn := hP _ (cut_mem.mp hb).2.1
  have hm' : (M:ℝ) ≤ b.1 ∧ (b.1:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast hm
  have hn' : (M:ℝ) ≤ b.2 ∧ (b.2:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast hn
  have hdif : (P.card:ℝ)/(32*D) ≤ |(b.1:ℝ)-b.2| := gap (by linarith) hb
  have hne : 0 ≤ (b.1:ℝ)+(b.2:ℝ) := by positivity
  have hab : |(b.1:ℝ)-(b.2:ℝ)| ≤ 2*(M:ℝ) := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) b.1], by linarith [Nat.cast_nonneg (α:=ℝ) b.2]⟩
  have na (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by rw [← Int.cast_natCast (R:=ℝ),← Int.abs_eq_natAbs,Int.cast_abs]
  rw [na]
  fin_cases i
  · change (M:ℝ)^2/K ≤ |(determinant 0 (half b):ℝ)| ∧ |(determinant 0 (half b):ℝ)| ≤ _
    rw [hfirst,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact ⟨hlow.trans (by rw [sq]; exact mul_le_mul hm'.1 hn'.1 (Nat.cast_nonneg M) (Nat.cast_nonneg b.1)),
      le_trans (by apply mul_le_mul hm'.2 hn'.2 <;> positivity) (le_trans (by ring_nf; exact le_rfl) htop)⟩
  · have he : 2*|(determinant 1 (half b):ℝ)| = ((b.1:ℝ)+b.2) * |(b.1:ℝ)-b.2| := by
      have hr : 2*(determinant 1 (half b):ℝ) = ((b.1:ℝ)+b.2)*((b.1:ℝ)-b.2) := by
        rw [show ((b.1:ℝ)+b.2)*((b.1:ℝ)-b.2)=(b.1:ℝ)^2-(b.2:ℝ)^2 by ring]
        exact_mod_cast hminus
      rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,hr,abs_mul,abs_of_nonneg hne]
    have hlo := mul_le_mul (by linarith : 2*(M:ℝ)≤(b.1:ℝ)+b.2) hdif (by positivity : (0:ℝ)≤(P.card:ℝ)/(32*D)) hne
    have hhi := mul_le_mul (by linarith : (b.1:ℝ)+b.2 ≤ 4*(M:ℝ)) hab (abs_nonneg _) (by positivity)
    change (M:ℝ)^2/K ≤ |(determinant 1 (half b):ℝ)| ∧ _
    exact ⟨(gap_envelope hM hJ hJM hD).trans (by linarith only [he,hlo]), (show |(determinant 1 (half b):ℝ)| ≤ 4*(M:ℝ)^2 by nlinarith only [he,hhi]).trans htop⟩
  · have he : 2*(determinant 2 (half b):ℝ) = (b.1:ℝ)^2 + (b.2:ℝ)^2 := by exact_mod_cast hplus
    have h0 : 0 ≤ (determinant 2 (half b):ℝ) := by linarith [sq_nonneg (b.1:ℝ),sq_nonneg (b.2:ℝ)]
    change (M:ℝ)^2/K ≤ |(determinant 2 (half b):ℝ)| ∧ |(determinant 2 (half b):ℝ)| ≤ _; rw [abs_of_nonneg h0]
    refine ⟨hlow.trans ?_, le_trans ?_ htop⟩
    · nlinarith only [he,pow_le_pow_left₀ (Nat.cast_nonneg M) hm'.1 2,pow_le_pow_left₀ (Nat.cast_nonneg M) hn'.1 2]
    · nlinarith only [he,pow_le_pow_left₀ (Nat.cast_nonneg b.1) hm'.2 2,pow_le_pow_left₀ (Nat.cast_nonneg b.2) hn'.2 2]

/-- The actual cap on the triangular joint law, including the factor from the
original short-pair probability. No independence is claimed on a cut event. -/
theorem joint_cap {P : Finset ℕ} {M H N : ℕ} (hM : 0<M) (hH : 0<H) (hN : N=M^2*H)
    (hJ : 0<P.card) (hJM : P.card≤M) {D : ℝ} (hD : 1≤D) (b : ℕ×ℕ) (z : ℤ) :
    rowProb P b * FrameWindow.lagWeight H z ≤ (geom M P.card D)^2/N := by
  let K := geom M P.card D
  have h64 : 64 ≤ K := geom_ge hJ hJM hD
  have h1 : 1≤K := by linarith
  have hn : (0:ℝ)<H := by exact_mod_cast hH
  have hc : FrameWindow.lagWeight H z ≤ K/H := (FrameWindow.lagWeight_le hH z).trans
    (div_le_div_of_nonneg_right h1 hn.le)
  calc
    _ ≤ K/(M:ℝ)^2 * (K/H) := mul_le_mul (row_cap hM hJ hD b) hc (FrameWindow.lagWeight_nonneg H z)
      (div_nonneg (zero_le_one.trans h1) (sq_nonneg _))
    _ = K^2/N := by rw [hN]; push_cast; ring

/-- Pointwise room and membership hypotheses needed in the half-chart sieve.
`coparity` is on actual signed half coordinates of the *same* retained pair. -/
structure Geometry (M : ℕ) (P : Finset ℕ) (D : ℝ) : Prop where
  K_le : 64 ≤ geom M P.card D
  box : cutPairs P D ⊆ Icc M (2*M) ×ˢ Icc M (2*M)
  good : ∀ b∈cutPairs P D, MiddleInput.Good (lab b 0)
  signs : ∀ b∈cutPairs P D, |(half b).1|≤2*(M:ℤ) ∧ |(half b).2|≤2*(M:ℤ)
  coparity : ∀ b∈cutPairs P D, IsCoprime (half b).1 (half b).2 ∧ (half b).1 % 2 ≠ (half b).2 % 2
  nonneg : ∀ b∈cutPairs P D, 0 ≤ rowProb P b
  subprob : ∑ b∈cutPairs P D, rowProb P b ≤ 1
  atom : ∀ b∈cutPairs P D, rowProb P b ≤ geom M P.card D/(M:ℝ)^2
  mags : ∀ b∈cutPairs P D, ∀ i : Fin 3, (M:ℝ)^2 / geom M P.card D ≤ ((determinant i (half b)).natAbs:ℝ) ∧
      ((determinant i (half b)).natAbs:ℝ) ≤ geom M P.card D*(M:ℝ)^2

theorem geometry {P : Finset ℕ} {M : ℕ} (hM : 0<M) (hJ : 0<P.card) (hJM : P.card≤M)
    (hP : ∀ p∈P, M≤p ∧ p≤2*M) (hp : ∀ p∈P, p.Prime ∧ p≠2) {D : ℝ} (hD : 1≤D) :
    Geometry M P D := by
  have hU := dyadic D hP
  refine ⟨geom_ge hJ hJM hD,hU,fun _ hb ↦ good hp hb 0,fun _ hb ↦ (FrameWindowPhysical.short_sizes (hU hb)).2,?_,
    fun _ _ ↦ by positivity, row_subprob P D,fun b _ ↦ row_cap hM hJ hD b, fun _ hb ↦ minor_bounds hM hJ hJM hD hP hp hb⟩
  intro b hb
  have hg := good hp hb 0
  refine ⟨hg.primitive.1,?_⟩
  have h1 := (chart_coords hg.parity).1
  have hm := Int.odd_iff.mp hg.mOdd
  dsimp only [half]; omega

end
end Erdos773.PrimeCut
