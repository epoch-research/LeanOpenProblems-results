import Submission.GenuinePrimeCut773
import Submission.MiddleChart773

/-! # A quantitative separated short-prime law
The input lower bound for the genuine four-slot test is `1/D`. The strip is cut
at the integer part of `J/(32D)`. Its deletion halves the count at most, on the
*original* normalization, and the surviving half-frame determinants have one
common envelope. Its parameters depend only on the pool and the input count.
-/

namespace Erdos773.PrimeCut
noncomputable section
open Finset Filter
open GenuinePrimeCut MiddleInput

/-- The removed width, possibly zero. The strict cut therefore always excludes the diagonal. -/
def cutRadius (J : ℕ) (D : ℝ) := ⌊(J:ℝ)/(32*D)⌋₊
abbrev cutPairs (P : Finset ℕ) (D : ℝ) := shortRows P (cutRadius P.card D)

def ratio (M J : ℕ) : ℝ := (M:ℝ)/J
def geom (M J : ℕ) (D : ℝ) : ℝ := 64*D*(ratio M J)^2

abbrev rowProb (P : Finset ℕ) (_ : ℕ × ℕ) : ℝ := 1/(P.card:ℝ)^2
abbrev lab (b : ℕ × ℕ) (z : ℤ) : Triple := natLabel (b.1,b.2,z)

lemma cut_mem {P : Finset ℕ} {D : ℝ} {b : ℕ × ℕ} :
    b ∈ cutPairs P D ↔ b.1 ∈ P ∧ b.2 ∈ P ∧ (cutRadius P.card D:ℤ) < |(b.1:ℤ)-b.2| := by
  simp only [cutPairs, shortRows, mem_filter, mem_product, Far, and_assoc]

theorem off_diag {P : Finset ℕ} (D : ℝ) : cutPairs P D ⊆ P.offDiag := by
  intro b hb
  obtain ⟨hp,hq,hr⟩ := cut_mem.mp hb
  refine mem_offDiag.mpr ⟨hp,hq,?_⟩; rintro he
  simp only [he, sub_self, abs_zero] at hr; omega

theorem dyadic {P : Finset ℕ} {M : ℕ} (D : ℝ) (hP : ∀ p ∈ P, M ≤ p ∧ p ≤ 2*M) :
    cutPairs P D ⊆ Icc M (2*M) ×ˢ Icc M (2*M) := by
  intro b hb; exact mem_product.mpr ⟨mem_Icc.mpr (hP _ (cut_mem.mp hb).1),
    mem_Icc.mpr (hP _ (cut_mem.mp hb).2.1)⟩

theorem good {P : Finset ℕ} {D : ℝ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) {b : ℕ × ℕ}
    (hb : b ∈ cutPairs P D) (z : ℤ) : Good (lab b z) := by
  obtain ⟨hm,hn,hmn⟩ := mem_offDiag.mp (off_diag D hb)
  exact good_of_oddPrimes z (hp _ hm).1 (hp _ hn).1 (hp _ hm).2 (hp _ hn).2 hmn

theorem ratio_one {M J : ℕ} (hJ : 0<J) (hJM : J≤M) : 1 ≤ ratio M J := by
  unfold ratio; rw [one_le_div (by exact_mod_cast hJ : (0:ℝ)<J)]; exact_mod_cast hJM

theorem geom_ge {M J : ℕ} {D : ℝ} (hJ : 0<J) (hJM : J≤M) (hD : 1≤D) :
    64 ≤ geom M J D := by
  unfold geom
  have hr := one_le_pow₀ (ratio_one hJ hJM) (n := 2)
  nlinarith [mul_nonneg (show 0≤D-1 by linarith) (sub_nonneg.mpr hr)]

/-- Removing the filter does not change the normalizing weight. -/
theorem row_subprob (P : Finset ℕ) (D : ℝ) : ∑ b ∈ cutPairs P D, rowProb P b ≤ 1 := by
  rw [sum_const,nsmul_eq_mul]
  have hcard : (cutPairs P D).card ≤ P.card^2 := by
    exact (card_le_card (show cutPairs P D ⊆ P×ˢP from filter_subset ..)).trans_eq (by rw [card_product,sq])
  by_cases hJ : 0<P.card
  · have hpos : (0:ℝ)<P.card := by exact_mod_cast hJ
    simp only [mul_one_div, div_le_one (sq_pos_of_pos hpos)]
    exact_mod_cast hcard
  · have h0 : P.card=0 := by omega
    simp [h0]

theorem row_cap {P : Finset ℕ} {M : ℕ} (hM : 0 < M) (hJ : 0 < P.card) {D : ℝ} (hD : 1 ≤ D)
    (b : ℕ × ℕ) : rowProb P b ≤ geom M P.card D/(M:ℝ)^2 := by
  have hM' : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  have hJ' : (0:ℝ)<P.card := by exact_mod_cast hJ
  have he : geom M P.card D/(M:ℝ)^2 = (64*D)/(P.card:ℝ)^2 := by
    dsimp [geom, ratio]; field_simp
  rw [he]; apply div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Exact scalar estimate for the genuine-to-unmasked error in `physical_cut`. -/
theorem deletion {J L : ℕ} {D : ℝ} (hD : 1≤D) (hJ : 32*D≤J) (hL : 128*D≤L) :
    (2*(cutRadius J D:ℝ)+2)/J + 16/L ≤ 1/(2*D) := by
  have hp : 0 < D := by linarith
  have hj : 0 < (J:ℝ) := by linarith
  have hl : 0 < (L:ℝ) := by linarith
  have hf : (cutRadius J D:ℝ) ≤ J/(32*D) := Nat.floor_le (by positivity)
  have ha : (2*(cutRadius J D:ℝ)+2)/J ≤ 1/(8*D) := by
    apply (div_le_div_iff₀ hj (by positivity)).mpr
    nlinarith [(le_div_iff₀ (by positivity : 0<32*D)).mp hf]
  have hb : (16:ℝ)/L ≤ 1/(8*D) := (div_le_div_iff₀ hl (by positivity)).mpr (by linarith)
  have he : 1/(8*D) + 1/(8*D) ≤ 1/(2*D) := by field_simp; nlinarith
  exact (add_le_add ha hb).trans he

/-- The truly observed four-slot test in the actual separated pool, with a
single finite integer strip width and no rank/fiber assumptions. -/
theorem hit {M L N : ℕ} {P : Finset ℕ} (hM : 0<M) (hL : 0<L) (hN : N=M*L)
    (hp : ∀ p∈P, 0<p ∧ p≤2*M) {D : ℝ} (hD : 1≤D) (hJ : 32*D≤P.card) (hDL : 128*D≤L)
    (w : Terminal.Words N) (hw : ∀ i x, |w i x|≤1)
    (ht : 1/D ≤ |Terminal.physical (FrameForm.form N (FlatLaw.support P (2*M*(M*L)) L)
      (FlatLaw.weight P (2*M*(M*L)) L) FlatLaw.z) w|) :
    1/(2*D) ≤ ‖∑ b ∈ cutPairs P D, (rowProb P b : ℂ) * FrameWindowPhysical.rowMean M N b
      (cword (w 0)) (cword (w 1)) (cword (w 2)) (cword (w 3))‖ := by
  apply le_trans _ (physical_cut hM hL hN hp (cutRadius P.card D) w hw ht)
  have H := deletion hD hJ hDL
  linarith only [H,show 1/(2*D)+1/(2*D)=1/D by ring]

end
end Erdos773.PrimeCut
