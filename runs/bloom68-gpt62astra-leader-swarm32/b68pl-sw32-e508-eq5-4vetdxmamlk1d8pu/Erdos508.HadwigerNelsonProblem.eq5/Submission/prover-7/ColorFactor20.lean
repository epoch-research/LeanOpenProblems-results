import Submission.ColorPartition20
import Submission.LineAdapters7
import Submission.Frames23
import Submission.P13AlgVanish
import Submission.ChordHilbert

noncomputable section
namespace HN.ColorLawData
open MeasureTheory LineContinuity
open scoped Topology InnerProductSpace

/-- Projecting onto the strongly continuous subspace gives a simplex of equal-hue
profiles with zero autocorrelation at every algebraic unit shift. -/
theorem continuous_partition {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (D : ColorLawData (algebraicClosure ℚ ℂ) k μ) : D.HasContinuousPartition := by
  let A := ↥(algebraicClosure ℚ ℂ)
  let E := Lp ℝ 2 μ
  let T : Trans A ℝ E := ⟨D.T,D.T_zero,D.T_add⟩
  apply D.continuous_partition_of_coeff (contSub D.T) (fun _ => Iff.rfl)
  intro i z hz
  let f : E := D.coord 0 i
  have rot := rotation_for_lines T f D.R (fun u hu => D.R_root u hu i) D.R_T
  obtain ⟨g,b,hs,hg,hb,hP⟩ := split_of_largeFrames T (norm_one : ‖(1:A)‖=1) rot
    alg_small_chords Direction.alg_largeFrames_pair
  have hG : (contSub D.T).starProjection f = g :=
    contProj_of_split T hs hg (hb 1 one_ne_zero)
  have hrad (u:A) (hu : ‖u‖=1) (x:A) : inner ℝ b (D.T (u*x) b) = inner ℝ b (D.T x b) := by
    have hne : u ≠ 0 := by intro h; simp [h] at hu
    have hi (q : ℚ) (e : E) : D.R u hu (T.act (q • (1:A)) e) = T.act (q • u) (D.R u hu e) := by
      change D.R u hu (D.T _ e) = D.T _ (D.R u hu e)
      rw [D.R_T, mul_smul_comm, mul_one]
    obtain ⟨hrg,hrb⟩ := fixed_of_line_proj T (D.R u hu) (D.R_root u hu i) hi
      (hP _ one_ne_zero).symm (hP _ hne).symm
    have heq : f-g=b := by rw [hs]; abel
    rw [heq] at hrb
    have hh := (D.R u hu).inner_map_map b (D.T x b)
    rwa [D.R_T,hrb] at hh
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hzB : inner ℝ b (D.T z b) = 0 := by
    apply Grid.vanish_alg_of_chord Chord.hilbert_vanish D.T D.T_add D.T_zero b hrad z
    intro y hy
    have hy' : y ∈ lineSub T z := mem_lineSub_of_continuousAt_zero T hy
    exact ((lineSub T z).mem_orthogonal b).mp (hb _ hn) y hy'
  let L := lineSub T z
  have hzG : g ∈ L := hP z hn ▸ L.starProjection_apply_mem _
  have hTg : D.T z g = L.starProjection (D.T z f) := by
    rw [hP z hn]
    exact lineProj_comm_act T z z f
  have hcross1 : inner ℝ b (D.T z g) = 0 :=
    (L.mem_orthogonal' b).mp (hb z hn) _ (hTg ▸ L.starProjection_apply_mem _)
  have hTb : D.T z b ∈ Lᗮ := by
    have heq : b=f-g := by rw [hs]; abel
    simp only [heq,map_sub,hTg]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hcross2 : inner ℝ g (D.T z b) = 0 := (L.mem_orthogonal _).mp hTb _ hzG
  change inner ℝ ((contSub D.T).starProjection f) (D.T z ((contSub D.T).starProjection f)) =
    inner ℝ f (D.T z f)
  rw [hG,hs,map_add,inner_add_left,inner_add_right,inner_add_right,hzB,hcross1,hcross2]
  simp

end HN.ColorLawData
#print axioms HN.ColorLawData.continuous_partition
