import Submission.GraphDisk1
import Submission.Frag17

/-! # Finite fragment maps for dense independent hues contradict the planar disk test -/

namespace HN.CoverEndpoint
open Set Metric GraphDisk1

theorem compact_square : IsCompact square := by
  have he : square = Complex.reProdIm (Icc (-10:ℝ) 10) (Icc (-10:ℝ) 10) := by
    ext z; simp [square, abs_le, Complex.reProdIm]
  rw [he]; exact isCompact_Icc.reProdIm isCompact_Icc

/-- In the fixed square, approximating each compact fragment within one site suffices.
Distinct fragments of any one hue are disjoint and have diameter less than two. -/
theorem no_fragment_maps (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i))
    (hD : Dense (⋃ i, U i)) (hind : ∀ i x, x ∈ U i → ∀ y ∈ U i, dist x y ≠ 1)
    (maps : ∀ (n:ℕ) [Nonempty (Fin n)] (F : Fin n → Set ℂ) (col : Fin n → Fin 5),
      (∀ j, IsClosed (F j)) → (⋃ j, F j) = square →
      (∀ i, (⋃ j ∈ {j | col j = i}, F j) = square ∩ closure (U i)) →
      (∀ a b, a ≠ b → col a = col b → Disjoint (F a) (F b)) →
      ∃ g : square → stdSimplex ℝ (Fin n), Continuous g ∧
        (∀ x, ∃ a b : Fin n, ∀ j, g x j ≠ 0 → j = a ∨ j = b) ∧
        ∀ x j, g x j ≠ 0 → x.val ∈ thickening 1 (F j)) : False := by
  classical
  obtain ⟨n,col,F,hfull,hf,hK,hnon,hdis,hdiam⟩ :=
    Fragments.finite_hue_cover U hO hD hind square compact_square (r:=2) (by norm_num)
  have h0 : (0:ℂ) ∈ ⋃ j, F j := by rw [hf]; norm_num [square]
  obtain ⟨j, _⟩ := mem_iUnion.mp h0
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨g,hg,h2,hnear⟩ := maps n F col (fun i => (hK i).isClosed) hf hfull hdis
  choose rep hmem using hnon
  apply no_square_simplex rep g hg h2
  intro x i hi
  obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp (hnear x i hi)
  linarith [hdiam i z hz (rep i) (hmem i), dist_triangle (x:ℂ) z (rep i)]

end HN.CoverEndpoint
#print axioms HN.CoverEndpoint.no_fragment_maps
