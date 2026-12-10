import Submission.StaticFrontInput
import Submission.BilinearQuota

/-! The germ quota on the original marks of a row, ordered static, moving, moving. -/

namespace Erdos104.StaticFront.Row
open SplitGerms Finset

/-- The two support tests use literally the same conjugation. -/
theorem quota_bar_eq_sigma : BilinearGerms.bar H H = ⇑LPlane.sigma := rfl

/-- `N` depends on the ordinary frame cap and `D`, not on the row or selected marks. -/
theorem no_support (cap : ∀ m, ∃ N, PairFrame.Law.{0,0} m N) (D : ℕ) :
    ∃ N, ∀ R : Row, N ≤ R.width → ∀ W : Finset R.E, R.width ^ 2 ≤ D * W.card →
      ¬ BilinearGerms.supported H H W
        (fun e ↦ R.split.z ⟨2, R.a e⟩) (fun e ↦ R.split.z ⟨0, R.b e⟩)
        (fun e ↦ R.split.z ⟨1, R.c e⟩) := by
  classical
  obtain ⟨N, quota⟩ := BilinearGerms.no_large H H cap 3 D
  refine ⟨N, ?_⟩
  intro R hn W hd
  let site (r : Fin 3) (i : R.Sites r) := R.split.z ⟨r, i⟩
  let z (r : Fin 3) (e : R.E) := site r (R.flag e r)
  let P (r : Fin 3) := univ.image (site r)
  have size (r : Fin 3) : (P r).card ≤ R.width := card_image_le.trans (R.sites_le r)
  have bound : (P 2 ∪ P 0 ∪ P 1).card ≤ 3 * R.width := by
    calc
      _ ≤ (P 2 ∪ P 0).card + (P 1).card := card_union_le _ _
      _ ≤ (P 2).card + (P 0).card + (P 1).card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ R.width + R.width + R.width := add_le_add (add_le_add (size 2) (size 0)) (size 1)
      _ = 3 * R.width := by omega
  have mem (r : Fin 3) (e : R.E) : z r e ∈ P r := mem_image_of_mem _ (mem_univ _)
  have ne (e : R.E) (r s : Fin 3) (hrs : r ≠ s) : z r e ≠ z s e :=
    fun h ↦ hrs (congrArg Sigma.fst (R.split.inj_z h))
  have hit (e : R.E) (r : Fin 3) : (z r e - R.split.Z e) *
      (BilinearGerms.bar H H (z r e) - BilinearGerms.bar H H (R.split.Z e)) = 1 := by
    change (R.split.z ⟨r, R.flag e r⟩ - R.split.Z e) *
      (LPlane.conj (R.split.z ⟨r, R.flag e r⟩) - LPlane.conj (R.split.Z e)) = 1
    rw [R.split.conjSite, R.split.conjCenter]
    linear_combination R.split.hit e r
  refine quota hn W _ bound (z 2) (z 0) (z 1) R.split.Z R.split.inj_Z.injOn ?_ ?_ ?_ hd
  · exact fun e _ ↦ ⟨mem_union_left _ (mem_union_left _ (mem 2 e)),
      mem_union_left _ (mem_union_right _ (mem 0 e)), mem_union_right _ (mem 1 e)⟩
  · exact fun e _ ↦ ⟨ne e 2 0 (by decide), ne e 2 1 (by decide), ne e 0 1 (by decide)⟩
  · intro e _ x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hit e 2
    · exact hit e 0
    · exact hit e 1

/-- The same caller with the static site's chosen base coordinate, mapped up to `LC`. -/
theorem no_support_static (cap : ∀ m, ∃ N, PairFrame.Law.{0,0} m N) (D : ℕ) :
    ∃ N, ∀ R : Row, N ≤ R.width → ∀ W : Finset R.E, R.width ^ 2 ≤ D * W.card →
      ¬ BilinearGerms.supported H H W
        (fun e ↦ diag H (R.split.fixed (R.a e)).choose) (fun e ↦ R.split.z ⟨0, R.b e⟩)
        (fun e ↦ R.split.z ⟨1, R.c e⟩) := by
  obtain ⟨N, quota⟩ := no_support cap D
  refine ⟨N, fun R hn W hd ↦ ?_⟩
  have eq : (fun e : R.E ↦ R.split.z ⟨2, R.a e⟩) =
      (fun e ↦ diag H (R.split.fixed (R.a e)).choose) :=
    funext fun e ↦ (R.split.fixed (R.a e)).choose_spec.1
  rw [← eq]
  exact quota R hn W hd

end Erdos104.StaticFront.Row
