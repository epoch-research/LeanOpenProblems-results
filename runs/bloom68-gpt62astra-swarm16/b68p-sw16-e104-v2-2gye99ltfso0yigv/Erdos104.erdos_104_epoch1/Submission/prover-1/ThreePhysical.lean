import Submission.ThreePort
import Submission.ScalarPacketRanks
namespace Erdos104.ThreePort
open Finset
attribute [local instance low] Classical.propDecidable
theorem common_unit_centers_le_two (Q : Finset ℂ) {x y : ℂ} (hxy : x ≠ y) :
    (Q.filter fun q => ‖x - q‖ = 1 ∧ ‖y - q‖ = 1).card ≤ 2 := by
  apply le_of_not_gt
  intro h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp h
  simp only [mem_filter, ← dist_eq_norm'] at ha hb hc
  exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    Complex.finrank_real_complex hxy hab ha.2.1 hb.2.1 hc.2.1 ha.2.2 hb.2.2 hc.2.2).elim
      hac.symm hbc.symm
namespace Slice
section
variable {M : Type*} {E : Finset M} {p : M → Fin 3 → ℂ} {d : ℕ} (Z : Slice E p d)
def role (i : Fin 3) (e : M) : ℝ := Z.read (p e (Z.perm i))
theorem role_card [Fintype M] {n : ℕ}
    (hsize : ∀ k, (univ.image fun e => p e k).card ≤ n) (i : Fin 3) :
    (Z.marks.image (Z.role i)).card ≤ n := by
  change (Z.marks.image (Z.read ∘ fun e => p e (Z.perm i))).card ≤ n
  rw [image_comp]
  exact card_image_le.trans ((card_le_card (image_subset_image Z.marks.subset_univ)).trans
    (hsize (Z.perm i)))
theorem eval_roles (e : M) (he : e ∈ Z.marks) :
    MvPolynomial.eval ![(Z.role 0 e : ℂ), (Z.role 1 e : ℂ), (Z.role 2 e : ℂ)] Z.H = 0 := by
  have h : ![(Z.role 0 e : ℂ), (Z.role 1 e : ℂ), (Z.role 2 e : ℂ)] =
      fun i => (Z.role i e : ℂ) := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact Z.onSurf e he
end
theorem pair_cap {Q : Finset ℂ} {E : Finset Q} {p : Q → Fin 3 → ℂ} {d : ℕ} (Z : Slice E p d)
    (hdist : ∀ e i, ‖p e i - e.val‖ = 1) (hdif : ∀ e, Function.Injective (p e))
    {i j : Fin 3} (hij : i ≠ j) : ScalarPacketRanks.PairCap Z.marks (Z.role i) (Z.role j) 2 := by
  intro u v
  let T := Z.marks.filter fun e => Z.role i e = u ∧ Z.role j e = v
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with hT | ⟨a, ha⟩
  · simp [hT]
  · obtain ⟨ha', hai, haj⟩ := mem_filter.mp ha
    refine (card_le_card_of_injOn (fun e : Q => e.val) ?_ Subtype.val_injective.injOn).trans
      (common_unit_centers_le_two Q ((hdif a).ne (Z.perm.injective.ne hij)))
    intro e he
    obtain ⟨he', hei, hej⟩ := mem_filter.mp he
    have site (k : Fin 3) (hk : Z.role k e = Z.role k a) : p e (Z.perm k) = p a (Z.perm k) :=
      Z.separates (Z.perm k) (mem_image_of_mem _ he') (mem_image_of_mem _ ha') hk
    refine mem_filter.mpr ⟨e.property, ?_, ?_⟩
    · rw [← site i (hei.trans hai.symm)]
      exact hdist e _
    · rw [← site j (hej.trans haj.symm)]
      exact hdist e _
end Slice
end Erdos104.ThreePort
