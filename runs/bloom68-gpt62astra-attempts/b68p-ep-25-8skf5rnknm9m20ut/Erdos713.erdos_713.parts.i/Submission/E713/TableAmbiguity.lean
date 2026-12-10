import Submission.E713.TableCycle
import Submission.E713.TableFibers

/-! # Finite bounded-record ambiguity inequality (A1) -/
namespace E713.Table.Menu
open Finset SimpleGraph Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (M : Menu G)

/-- In fact the deterministic choice of records only needs a cubic cap in
this inequality. All counts (including `M.count`) use ordered states. -/
theorem ambiguity_bound (hf : J.Free G) {B D : ℕ} (hB : ∀ a b, (M.out a b).card ≤ B)
    (hD : ∀ a, G.degree a ≤ D) :
    ((M.count : ℝ)/size V^2)^4 ≤ 2048*(1+(B:ℝ))^3*(1+D)/size V := by
  let F := univ.filter M.clean
  have hh : F.card ≤ (Fintype.card V)^3 * (1536*((1+D)*B^3)) := by
    have hc := card_cover F univ M.bundle (fun x hx ↦ ⟨M.roots x,mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,rfl⟩⟩)
      (fun h _ ↦ M.bundle_bound hf hB hD h)
    simpa [Roots] using hc
  have Np := size_pos V
  have hc : av (fun x ↦ bit (M.clean x)) ≤ 1536*((1+(D:ℝ))*B^3)/size V := by
    rw [av_set]; change (F.card : ℝ) / size (States V) ≤ _
    have e : size (States V) = (size V)^4 := by simp [size,States]
    rw [e,div_le_div_iff₀ (by positivity) Np]
    have hh' : (F.card : ℝ) ≤ (size V)^3 * (1536*((1+(D:ℝ))*B^3)) := by exact_mod_cast hh
    exact (mul_le_mul_of_nonneg_right hh' Np.le).trans_eq (by ring)
  apply (M.clean_lb hB hD).trans ((add_le_add hc le_rfl).trans _)
  rw [mul_div_assoc',← add_div]; apply div_le_div_of_nonneg_right _ Np.le
  apply sub_nonneg.mp; ring_nf; positivity

end
end E713.Table.Menu
