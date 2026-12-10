import Submission.Apex.MaxPair
import Submission.Apex.Sampler

/-!
# Exchange before the first auxiliary label

Conditionalize the common-maximal-atom coupling to draw either coordinate
first. Once the distinguished label has appeared, ordinary independent draws
suffice.
-/

namespace Erdos548.Diffuse.Apex
open Finset
noncomputable section
variable {W : Type*} [Fintype W]

/-- Mark `o` is dominant prior to the first visit to `o`. After a visit,
normalization and nonnegativity in `Allowed` are all we ask for. -/
def MaxAt (o : W) : Family W := fun _ F p =>
  o ∉ F → (∀ x, p x ≠ 0 → x ∉ F) ∧ ∀ x, p x ≤ p o

private lemma reconstruct {p : ℝ} {a : W → ℝ} (nn : ∀ x, 0 ≤ a x) (row : ∑ y, a y = p)
    (x : W) : p * (a x / p) = a x := by
  by_cases h : p = 0
  · have le := single_le_sum (fun y (_ : y ∈ (univ : Finset W)) => nn y) (mem_univ x)
    rw [row,h] at le; simp [h,le.antisymm (nn x)]
  · exact mul_div_cancel₀ _ h

/-- Conditionalize the common-maximal-atom coupling in both directions. -/
theorem max_exchange (o : W) : Exchange (MaxAt o) := by
  classical
  intro d F p q _ hp hq
  by_cases h : o ∈ F
  · refine ⟨fun _ => q, fun _ => p, fun x _ => ?_, fun y _ => ?_, fun x y => mul_comm _ _⟩
    · exact ⟨hq.nonneg,hq.total, fun hn => (hn (Set.mem_insert_of_mem x h)).elim⟩
    · exact ⟨hp.nonneg,hp.total, fun hn => (hn (Set.mem_insert_of_mem y h)).elim⟩
  obtain ⟨c,nn,row,col,diag,mr,mc⟩ := ApexPair.maximal_pair o p q hp.nonneg hq.nonneg hp.total hq.total
    ((hp.member h).2) ((hq.member h).2)
  have cond {p q : W → ℝ} {c : W → W → ℝ} (hp : Allowed (MaxAt o) d F p) (hq : Allowed (MaxAt o) d F q)
      (nn : ∀ x y, 0 ≤ c x y) (row : ∀ x, ∑ y, c x y = p x) (col : ∀ y, ∑ x, c x y = q y)
      (diag : ∀ x, x≠o → c x x=0) (mr : ∀ x, x≠o → ∀ y, c x y ≤ c x o) (x : W) (hx : p x≠0) :
      Allowed (MaxAt o) (d-1) (insert x F) (fun y => c x y / p x) := by
    refine ⟨fun y => div_nonneg (nn x y) (hp.nonneg x), by rw [← sum_div,row,div_self hx], ?_⟩
    intro ho
    have hxo : x≠o := fun he => ho (he ▸ Set.mem_insert x F)
    refine ⟨?_,fun y => div_le_div_of_nonneg_right (mr x hxo y) (hp.nonneg x)⟩
    intro y hxy
    have hn : c x y ≠ 0 := fun he => hxy (by simp [he])
    have le := single_le_sum (fun z (_ : z ∈ (univ : Finset W)) => nn z y) (mem_univ x)
    rw [col] at le
    rintro (rfl | hy)
    · exact hn (diag _ hxo)
    · exact (hq.member h).1 y (((nn x y).lt_of_ne' hn).trans_le le).ne' hy
  exact ⟨fun x y => c x y / p x, fun y x => c x y / q y, cond hp hq nn row col diag mr,
    cond hq hp (fun x y => nn y x) col row diag mc, fun x y =>
      (reconstruct (nn x) (row x) y).trans (reconstruct (fun z => nn z y) (col y) x).symm⟩

end
end Erdos548.Diffuse.Apex
