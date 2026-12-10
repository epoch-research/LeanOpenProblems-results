import Submission.Proof.PoleLayerBasic

/-! # A finite minimum-degree restriction on the opposite graph

Maximizing `retained sites − d * retained endpoint labels` is the usual
low-degree peeling bound. Neither hubs nor their pole/place lists are changed.
-/

namespace Audit104.PoleLayer.Table
open Finset
open scoped Classical
noncomputable section
variable {P E : Type*} (T : Table P E)

/-- Sites of `G` incident to a physical endpoint. -/
def incident (G : Finset E) (i : P) := G.filter fun e ↦ T.q e = i ∨ T.r e = i

/-- With `d` a small multiple of `n`, this loses at most `d*n` sites and
leaves minimum degree `d` on *both* roles among the used endpoints. -/
theorem prune (S : Finset E) {d : ℝ} (hd : 0 ≤ d) : ∃ G ⊆ S,
    (S.card : ℝ) ≤ G.card + T.ends.card * d ∧
    ∀ i, (T.incident G i).Nonempty → d ≤ ((T.incident G i).card : ℝ) := by
  let sub (W : Finset P) := S.filter fun e ↦ T.q e ∈ W ∧ T.r e ∈ W
  let score (W : Finset P) : ℝ := (sub W).card - W.card * d
  have hsub : sub T.ends = S := filter_true_of_mem fun e _ ↦ ⟨T.q_end e, T.r_end e⟩
  obtain ⟨W, hW, hmax⟩ := exists_max_image T.ends.powerset score ⟨T.ends, mem_powerset_self _⟩
  refine ⟨sub W, filter_subset .., ?_, ?_⟩
  · have h := hmax T.ends (mem_powerset_self _)
    simp only [score, hsub] at h
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) W.card) hd]
  intro i hi
  obtain ⟨e, he⟩ := hi
  obtain ⟨heG, hqr⟩ := mem_filter.mp he
  have hiW : i ∈ W := hqr.elim (fun h ↦ h ▸ (mem_filter.mp heG).2.1) (fun h ↦ h ▸ (mem_filter.mp heG).2.2)
  have hcut : sub (W.erase i) = (sub W).filter (fun x ↦ ¬ (T.q x = i ∨ T.r x = i)) := by
    ext x
    simp only [sub, mem_filter, mem_erase]
    tauto
  have hcounts := card_filter_add_card_filter_not (s := sub W) (fun x ↦ T.q x = i ∨ T.r x = i)
  rw [← hcut] at hcounts
  have hcounts' : ((T.incident (sub W) i).card : ℝ) + (sub (W.erase i)).card = (sub W).card := by
    exact_mod_cast hcounts
  have hcard : ((W.erase i).card : ℝ) + 1 = W.card := by exact_mod_cast card_erase_add_one hiW
  have h := hmax (W.erase i) (mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp hW)))
  dsimp only [score] at h
  linarith only [hcounts', h, congrArg (fun z : ℝ ↦ z*d) hcard]

/-- The other endpoint, when the site is incident to `i`. -/
def partner (i : P) (e : E) := if T.q e = i then T.r e else T.q e

theorem partner_injOn (G : Finset E) (i : P) : Set.InjOn (T.partner i) (T.incident G i) := by
  intro x hx y hy hxy
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hy).2
  apply T.qr_inj
  by_cases hi : i ∈ T.lefts
  · have ne (e : E) : T.r e ≠ i := fun h ↦ disjoint_left.mp T.lr hi (h ▸ T.r_mem e)
    have hxq := h₁.resolve_right (ne x)
    have hyq := h₂.resolve_right (ne y)
    exact Prod.ext (hxq.trans hyq.symm) (by simpa [partner, hxq, hyq] using hxy)
  · have ne (e : E) : T.q e ≠ i := fun h ↦ hi (h ▸ T.q_mem e)
    exact Prod.ext (by simpa [partner, ne] using hxy) ((h₁.resolve_left (ne x)).trans (h₂.resolve_left (ne y)).symm)

end
end Audit104.PoleLayer.Table
