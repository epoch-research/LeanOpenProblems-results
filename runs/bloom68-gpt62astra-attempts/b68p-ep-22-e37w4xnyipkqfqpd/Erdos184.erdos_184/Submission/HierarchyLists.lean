import Submission.HierarchyCount

/-! # Capacitated exterior lists

Maximize the number of completely listed exterior vertices. If an unlisted
vertex still has `t` unsaturated neighbors, assigning those neighbors extends
the solution. Saturation is paid for by counting incidences in the lists.
-/
namespace EG.Hierarchy
noncomputable section
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def load (Y : Finset V) (f : V → Finset V) (c : V) : ℕ := (Y.filter fun y => c ∈ f y).card

structure Lists (E : Edges V) (C A : Finset V) (t r : ℕ) (Y U : Finset V) (f : V → Finset V) : Prop where
  sub : Y ⊆ A
  sat_sub : U ⊆ C
  neighbors : ∀ y ∈ Y, f y ⊆ nb E C y
  card : ∀ y ∈ Y, (f y).card = t
  cap : ∀ c ∈ C, load Y f c ≤ r
  saturation : (r:ℝ)*sz U ≤ (t:ℝ)*sz Y
  unlisted : ∀ y ∈ A \ Y, (nb E (C \ U) y).card < t

private theorem load_update {Y : Finset V} {y : V} (hy : y ∉ Y) (f : V → Finset V) (T : Finset V) (c : V) :
    load (insert y Y) (Function.update f y T) c = load Y f c + (if c ∈ T then 1 else 0) := by
  classical
  have h : Y.filter (fun z => c ∈ Function.update f y T z) = Y.filter (fun z => c ∈ f z) := by
    apply filter_congr; intro z hz; rw [Function.update_of_ne (ne_of_mem_of_not_mem hz hy)]
  unfold load; rw [filter_insert, h]; by_cases hc : c ∈ T <;>
    simp [hc, card_insert_of_notMem (show y ∉ Y.filter (fun z => c ∈ f z) from fun hh => hy (mem_filter.mp hh).1)]

private theorem load_sum_le (Y U : Finset V) (f : V → Finset V) {t : ℕ} (hc : ∀ y ∈ Y, (f y).card = t) :
    (∑ c ∈ U, (load Y f c:ℝ)) ≤ (t:ℝ)*sz Y := by
  calc ∑ c ∈ U, (load Y f c:ℝ) = ∑ c ∈ U, ∑ y ∈ Y, if c ∈ f y then (1:ℝ) else 0 :=
          sum_congr rfl fun _ _ => natCast_card_filter ..
       _ = ∑ y ∈ Y, ∑ c ∈ U, if c ∈ f y then (1:ℝ) else 0 := sum_comm
       _ ≤ ∑ _y ∈ Y, (t:ℝ) := by
          apply sum_le_sum; intro y hy; rw [← natCast_card_filter, ← hc y hy]
          exact Nat.cast_le.mpr (card_le_card (fun _ hh => (mem_filter.mp hh).2))
       _ = _ := by rw [size_const, mul_comm]

/-- Only vertices actually assigned a full list count towards congestion. -/
theorem capacitated_lists (E : Edges V) (C A : Finset V) (t r : ℕ) :
    ∃ Y U f, Lists E C A t r Y U f := by
  classical
  let Feas (Y : Finset V) : Prop := ∃ f : V → Finset V, (∀ y ∈ Y, f y ⊆ nb E C y ∧ (f y).card = t) ∧
    ∀ c ∈ C, load Y f c ≤ r
  let F := A.powerset.filter Feas
  have hem : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ => ∅, by simp, by simp [load]⟩
  obtain ⟨Y,hY,hmax⟩ := F.exists_max_image Finset.card ⟨∅,hem⟩
  have hYA := mem_powerset.mp (mem_filter.mp hY).1
  obtain ⟨f,hf,hcap⟩ := (mem_filter.mp hY).2
  let U := C.filter fun c => r ≤ load Y f c
  refine ⟨Y,U,f,hYA,filter_subset ..,fun y hy => (hf y hy).1,fun y hy => (hf y hy).2,hcap,?_,?_⟩
  · calc (r:ℝ)*sz U = ∑ _c ∈ U, (r:ℝ) := by rw [size_const,mul_comm]
         _ ≤ ∑ c ∈ U, (load Y f c:ℝ) := sum_le_sum fun _ hc => Nat.cast_le.mpr (mem_filter.mp hc).2
         _ ≤ _ := load_sum_le Y U f fun y hy => (hf y hy).2
  · intro y hy; obtain ⟨hyA,hyY⟩ := mem_sdiff.mp hy
    by_contra! hsmall
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hsmall
    have hF : insert y Y ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hyA hYA), Function.update f y T, ?_, ?_⟩
      · intro z hz; rcases mem_insert.mp hz with rfl | hz
        · rw [Function.update_self]; exact ⟨hT.trans (nb_mono E sdiff_subset _), hcard⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hz hyY)]; exact hf z hz
      · intro c hc; rw [load_update hyY]; split_ifs with hct
        · have hout := (mem_sdiff.mp (mem_filter.mp (hT hct)).1).2
          have hlt : ¬ r ≤ load Y f c := fun hr => hout (mem_filter.mpr ⟨hc,hr⟩)
          omega
        · simpa using hcap c hc
    have h := hmax _ hF; rw [card_insert_of_notMem hyY] at h; omega

end
end EG.Hierarchy
