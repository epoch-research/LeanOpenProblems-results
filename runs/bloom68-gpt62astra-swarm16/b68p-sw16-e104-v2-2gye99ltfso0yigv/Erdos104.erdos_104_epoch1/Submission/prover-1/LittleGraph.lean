import Submission.RankChart
import Submission.LittleTiles

/-! No-rethinning adapter for already separated graph charts and their natural-time
paths. This file needs only the rank clock and the little-data definitions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos104.LittleDrawing
open LittleTiles
variable {V E : Type*}

/-- Supplier adapter for an *already selected* separated chart. Does not rotate, permute
roles or thin `H`. The finite root witnesses only have to *cover* meetings. -/
theorem graph_chart (P : Finset V) (H : Finset E) (w : E → Fin 3 → V) (q : E → ℝ × ℝ)
    (A B : Finset V) (f : V → ℝ → ℝ) (hA : A ⊆ P) (hB : B ⊆ P)
    (hq : Set.InjOn q ↑H) (within : ∀ e ∈ H, ∀ i, w e i ∈ P)
    (cont : ∀ v ∈ P, Continuous (f v))
    (ord : ∀ v ∈ A, ∀ u ∈ B, StrictAnti fun x => f v x - f u x)
    (hitA : ∀ e ∈ H, ∃ v ∈ A, f v (q e).1 = (q e).2)
    (hitB : ∀ e ∈ H, ∃ v ∈ B, f v (q e).1 = (q e).2)
    (hits : ∀ e ∈ H, ∀ i, f (w e i) (q e).1 = (q e).2)
    (meet : ∀ v ∈ P, ∀ u, (u ∈ A ∨ u ∈ B) → v ≠ u →
      ∃ Z : Finset ℝ, Z.card ≤ 2 ∧ ∀ t, f u t = f v t → t ∈ Z) :
    Nonempty (ClockChart H P w P.card 8) := by
  let key : E → Grid := fun e => RankChart.key A B f (q e)
  have inj : Set.InjOn key ↑H := by
    have ki := RankChart.key_injOn A B f (q '' ↑H) ord
      (by rintro _ ⟨e,he,rfl⟩; exact hitA e he)
      (by rintro _ ⟨e,he,rfl⟩; exact hitB e he)
    exact ki.comp hq (Set.mapsTo_image ..)
  let Z (v u : V) : Finset ℝ := if h : v ∈ P ∧ u ∈ A ∪ B ∧ v ≠ u then
    (meet v h.1 u (mem_union.mp h.2.1) h.2.2).choose else ∅
  have zcap (v u) : (Z v u).card ≤ 2 := by
    dsimp only [Z]; split
    · rename_i h; exact (meet v h.1 u (mem_union.mp h.2.1) h.2.2).choose_spec.1
    · simp
  have zmeet {v} (hv : v ∈ P) {u} (hu : u ∈ A ∪ B) (t : ℝ) (huv : u ≠ v)
      (eq : f u t = f v t) : t ∈ Z v u := by
    simp only [Z, dif_pos (And.intro hv (And.intro hu huv.symm))]
    exact (meet v hv u (mem_union.mp hu) huv.symm).choose_spec.2 t eq
  let time := fun v e => RankChart.odo A B Z v (q e).1
  have hw {e} (he : e ∈ H) {v} (hv : v ∈ supp w e) : v ∈ P ∧ f v (q e).1 = (q e).2 := by
    obtain ⟨i,rfl⟩ := mem_supp.mp hv; exact ⟨within e he i,hits e he i⟩
  have ca := card_le_card hA; have cb := card_le_card hB
  refine ⟨⟨key,time,inj,le_rfl,?_,fun _ he _ hv => (hw he hv).1,?_,?_⟩⟩
  · intro e _; exact ⟨(card_filter_le ..).trans ca, (card_filter_le ..).trans cb⟩
  · intro e _ v _
    exact (RankChart.odo_bound A B Z (fun u _ => zcap v u) (q e).1).trans (by omega)
  · intro e he l hl v hve hvl
    have ext' := RankChart.rank_dist_le (A:=A) (B:=B) (Z:=Z) (f:=f) (v:=v)
      (fun u hu => cont u ((union_subset hA hB) hu)) (cont v (hw he hve).1)
      (fun _ hu => zmeet (hw he hve).1 hu) (q e).1 (q l).1
    rw [(hw he hve).2, (hw hl hvl).2] at ext'; exact ext'

end Erdos104.LittleDrawing

namespace Erdos104.LittleTiles.ClockChart
variable {E V : Type*} {T : Finset E} {P : Finset V} {w : E → Fin 3 → V} {n C : ℕ}

private def events (T : Finset E) (w : E → Fin 3 → V) (v : V) := T.filter fun e => v ∈ supp w e

/-- Optional adapter for consumers expecting a total natural-time path. The sampler itself
only used `ClockChart.lip` on actual flags, never a precomputed path-load estimate. -/
def path (A : ClockChart T P w n C) (v : V) (t : ℕ) : Grid :=
  (RankChart.interp (events T w v) (A.time v) (fun e => (A.loc e).1) t,
   RankChart.interp (events T w v) (A.time v) (fun e => (A.loc e).2) t)

theorem path_at (A : ClockChart T P w n C) {e v} (he : e ∈ T) (hv : v ∈ supp w e) :
    A.path v (A.time v e) = A.loc e := by
  have hm : e ∈ events T w v := mem_filter.mpr ⟨he,hv⟩
  apply Prod.ext
  · exact RankChart.interp_hit _ _ _ (fun e he f hf => (A.lip e (mem_filter.mp he).1 f
      (mem_filter.mp hf).1 v (mem_filter.mp he).2 (mem_filter.mp hf).2).1) hm
  · exact RankChart.interp_hit _ _ _ (fun e he f hf => (A.lip e (mem_filter.mp he).1 f
      (mem_filter.mp hf).1 v (mem_filter.mp he).2 (mem_filter.mp hf).2).2) hm

theorem path_lip (A : ClockChart T P w n C) (v : V) (s t : ℕ) :
    Nat.dist (A.path v s).1 (A.path v t).1 ≤ Nat.dist s t ∧
    Nat.dist (A.path v s).2 (A.path v t).2 ≤ Nat.dist s t :=
  ⟨RankChart.interp_dist_le .., RankChart.interp_dist_le ..⟩

end Erdos104.LittleTiles.ClockChart
