import Submission.T.Prune
import Submission.T.Forecast
import Submission.T.Supply
import Submission.T.Order
import Submission.T.Segment

noncomputable section
namespace Erdos104.T
open Filter Topology

/-- Arbitrarily large, but standard before passing to the original limit. -/
abbrev k (i : ℕ) := i.unpair.1 + 2
abbrev parent (i : ℕ) := i.unpair.2

namespace Time

def zoom (t : Time) : Time where
  F := time0.F.bind (fun j => t.F.map (Nat.pair j))
  top := by
    apply tendsto_id'.mp
    refine tendsto_atTop.mpr ?_
    intro n
    change ∀ᶠ j in time0.U, ∀ᶠ i in t.U, n ≤ Nat.pair j i
    exact Eventually.of_forall fun _ => ((eventually_ge_atTop n).filter_mono t.top).mono
      fun i h => h.trans (Nat.right_le_pair _ _)

variable {t : Time}

theorem atZoom {P : ℕ → Prop} : (∀ᶠ i in t.zoom.U, P i) ↔
    ∀ᶠ j in time0.U, ∀ᶠ n in t.U, P (Nat.pair j n) := Iff.rfl

theorem inherit (t : Time) : Tendsto parent t.zoom.U t.U := by
  refine tendsto_def.mpr fun s h => ?_
  change ∀ᶠ i in t.zoom.U, parent i ∈ s
  rw [atZoom]; simp only [parent, Nat.unpair_pair]; exact Eventually.of_forall fun _ => h

theorem scale (t : Time) : Tendsto k t.zoom.U atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  rw [atZoom]; simp only [k, Nat.unpair_pair]
  exact ((eventually_ge_atTop n).filter_mono time0.top).mono fun i hi =>
    Eventually.of_forall fun _ => Nat.le_add_right_of_le hi

theorem big (t : Time) : Tendsto (fun i => (k i : ℝ)) t.zoom.U atTop :=
  tendsto_natCast_atTop_atTop.comp t.scale

/-- Use original closeness parameters with arbitrary dependence on `k`. -/
theorem before (t : Time) {P : ℕ → ℕ → Prop} (h : ∀ j : ℕ, 2 ≤ j → ∀ᶠ n in t.U, P j n) :
    ∀ᶠ i in t.zoom.U, P (k i) (parent i) := by
  rw [atZoom]; simp only [k, parent, Nat.unpair_pair]
  exact Eventually.of_forall fun j => h _ (by omega)

lemma choose {α : Type} [Nonempty α] {P : ℕ → α → Prop} (h : ∀ᶠ i in t.U, ∃ x, P i x) :
    ∃ x : ℕ → α, ∀ᶠ i in t.U, P i (x i) := by
  classical
  choose! x hx using (show ∀ i, (∃ a, P i a) → ∃ a, P i a from fun _ a => a)
  exact ⟨x, h.mono hx⟩

lemma forall_u {α : Type} [Nonempty α] {S : ℕ → Set α} {P : ℕ → α → Prop}
    (h : ∀ f : ℕ → α, (∀ᶠ i in t.U, f i ∈ S i) → ∀ᶠ i in t.U, P i (f i)) :
    ∀ᶠ i in t.U, ∀ x ∈ S i, P i x := by
  by_contra hn
  have he := Ultrafilter.eventually_not.mpr hn
  simp only [not_forall] at he
  obtain ⟨f,hf⟩ := choose he
  exact (Ultrafilter.eventually_not.mp (hf.mono fun _ hh => hh.2)) (h f (hf.mono fun _ hh => hh.1))

lemma fixed {α : Type} [Finite α] (t : Time) (f : ℕ → α) : ∃ a, ∀ᶠ i in t.U, f i = a := by
  have h : ∃ᶠ i in t.U, ∃ a, f i = a := Frequently.of_forall fun i => ⟨_,rfl⟩
  exact frequently_exists.mp h |>.imp fun _ h => Ultrafilter.frequently_iff_eventually.mp h
end Time
end Erdos104.T
