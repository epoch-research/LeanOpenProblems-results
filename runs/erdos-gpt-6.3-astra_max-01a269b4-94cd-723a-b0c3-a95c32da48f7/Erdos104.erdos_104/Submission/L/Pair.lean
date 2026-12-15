import Submission.L.Base

noncomputable section
namespace Erdos104.L
open Erdos104 D A M W T Z H P Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ}
variable {ι : Type} [Fintype ι]

private lemma row_scalar (g : ℕ → V → ℝ)
    (hb : Bounded Y.s (fun i p => g i p.1))
    (hz : ∀ i e, err Y (fun i p => g i p.1) i e = 0) :
    Scalar Y (fun i p => g i p.1) := by
  refine ⟨hb, ?_, ?_⟩
  · unfold Slow
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    dsimp only [Clock.avg]
    rw [Finset.sum_eq_zero, zero_div]
    intro p hp
    have he : ((Y.s i).step p).1 = p.1 := (Y.p i).rows.line p hp
    rw [he, sub_self, abs_zero]
  · simp [Low, hz]

def base (Y : Pulse a τ) : Lab Y Bool where
  h j := if j then slope Y else Z.one
  ok := by
    intro j
    cases j
    · refine row_scalar (Y := Y) (fun _ _ => 1) (Z.bounded_one _) ?_
      intro i e
      unfold err rel read
      ring
    · refine row_scalar (Y := Y) (fun i => (Y.p i).b.m) ?_ ?_
      · refine ⟨a.K, zero_lt_one.trans_le a.hk, Eventually.of_forall fun i p hp => ?_⟩
        exact (Y.p i).b.bd p.1 ((Y.p i).line (mem_pairs.mp hp).1)
      · intro i e
        unfold err rel read slope
        ring
  o := false
  m := true
  normed := Eventually.of_forall fun _ _ _ => ⟨rfl, rfl⟩

theorem Lab.extra (h : Lab Y ι) {f : Pay} (hf : Scalar Y f) :
    ∃ k : Lab Y (Option ι), k.h none = f ∧ (∀ j, k.h (some j) = h.h j) ∧
      k.m = some h.m ∧ k.o = some h.o := by
  let k : Lab Y (Option ι) := {
    h := fun j => j.elim f h.h
    ok := by rintro (_ | j); exact hf; exact h.ok j
    o := some h.o
    m := some h.m
    normed := h.normed }
  exact ⟨k, rfl, fun _ => rfl, rfl, rfl⟩

end Erdos104.L
