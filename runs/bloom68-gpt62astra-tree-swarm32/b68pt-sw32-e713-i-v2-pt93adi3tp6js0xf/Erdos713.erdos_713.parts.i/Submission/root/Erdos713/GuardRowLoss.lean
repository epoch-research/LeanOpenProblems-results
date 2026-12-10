import Submission.Erdos713.OneStepLoss

/-! # Converting a single-gate constraint estimate into an extension estimate -/

namespace E713.PPath

open Finset
open scoped Classical

variable {k : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {marks : V → V → Finset W} {near : W → Finset V} {a : V} {r : Trace k V}

theorem guard_reject_le (wt : (V × V × V × V) → ℝ) (hwt : ∀ g, 0 ≤ wt g)
    (hg : Guard marks near a r)
    (extend : ∀ g, 0 < wt g → (∀ c, node g c ∉ insert a (coreSet r)) →
      Disjoint (markSet marks r) (mr marks g) → (∀ w ∈ markSet marks r, g.1 ∉ near w) →
      Guard marks near a (Fin.snoc r g))
    {emit touch nout : ℝ} (hcore : ∀ c z, oneLoss wt (fun g => node g c = z) ≤ emit)
    (htouch : ∀ w ∈ markSet marks r, last a r ∉ near w → oneLoss wt (fun g => w ∈ mr marks g) ≤ touch)
    (hout : ∀ w ∈ markSet marks r, oneLoss wt (fun g => g.1 ∈ near w) ≤ nout) :
    oneLoss wt (fun g => ¬ Guard marks near a (Fin.snoc r g)) ≤
      4 * (insert a (coreSet r)).card * emit + (markSet marks r).card * touch + (markSet marks r).card * nout := by
  apply (oneLoss_le_on_support hwt ?_).trans
    (row_bad_le marks near wt hwt _ _ _ hg.light hcore htouch hout)
  intro g hp reject
  by_contra hb
  exact reject (extend g hp (fun c hc => hb (Or.inl ⟨c,hc⟩))
    (by by_contra hd; exact hb (Or.inr (Or.inl hd)))
    (fun w hw hnear => hb (Or.inr (Or.inr ⟨w,hw,hnear⟩))))

end E713.PPath
