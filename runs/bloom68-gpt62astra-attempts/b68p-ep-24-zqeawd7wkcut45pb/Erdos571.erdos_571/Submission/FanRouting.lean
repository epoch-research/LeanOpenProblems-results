import Submission.FanSkeleton

/-! Route the left-to-right paths. A fresh layer at the right end is committed before
recursing; only once all the layers have been placed do we use the plugs. -/

namespace E571.Fan
noncomputable section
open Finset Fintype
open scoped Classical

variable {S E W : Type} {G : SimpleGraph W} {k n T : ℕ}

/-- The edge condition on a path with specified endpoints and `k` internal slots. -/
def Steps (G : SimpleGraph W) (x y : W) (m : Fin k → W) :=
  ∀ i : Fin (k+1), G.Adj (chain x y m i.castSucc) (chain x y m i.succ)

private theorem steps_snoc {x y z : W} {m : Fin k → W} (h : Steps G x y m) (hyz : G.Adj y z) :
    Steps G x z (Fin.snoc m y) := by
  intro i
  have hc : chain x z (Fin.snoc m y) = Fin.snoc (chain x y m) z :=
    Fin.cons_snoc_eq_snoc_cons x (Fin.snoc m y) z
  rw [hc]
  cases i using Fin.lastCases with
  | last => simpa [chain, Fin.succ_last] using hyz
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
    exact h i

private theorem plugBlock [Fintype W] {x y : W} (h : Plug G (n+1) T x y)
    (s : Finset W) (hs : s.card ≤ T) : ∃ q : Fin n ↪ W, Steps G x y q ∧ ∀ i, q i ∉ s := by
  obtain ⟨a,⟨ha,hadj⟩,hx,hy,havoid⟩ := h s hs
  let q : Fin n ↪ W := ⟨fun i => a i.castSucc.succ,
    fun _ _ hq => Fin.castSucc_inj.mp (Fin.succ_inj.mp (ha hq))⟩
  have heq : chain x y q = a := by
    funext i
    cases i using Fin.cases with
    | zero => simpa [chain] using hx.symm
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa [chain] using hy.symm
      | cast i => simp only [chain, Fin.cons_succ, Fin.snoc_castSucc]; rfl
  refine ⟨q, ?_, fun i => havoid _ (Nat.zero_lt_succ _) (Nat.succ_lt_succ i.isLt)⟩
  intro i; simpa only [heq] using hadj i

/-- Move the most recently exposed end of each route into the last private slot. -/
private def snocSlots (S E : Type) (k : ℕ) : S ⊕ E × Fin (k+1) ↪ (S ⊕ E) ⊕ E × Fin k where
  toFun := Sum.elim (fun x => .inl (.inl x))
    (fun z => Fin.snoc (α := fun _ : Fin (k+1) => (S ⊕ E) ⊕ E × Fin k)
      (fun i => .inr (z.1,i)) (.inl (.inr z.1)) z.2)
  inj' := by
    let undo : (S ⊕ E) ⊕ E × Fin k → S ⊕ E × Fin (k+1)
      | .inl (.inl x) => .inl x
      | .inl (.inr e) => .inr (e, Fin.last k)
      | .inr (e,i) => .inr (e, i.castSucc)
    apply Function.LeftInverse.injective (g := undo)
    rintro (x | ⟨e,i⟩)
    · rfl
    · cases i using Fin.lastCases <;> simp only [Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc] <;>
        rfl

/-- `S` contains all previously occupied slots. The ends of the legs are at distance `b`
from the terminal side. Each recursive step grows the legs by one edge and charges exactly
`card E` additional occupied slots against the same total budget. -/
theorem route [Fintype W] [Fintype E] (D : Core G (T+1)) (n b : ℕ) {S : Type} [Fintype S]
    (f : S ↪ W) (l r : E → S) (hl : ∀ e y, y ∈ D.A → Plug G (n+1) T (f (l e)) y)
    (hr : ∀ e, f (r e) ∈ part D b) (budget : card S + card E * (n+b) ≤ T) :
    ∃ g : S ⊕ E × Fin (n+b) ↪ W, (∀ x, g (.inl x) = f x) ∧
      ∀ e, Steps G (f (l e)) (f (r e)) (fun i => g (.inr (e,i))) := by
  induction b generalizing S with
  | zero =>
    exact pack f T (by simpa using budget) _ (fun e => plugBlock (hl e _ (by simpa using hr e)))
  | succ b ih =>
    rw [Nat.add_succ, Nat.mul_succ] at budget
    obtain ⟨p,hp,hend⟩ := layer D b f r hr (by omega)
    obtain ⟨g,hg,hsteps⟩ := ih p (fun e => .inl (l e)) Sum.inr (by
      intro e y hy; rw [hp]; exact hl e y hy) (fun e => (hend e).1) (by
      rw [card_sum]; omega)
    let f' := (snocSlots S E (n+b)).trans g
    refine ⟨f', fun x => (hg _).trans (hp _), fun e => ?_⟩
    have hm : (fun i => f' (.inr (e,i))) =
        Fin.snoc (fun i => g (.inr (e,i))) (g (.inl (.inr e))) :=
      Fin.comp_snoc g (fun i => .inr (e,i)) (.inl (.inr e))
    change Steps G (f (l e)) (f (r e)) (fun i : Fin (n+b+1) => f' (.inr (e,i)))
    rw [hm, hg]
    exact steps_snoc (by simpa only [hp] using hsteps e) (hend e).2.symm

end
end E571.Fan
