import Submission.Prepare
import Submission.FindSignal
import Submission.KillTile
import Submission.KillPath

/-!
# Forcing powers of eligible guarded chains

The induction parameter counts edges **before** taking powers. Thus in a
smaller satellite the power and the regularity ratio can be increased when
preparing its guard. For even stretch lengths the induction keeps two
candidates: the one on the other side of the host remains forbidden when a
satellite replaces the candidate on the first side.
-/
namespace E571
open Filter Chain

/-- The counting argument supplies a dense signal at any given amplitude;
choose the amplitude only after the two exclusion bounds are known. -/
private theorem close_signals {P B K : ℕ} {out : Goal} {W : Word} {b : Bool}
    (el : W.Eligible P B)
    (paths : ∀ L : ℕ, ∃ M : ℕ, ∀ᶠ w : World K in World.large P B K, ¬out w.H →
      ∀ j, 2 ≤ j → j ≤ W.k → ¬PathSignal w.H w.d j M L)
    (tiles : ∀ L : ℕ, ∃ M : ℕ, ∀ᶠ w : World K in World.large P B K, ¬out w.H →
      ∀ l h, W.Valid l h → ¬TileSignal W b l h w.H w.d M L) :
    ∀ᶠ w : World K in World.large P B K, out w.H := by
  obtain ⟨L,_,signal⟩ := findSignal el b K
  obtain ⟨u,hu⟩ := paths L
  obtain ⟨v,hv⟩ := tiles L
  filter_upwards [signal (max u v),hu,hv] with w hw h₁ h₂
  by_contra hn
  rcases hw with ⟨j,hj,hk,h⟩ | ⟨l,h,ok,x⟩
  · exact h₁ hn j hj hk (h.weaken (le_max_left u v))
  · exact h₂ hn l h ok (TileSignal.weaken (W := W) (b := b) (l := l) (h := h) x (le_max_right u v))

/-- Odd-length links: force the individually prescribed orientation. -/
theorem odd_guarded {P B : ℕ} (W : Word) (el : W.Eligible P B) (ho : Odd W.k)
    (b : Bool) (t : ℕ) (ht : 0 < t) : Forces P B (fun H => W.Occurs H b t) := by
  let out : Goal := fun H => W.Occurs H b t
  have hm : MonotoneGoal out := monotone_occurs W b t
  apply forces_of_eventually
  intro K
  have ready : ReadyBelow P B K out W b := by
    intro S hk small elig i lo hi
    apply prepared_of_forces S i lo hi b out hm _ K
    intro q hq
    have force := odd_guarded S elig (hk.symm ▸ ho) b q hq
    exact forces_mono force (fun x => Or.inl x)
  exact close_signals el (killPathOdd el ho ht (fun _ x => x) ready)
    (killTile el ht (fun _ x => x) ready)
termination_by W.measure

/-- Even-length links: force at least one of two powers on opposite sides. -/
theorem even_guarded {P B : ℕ} (W F : Word) (same : W.k = F.k) (he : Even W.k)
    (elW : W.Eligible P B) (elF : F.Eligible P B) (t q : ℕ) (ht : 0 < t) (hq : 0 < q) :
    Forces P B (fun H => W.Occurs H false t ∨ F.Occurs H true q) := by
  let out : Goal := fun H => W.Occurs H false t ∨ F.Occurs H true q
  have hm : MonotoneGoal out := MonotoneGoal.or (Q := fun H => W.Occurs H false t) (Q' := fun H => F.Occurs H true q) (monotone_occurs W false t) (monotone_occurs F true q)
  apply forces_of_eventually
  intro K
  have left : ReadyBelow P B K out W false := by
    intro S hk small elig i lo hi
    apply prepared_of_forces S i lo hi false out hm _ K
    intro u hu
    have force := even_guarded S F (hk.trans same) (hk.symm ▸ he) elig elF u q hu hq
    exact forces_mono force (fun x => x.elim Or.inl (fun y => Or.inr (Or.inr y)))
  have right : ReadyBelow P B K out F true := by
    intro S hk small elig i lo hi
    apply prepared_of_forces S i lo hi true out hm _ K
    intro u hu
    have force := even_guarded W S (same.trans hk.symm) he elW elig t u ht hu
    exact forces_mono force (fun x => x.elim (fun y => Or.inr (Or.inl y)) Or.inl)
  exact close_signals elW
    (killPathEven same he elW elF ht hq (fun _ => Or.inl) (fun _ => Or.inr) left right)
    (killTile elW ht (fun _ => Or.inl) left)
termination_by W.measure + F.measure
decreasing_by all_goals omega

theorem guarded_induction : Chain.SparseInduction := ⟨odd_guarded,even_guarded⟩

end E571
