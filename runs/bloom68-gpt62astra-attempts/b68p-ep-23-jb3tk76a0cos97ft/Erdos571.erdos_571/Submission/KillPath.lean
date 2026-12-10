import Submission.Signals
import Submission.KillPathLimb
import Submission.KillPathObstruction

/-! # Elimination of dense raw ample paths (§§4–5 of the satellite induction)

`killPathOdd` works in one prescribed absolute orientation. `killPathEven`
uses two opposite candidates of the same stretch length; their words, powers,
and deleted limb lengths may differ. Both conclusions use one amplitude for
all lengths `2 ≤ j ≤ W.k`. No absence of other signals is assumed.
-/
namespace E571
open Filter Finset Chain

namespace KillPath

/-- A single rooted guard edge forces the alternative on its own, so no
signal is needed. `k` can be the other candidate's bound. -/
private theorem of_single {P B K t : ℕ} {W : Word} {b : Bool} {out : Goal} (k : ℕ)
    (single : W.shape = {Strand.guard W.start}) (finish : ∀ {n} (H : Host n), W.Occurs H b t → out H) :
    ∀ L : ℕ, ∃ M : ℕ, ∀ᶠ w : World K in World.large P B K, ¬out w.H →
      ∀ j, 2 ≤ j → j ≤ k → ¬PathSignal w.H w.d j M L := by
  intro L; refine ⟨0,?_⟩
  have occ : ∀ᶠ w : World K in World.large P B K, W.Occurs w.H b t :=
    eventually_of_forces (Word.single_forces single b)
  filter_upwards [occ] with w hw using fun no => (no (finish w.H hw)).elim

end KillPath
open KillPath

/-- For odd stretch length a raw signal forces the prescribed oriented
power (or `out` already holds). The observed side is not prescribed. -/
theorem killPathOdd {P B K t : ℕ} {W : Word} {b : Bool} {out : Goal}
    (el : W.Eligible P B) (odd : Odd W.k) (ht : 0 < t)
    (finish : ∀ {n} (H : Host n), W.Occurs H b t → out H)
    (ready : ReadyBelow P B K out W b) :
    ∀ L : ℕ, ∃ M : ℕ, ∀ᶠ w : World K in World.large P B K, ¬out w.H →
      ∀ j, 2 ≤ j → j ≤ W.k → ¬PathSignal w.H w.d j M L := by
  rcases W.limb_or_single with limb | single
  · obtain ⟨cut⟩ := limb
    intro L
    let D := densityLoss K L W.k
    apply eliminate W.k L (W.twoPathThreshold t K (2*D))
      (fun i A => PathCap.threshold K (2*D) i cut.len (routeBudget cut t) A)
    · exact fun w _ hd ab large => finish w.H (W.odd_dense_twoPath odd b t w.H w.hn hd w.reg ab large)
    · intro i hi hk A m large
      filter_upwards [prepared_limb cut el ready ht (PathCap.scale K (2*D) i)] with w put
      intro no hd F mass pin heavy
      obtain ⟨obs,cap⟩ := PathCap.unoriented_cap w.hn hd w.reg hi hk cut.length_choice F mass pin heavy large
      apply finish w.H (put no (cap _ ?_))
      intro hk' _; obtain ⟨a,ha⟩ := odd; omega
  · exact of_single W.k single finish

/-- For even stretch length use the candidate aligned with the dense side.
The preparations are in the inherited orientations of the two candidates,
not both in the orientation of one of them. -/
theorem killPathEven {P B K t q : ℕ} {W F : Word} {out : Goal}
    (same : W.k = F.k) (even : Even W.k) (elW : W.Eligible P B) (elF : F.Eligible P B)
    (ht : 0 < t) (hq : 0 < q)
    (finishW : ∀ {n} (H : Host n), W.Occurs H false t → out H)
    (finishF : ∀ {n} (H : Host n), F.Occurs H true q → out H)
    (readyW : ReadyBelow P B K out W false) (readyF : ReadyBelow P B K out F true) :
    ∀ L : ℕ, ∃ M : ℕ, ∀ᶠ w : World K in World.large P B K, ¬out w.H →
      ∀ j, 2 ≤ j → j ≤ W.k → ¬PathSignal w.H w.d j M L := by
  rcases W.limb_or_single with limbW | single
  · rcases F.limb_or_single with limbF | single
    · obtain ⟨left⟩ := limbW
      obtain ⟨right⟩ := limbF
      intro L
      let D := densityLoss K L W.k
      let floor₀ i A := PathCap.threshold K (2*D) i left.len (routeBudget left t) A
      let floor₁ i A := PathCap.threshold K (2*D) i right.len (routeBudget right q) A
      apply eliminate W.k L (max (W.twoPathThreshold t K (2*D)) (F.twoPathThreshold q K (2*D)))
        (fun i A => max (floor₀ i A) (floor₁ i A))
      · intro w m hd ab large
        exact (W.either_dense_twoPath F t q w.H w.hn hd w.reg ab large).elim (finishW w.H) (finishF w.H)
      · intro i hi hk A m large
        let C := PathCap.scale K (2*D) i
        filter_upwards [prepared_limb left elW readyW ht C,prepared_limb right elF readyF hq C] with w put₀ put₁
        intro no hd paths mass pin heavy
        obtain ⟨obs,cap⟩ := unoriented_caps w.hn hd w.reg hi hk paths mass pin heavy
        cases obs with
        | false =>
          apply finishW w.H (put₀ no ?_)
          exact cap _ _ left.length_choice ((le_max_left ..).trans large) _
            (fun _ _ => side_core_of_even even false left.center)
        | true =>
          apply finishF w.H (put₁ no ?_)
          exact cap _ _ (by simpa only [same] using right.length_choice) ((le_max_right ..).trans large) _
            (fun _ _ => side_core_of_even (same ▸ even) true right.center)
    · exact of_single W.k single finishF
  · exact of_single W.k single finishW

end E571
