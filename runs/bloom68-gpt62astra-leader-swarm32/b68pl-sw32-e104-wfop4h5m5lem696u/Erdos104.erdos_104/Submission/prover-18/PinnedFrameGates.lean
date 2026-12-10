import Submission.PinnedPocket
import Submission.SeedCircuit
import Submission.ScalarTemplate

/-! # Stable robust pocket to small polynomial seed charts

Every pinned proper frame of the same robust pocket can select small seed sites. All slate
labels at each owner are actual retained center labels. A single finite menu of two numerators
and one denominator in 72 scalar leaves serves all owners, rosters, pins, times and sizes.
- This result does not assume any symbolic square roots at the limiting configuration.
- The seed set and leaf choices need not be the same at different times. -/
namespace Erdos104.PinnedFrameGates
noncomputable section
open Finset Seed Seed.MaskedSchedule SeedCircuit StablePocket
open scoped Classical

private lemma quart {L B m : ℕ} (hcap : 40*(1+B)≤L)
    (hm : L*(L-2*(1+B))*(L-(4*(1+B)+8*(2+2*B))) ≤ m) : L^3 ≤ 4*m := by
  have a : L ≤ 2*(L-2*(1+B)) := by omega
  have b : L ≤ 2*(L-(4*(1+B)+8*(2+2*B))) := by omega
  calc L^3 = L*(L*L) := by ring
       _ ≤ L*((2*(L-2*(1+B)))*(2*(L-(4*(1+B)+8*(2+2*B))))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul a b)
       _ = 4*(L*(L-2*(1+B))*(L-(4*(1+B)+8*(2+2*B)))) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ hm

private lemma cap_cards {P : Type*} [DecidableEq P] {L B : ℕ} {x : P→ℂ} {q s0 : P→Fin L→ℂ} (i : P)
    (hq : PinnedPocket.Sample univ (x i) (q i) (s0 i) B) (hc : 40*(1+B)≤L) :
    L^3 ≤ 4*(G x q s0 i).card :=
  quart hc <| by simpa only [G,card_univ, Fintype.card_fin] using
    GateCircle.real_gates univ (x i) (q i) (s0 i) hq.inj hq.hit hq.cap

variable {N m J N₀ : ℕ} {A : Collapse.Pattern N m} {hp : Collapse.Populated A}
variable (P : Ready A hp J 40 N₀)

abbrev rows : P.run.sel.O → Finset P.run.sel.U := MarkedPocket.slots P.run.sel.localSlot

/-- The original retained row indices remain bijective with the actual triples, so that
pair uniqueness is the required `PairCapOne` for center labels, not merely for row values. -/
lemma cap_one : PairCapOne (rows P) := by
  apply pairCapOne_iff.mpr
  intro a b hab e g hae hbe hag hbg
  by_contra heg
  have hne : (P.run.sel.rho e : Finset ↥P.run.sel.U) ≠ (P.run.sel.rho g : Finset ↥P.run.sel.U) :=
    fun e' ↦ heg (P.run.sel.rho.injective (Subtype.ext e'))
  unfold rows at hae hbe hag hbg
  rw [← P.run.sel.rho_slots e] at hae hbe
  rw [← P.run.sel.rho_slots g] at hag hbg
  exact hab (P.run.sel.linear (P.run.sel.rho e).property (P.run.sel.rho g).property hne ⟨hae,hag⟩ ⟨hbe,hbg⟩)

/-- One schedule of selected original center indices works at all times. No mask has yet
been chosen, since the proper-frame reflected tests may depend on the frame. -/
def schedule : Schedule (rows P) P.run.length := by
  apply Schedule.ofDegree _ _ (fun e ↦ ?_) (cap_one P) (fun i ↦ ?_)
  · unfold rows; rw [← P.run.sel.rho_slots e]; exact P.run.sel.three _ (P.run.sel.rho e).property
  · have hstar : MaskedSchedule.star (rows P) i = (P.run.snap 0).star i := by
      ext e; simp only [rows,MaskedSchedule.star,mem_filter,mem_univ,true_and,
        MarkedPocket.mem_slots,CircleJacobian.Snapshot.mem_star,P.run.snap_idx 0]
    rw [hstar]; have := P.stars 0 i; omega

/-- Uniform per-frame output in the `Covered` format: no other conditional count,
substar-orientation input, pin regularity or recipe oracle is needed after `Ready`. -/
theorem frame_charts (J : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ N₀ : ℕ, ∀ {N m : ℕ} {A : Collapse.Pattern N m} {hp : Collapse.Populated A}
      (P : Ready A hp J 40 N₀) (t : ℕ) (p u : ℂ), ‖u‖=1 →
      ∃ S : Finset P.run.sel.U, (S.card : ℝ) ≤ ε * Real.sqrt P.run.sel.U.card ∧
        ScalarTemplate.Covered template_num (fun _ ↦ template_den) S (split (PinnedPocket.site P.run t p u)) := by
  obtain ⟨N₀,small⟩ := uniform_for_links.{0} (8*(12*J)) 4 (by decide) hε
  refine ⟨N₀,?_⟩
  intro N m A hp P t p u hu
  let s := schedule P
  let x := PinnedPocket.site P.run t p u
  let q (i : P.run.sel.U) := PinnedPocket.cen P.run t p u ∘ s.mark i
  let s0 (i : P.run.sel.U) (j : Fin P.run.length) := x (s.links.left i j)+x (s.links.right i j)-q i j
  have hsam i := PinnedPocket.sampled P.run (W:=Fin P.run.length) t i (s.mark i) (s.links.left i) (s.links.right i)
    (s.owner_mem i) (s.erase_owner i) (s.partners_ne i) p u hu
  have proper : RowsProper s x q s0 := by
    intro i j
    have h := (hsam i).2 j
    exact ⟨h.ab,h.ia,h.ib,h.distinct.symm,h.reflect,h.qa,h.qb,h.qi⟩
  have card i : P.run.length^3 ≤ 4*(G x q s0 i).card := cap_cards i (hsam i).1 P.cap
  obtain ⟨S,hv,hsize⟩ := small (P:=↥P.run.sel.U) (by simpa using P.large)
    (by simpa using P.scaled) s.links (G x q s0) card
  exact ⟨S,by simpa using hsize,fun j _ ↦ scalar_witnesses s proper hv j⟩

end
end Erdos104.PinnedFrameGates
