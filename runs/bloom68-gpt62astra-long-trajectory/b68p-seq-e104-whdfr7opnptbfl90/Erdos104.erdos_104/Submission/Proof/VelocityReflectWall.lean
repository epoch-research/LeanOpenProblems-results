import Submission.Proof.VelocityReflectTests
import Submission.Proof.VelocityReflectFactors

/-! # Packaging vertical and full-site exclusions for an arbitrary wall -/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped Classical

/-- No hypotheses about the wall other than nonvanishing and bidegree. A total
degree bound also bounds these two coordinate degrees. -/
structure Wall (D : ℕ) where
  eqn : Plane
  ne : eqn ≠ 0
  bounded : Bounded D eqn

namespace Wall
variable {D : ℕ} (W : Wall D)

def parts := (factors_exist W.eqn W.ne).some

theorem num_curves : W.parts.curves.card ≤ D := W.parts.card_curves.trans W.bounded.1

theorem num_vertical : W.parts.vertical.card ≤ D := W.parts.card_vert.trans (swap_bound.mpr W.bounded.2)

theorem piece_bound (G : Plane) (hG : G ∈ W.parts.curves) : Bounded D G :=
  bounded_of_dvd (W.parts.component _ hG).2.2 W.ne W.bounded

private theorem menu_exists (G : Plane) (hG : G ∈ W.parts.curves) :
    ∃ e : Test, e.width ≤ D ∧ ∀ s a, Full G s a → e.Bad s a :=
  exists_test (W.parts.component _ hG).2.1 (W.piece_bound _ hG)

def test (G : Plane) : Test := if h : G ∈ W.parts.curves then (W.menu_exists G h).choose else .none

theorem test_spec (G : Plane) (hG : G ∈ W.parts.curves) :
    (W.test G).width ≤ D ∧ ∀ s a, Full G s a → (W.test G).Bad s a := by
  simpa only [test, dif_pos hG] using (W.menu_exists G hG).choose_spec

/-- The continuum relation only uses these fixed tests of the numerical jet;
no site-list membership or test of rational-function equality is required. -/
def Safe (s a : ℂ) : Prop := (∀ b ∈ W.parts.vertical, dist s b ≠ 1) ∧
    ∀ G ∈ W.parts.curves, ¬ (W.test G).Bad s a

def Hit (z v : ℂ) : Prop := ∃ G ∈ W.parts.curves, value G z v = 0

theorem safe_nonfull {s a : ℂ} (h : W.Safe s a) {G : Plane} (hg : G ∈ W.parts.curves) :
    ¬ Full G s a := fun hf ↦ h.2 G hg ((W.test_spec G hg).2 s a hf)

theorem hit_of_safe {s a z v : ℂ} (hs : W.Safe s a) (hbar : Bar s a z v) (hw : value W.eqn z v = 0) :
    W.Hit z v := by
  rcases W.parts.covers z v hw with h | h
  · exact (hs.1 z h (by rw [dist_comm, dist_eq_norm]; exact hbar.1)).elim
  · exact h

/-- Vertical positions cost at most `2n` sites each; all component tests cost
at most `1+2Dn` each. The estimate also applies to tables with rich sites. -/
theorem unsafe_card {P S : Finset ℂ} {vel : ℂ → ℂ} (hw : Witnessed P S) (hx : Expands vel S) :
    (S.filter (fun s ↦ ¬ W.Safe s (vel s))).card ≤ D*(P.card*2) + D*(1+D*(P.card*2)) := by
  let V := W.parts.vertical.biUnion fun b ↦ S.filter (fun s ↦ dist s b = 1)
  let U := W.parts.curves.biUnion fun G ↦ S.filter (fun s ↦ (W.test G).Bad s (vel s))
  have hV : V.card ≤ D*(P.card*2) := (card_biUnion_le_card_mul _ _ _ (fun b _ ↦ circle_card hw b 1)).trans
    (Nat.mul_le_mul_right _ W.num_vertical)
  have hU : U.card ≤ D*(1+D*(P.card*2)) := (card_biUnion_le_card_mul _ _ _ (fun G hg ↦
    ((W.test G).card_bad hw hx).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (W.test_spec G hg).1) 1))).trans
      (Nat.mul_le_mul_right _ W.num_curves)
  refine (card_le_card (t := V ∪ U) ?_).trans ((card_union_le ..).trans (Nat.add_le_add hV hU))
  intro s hs; obtain ⟨hS,hs⟩ := mem_filter.mp hs
  apply Not.imp_symm (b := W.Safe s (vel s)) ?_ hs
  intro h
  exact ⟨fun b hb hd ↦ h (mem_union_left _ (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hS,hd⟩⟩)),
    fun G hg he ↦ h (mem_union_right _ (mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨hS,he⟩⟩))⟩

end Wall
end
end Audit104.VelocityReflect
