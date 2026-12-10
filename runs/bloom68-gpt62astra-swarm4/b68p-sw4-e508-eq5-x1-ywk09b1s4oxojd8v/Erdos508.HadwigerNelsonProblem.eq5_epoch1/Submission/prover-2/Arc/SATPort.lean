import Submission.Arc.Singleton
import Submission.SAT.Geometry

/-!
# Optional adapter to the finite patch of f-38

No refutation or numerical SAT fact is imported. The only extra import is the
exact coordinates and the `edge_iff[_rotated]` bridge. The window `W` is arbitrary.
-/

open Set

namespace Arc.SATPort

/-- Pullback of the actual closure labels under the one chosen rotation. -/
def labels (C : FiveColoring) (c : ℂ) (θ : ℝ) (p : ℂ) (i : SAT.Color) : Prop :=
  i ∈ C.paletteAt (position c p θ)

/-- A common regular angle realizes every cover and edge exclusion on one patch. -/
theorem single_at_regular (C : FiveColoring) (c : ℂ) {θ : ℝ}
    (S : C.Sample c (fun p : ↥SAT.V => SAT.embed p.1) θ) :
    SAT.Covers (fun p => labels C c θ (SAT.embed p)) ∧
    SAT.Separated (fun p => labels C c θ (SAT.embed p)) := by
  constructor
  · intro p hp; exact S.lists.covers ⟨p, hp⟩
  · intro p hp q hq he i hi
    obtain ⟨hd, hdet⟩ := (SAT.edge_iff p q).mp he
    exact Set.disjoint_left.mp (S.lists.separated ⟨p,hp⟩ ⟨q,hq⟩ hd hdet) hi

theorem exists_single (C : FiveColoring) (c : ℂ) {W : Set ℝ} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ θ ∈ W, C.Sample c (fun p : ↥SAT.V => SAT.embed p.1) θ ∧
      SAT.Covers (fun p => labels C c θ (SAT.embed p)) ∧
      SAT.Separated (fun p => labels C c θ (SAT.embed p)) := by
  obtain ⟨θ, hθ, S⟩ := C.exists_sample c (fun p : ↥SAT.V => SAT.embed p.1) hW hne
  exact ⟨θ, hθ, S, single_at_regular C c S⟩

/-- This part does not need regularity: a full central palette makes each ring
point rich in ordinary closure labels. At a sample these are also the arc labels. -/
theorem single_rich_of_full_center (C : FiveColoring) (c : ℂ) (θ : ℝ)
    (hc : C.paletteAt c = univ) : SAT.Rich (fun p => labels C c θ (SAT.embed p)) := by
  intro p hp
  have hunit : ∀ q ∈ SAT.U, SAT.IsUnit q := by decide
  apply C.rich_of_full_center hc
  change dist (c + phase θ * SAT.embed p) c = 1
  rw [add_comm c, dist_add_self_left, norm_mul, norm_phase, one_mul]
  exact (SAT.unit_iff p).mp (hunit p hp)

/-- Both pre-rotated copies are part of the same family of sites. -/
noncomputable def doubleSite (j : Fin 2 × ↥SAT.V) : ℂ := SAT.eta^(j.1.val+1) * SAT.embed j.2.1

def doubleLabels (C : FiveColoring) (c : ℂ) (θ : ℝ) (b : Fin 2) : SAT.Labels :=
  fun p => labels C c θ (SAT.eta^(b.val+1)*SAT.embed p)

theorem double_at_regular (C : FiveColoring) (c : ℂ) {θ : ℝ} (S : C.Sample c doubleSite θ) :
    (∀ b, SAT.Covers (doubleLabels C c θ b)) ∧
    (∀ b, SAT.Separated (doubleLabels C c θ b)) ∧ SAT.Glued (doubleLabels C c θ) := by
  refine ⟨fun b p hp => S.lists.covers (b, ⟨p,hp⟩), ?_, SAT.glued_of_positions (labels C c θ)⟩
  intro b p hp q hq he i hi
  have hr : ‖SAT.eta^(b.val+1)‖ = 1 := by rw [norm_pow, SAT.norm_eta, one_pow]
  obtain ⟨hd,hdet⟩ := (SAT.edge_iff_rotated _ hr p q).mp he
  exact Set.disjoint_left.mp (S.lists.separated (b,⟨p,hp⟩) (b,⟨q,hq⟩) hd hdet) hi

theorem exists_double (C : FiveColoring) (c : ℂ) {W : Set ℝ} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ θ ∈ W, C.Sample c doubleSite θ ∧
      (∀ b, SAT.Covers (doubleLabels C c θ b)) ∧
      (∀ b, SAT.Separated (doubleLabels C c θ b)) ∧ SAT.Glued (doubleLabels C c θ) := by
  obtain ⟨θ,hθ,S⟩ := C.exists_sample c doubleSite hW hne
  exact ⟨θ,hθ,S,double_at_regular C c S⟩

end Arc.SATPort
