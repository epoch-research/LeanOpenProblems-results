import Submission.Proof.PhysicalSeedFraction
import Submission.Proof.HeightCalibrate

/-! The purchased coordinates, including their labels, in one surviving
unit-bar gauge. The designated site and its first nominated pin have literal
constant charts; seed projection equations will be imposed even if that pin
was purchased. All other bars still refer to the original nominations. -/
namespace Audit104.PhysicalSeed
noncomputable section
open Finset HeightCalibrate Physical Reading MatchedSlice SeedAmplify
open scoped Classical

abbrev arity (S : Finset ℂ) := Fintype.card (S × Bool)
def labels (S : Finset ℂ) := (Fintype.equivFin (S × Bool)).symm
@[simp] theorem arity_eq (S : Finset ℂ) : arity S = 2*S.card := by simp [arity,Nat.mul_comm]

def scalars (S : Finset ℂ) (g : ℂ ≃ᵢ ℂ) (i : Fin (arity S)) := xy (g (labels S i).1) (labels S i).2

theorem purchased (S : Finset ℂ) (g : ℂ ≃ᵢ ℂ) {p : ℂ} (h : p ∈ S) : Computes (scalars S g) 1 (g p) := by
  intro a; exact ⟨.var ((labels S).symm (⟨p,h⟩,a)),le_rfl,trivial,by simp [Expr.value,scalars]⟩

def pinCost (l : ℕ) := format MateGate.menu ^ l
def coordCost (l : ℕ) := siteFactor * pinCost l

theorem pinCost_pos (l : ℕ) : 1 ≤ pinCost l := one_le_pow₀ (show 1 ≤ format MateGate.menu from Nat.le_add_right ..)
theorem pinCost_le (l : ℕ) : pinCost l ≤ coordCost l := Nat.le_mul_of_pos_left _ (by unfold siteFactor; omega)
theorem coordCost_pos (l : ℕ) : 1 ≤ coordCost l := (pinCost_pos l).trans (pinCost_le l)

theorem marks_eq {U : MesoPack.Table} (A : Slotted U) (e : U.sites) (i : Fin 3) : marks A.slots e i = U.w e i := by
  fin_cases i <;> rfl

variable {U : MesoPack.Table} (A : Slotted U)
abbrev anchor (o : U.sites) := marks A.slots o 0

def pose (o : U.sites) : ℂ ≃ᵢ ℂ := barGauge o (anchor A o)
  ((dist_comm ..).trans (U.incident _ o.property 0))
@[simp] theorem pose_zero (o : U.sites) : pose A o o = 0 := gauge_origin _
@[simp] theorem pose_one (o : U.sites) : pose A o (anchor A o) = 1 := gauge_unit _

/-- Unused entries of a `Reading` must still be total. They have no role in
any distance, gate, or seed condition. -/
def placedPin (C : Finset U.sites) (o : U.sites) (p : ℂ) := if p ∈ used A.slots C then pose A o p else 0
def placedSite (C : Finset U.sites) (o e : U.sites) := if e ∈ C then pose A o e else 0

def oneCart (b : ℕ) : Cartesian b := fun a => .poly (if a then 0 else 1)

theorem oneCart_spec {b : ℕ} (s : Fin b → ℝ) (B : ℕ) : FitsCart (oneCart b) s 1 ∧ ∀ a, Bounded (oneCart b a) B := by
  constructor
  · intro a; cases a <;> simp [oneCart,Fraction.poly,Fraction.regular,Fraction.atSeed,Fraction.value,xy]
  · intro a; cases a <;> simp [Bounded,oneCart,Fraction.poly]

structure Programs (C : Finset U.sites) (o : U.sites) (S : Finset ℂ) (B : ℕ) where
  origin : o ∈ C
  survive : S ⊆ used A.slots C
  pin : ℂ → Cartesian (arity S)
  site : U.sites → Cartesian (arity S)
  pin_fit : ∀ p, FitsCart (pin p) (scalars S (pose A o)) (placedPin A C o p)
  site_fit : ∀ e, FitsCart (site e) (scalars S (pose A o)) (placedSite A C o e)
  pin_deg : ∀ p a, Bounded (pin p a) B
  site_deg : ∀ e a, Bounded (site e a) B
  fixedPin : pin (anchor A o) = oneCart _
  fixedSite : site o = zeroCart _

/-- Only the original `Built` trees are taken across the change of pose. In
particular the output's scalar coordinates are those of the *new* placement.
No field, exceptional test in the new frame, or fitted readout is an input. -/
theorem programs {C : Finset U.sites} {o : U.sites} (ho : o ∈ C) {S : Finset ℂ} (hs : S ⊆ used A.slots C)
    {T : MesoPack.Table} {l : ℕ} (built : ∀ p ∈ used A.slots C, Built MateGate.menu T S l p) :
    Nonempty (Programs A C o S (coordCost l)) := by
  let g := pose A o; let s := scalars S g; let B := coordCost l
  have pc (p : ℂ) (hp : p ∈ used A.slots C) : Computes s (pinCost l) (g p) :=
    compile_isometry (built p hp) _ _ (fun _ hz => purchased _ _ hz)
  have sc (e : U.sites) (he : e ∈ C) : Computes s B (g e) := by
    let c (i : Fin 3) := g (marks A.slots e i)
    apply compile_site (c := c) (g.injective.comp (marks_inj A.slots e)) _ (fun i => pc _ (marks_used he i)) (pinCost_pos l)
    intro i; change dist (g _) (g _) = _; rw [g.dist_eq,marks_eq,dist_comm]; exact U.incident _ e.property i
  have pins (p : ℂ) : ∃ c : Cartesian (arity S), FitsCart c s (placedPin A C o p) ∧
      (∀ a, Bounded (c a) B) ∧ (p = anchor A o → c = oneCart _) := by
    by_cases eq : p = anchor A o
    · subst p; rw [placedPin,if_pos (marks_used ho 0),pose_one]; exact ⟨_,(oneCart_spec s B).1,(oneCart_spec s B).2,fun _ => rfl⟩
    · by_cases hp : p ∈ used A.slots C
      · obtain ⟨c,fit,bd⟩ := cartesian_of_computes (pc p hp)
        exact ⟨c,by simpa only [placedPin,if_pos hp] using fit,fun a => ⟨(bd a).1.trans (pinCost_le l),(bd a).2.trans (pinCost_le l)⟩,fun h => (eq h).elim⟩
      · rw [placedPin,if_neg hp]; exact ⟨_,(zeroCart_spec s B).1,(zeroCart_spec s B).2,fun h => (eq h).elim⟩
  have sites (e : U.sites) : ∃ c : Cartesian (arity S), FitsCart c s (placedSite A C o e) ∧
      (∀ a, Bounded (c a) B) ∧ (e=o → c=zeroCart _) := by
    by_cases eq : e=o
    · subst e; rw [placedSite,if_pos ho,pose_zero]; exact ⟨_,(zeroCart_spec s B).1,(zeroCart_spec s B).2,fun _ => rfl⟩
    · by_cases he : e ∈ C
      · obtain ⟨c,fit,bd⟩ := cartesian_of_computes (sc e he)
        exact ⟨c,by simpa only [placedSite,if_pos he] using fit,bd,fun h => (eq h).elim⟩
      · rw [placedSite,if_neg he]; exact ⟨_,(zeroCart_spec s B).1,(zeroCart_spec s B).2,fun _ => rfl⟩
  choose p pf pb pa using pins; choose e ef eb ea using sites
  exact ⟨⟨ho,hs,p,e,pf,ef,pb,eb,pa _ rfl,ea _ rfl⟩⟩

end
end Audit104.PhysicalSeed
