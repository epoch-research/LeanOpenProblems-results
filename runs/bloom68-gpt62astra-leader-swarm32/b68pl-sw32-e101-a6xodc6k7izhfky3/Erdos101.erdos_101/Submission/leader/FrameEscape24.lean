import Submission.SceneData14
import Submission.RegisterBranches24
import Submission.EscapeFinish24

/-! The f18 slot-first escape predicate on a retained f456 frame. The finite
real drawing is on the register's copy; the shear acts only on `G.L × G.L`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Erdos101.FrameEscape24
open Filter SceneData14 CurveData24

abbrev site (D : Family) (i : ℕ) (a : (D.scene i).A) : ℂ × ℂ :=
  let B := D.scene i
  ((B.static a 0 : ℂ), (B.static a 1 : ℂ))

abbrev RowID (D : Family) := (U : Filter ℕ).Product (fun i => (D.scene i).R)

/-- Use the original static germs and the very same `κ` as the register branches. -/
abbrev shearedCenter (D : Family) (G : Register U D.s 4) (c : G.L)
    (e : Events D.scene) : G.L × G.L :=
  let z := G.center24 (site D) (fun i => (D.scene i).pin) e
  (z.1 - c * z.2, z.2)

private theorem site_injective (D : Family) (i : ℕ) : Function.Injective (site D i) := by
  intro a b h
  apply (D.scene i).static.injective
  apply PiLp.ext
  intro j
  fin_cases j
  · exact Complex.ofReal_injective (congrArg Prod.fst h)
  · exact Complex.ofReal_injective (congrArg Prod.snd h)

/-- `keep` need only satisfy the retained density bound. Its containment in
`univ` is automatic, and positivity of the very same `K'` follows from density
and `D.large`. One retained event avoids the single bad-list assignment at all
three slots. There is no restriction on the quotient-row labeling or on `c`. -/
theorem escapable (D : Family) (G : Register U D.s 4)
    (keep : ∀ i, Finset (D.scene i).E) {K' : ℕ}
    (hd : ∀ᶠ i in U, (Fintype.card (D.scene i).Sites)^2 ≤ K' * (keep i).card)
    (c : G.L) {Lab : Type*} (label : RowID D → Lab) :
    ∀ (d : ℕ) (bad : Lab → Finset (G.L × G.L)), (∀ l, (bad l).card ≤ d) →
      ∃ e : Events D.scene, (∀ᶠ i in U, e i ∈ keep i) ∧
        ∀ j : Fin 3, shearedCenter D G c e ∉ bad (label (slot D.scene j e : RowID D)) := by
  have hK : 0 < K' := by
    obtain ⟨i, hi, h⟩ := ((D.large 1).and hd).exists
    exact Nat.pos_of_mul_pos_right ((pow_pos hi 2).trans_le h)
  let H := VisitMask24.points U G.κ (site D) (Eventually.of_forall (site_injective D))
  exact RealPatch24.from_panel (S := Fin 3) (C := 1) H
    (fun i => (D.scene i).pin) (fun j i => (D.scene i).row j)
    (fun _ => Finset.univ) keep (fun i => (D.scene i).coords G.copy) (fun i => (D.scene i).pkt)
    hK (by decide) (fun i => Fintype.card (D.scene i).Sites) D.large
    (Eventually.of_forall fun i => by simp)
    (hd.mono fun i h => ⟨Finset.subset_univ (keep i), h⟩)
    (Eventually.of_forall fun i => (D.scene i).real_packet G.copy Finset.univ)
    (Eventually.of_forall fun i j => (D.scene i).real_static_pair Finset.univ j)
    (fun z : G.L × G.L => (z.1 - c * z.2, z.2)) (RealPatch24.shear_constant_inj c) label

/-- Full frames need no input density proof. -/
theorem escapable_full (D : Family) (G : Register U D.s 4) (c : G.L)
    {Lab : Type*} (label : RowID D → Lab) :
    ∀ (d : ℕ) (bad : Lab → Finset (G.L × G.L)), (∀ l, (bad l).card ≤ d) →
      ∃ e : Events D.scene, (∀ᶠ i in U, e i ∈ (Finset.univ : Finset (D.scene i).E)) ∧
        ∀ j : Fin 3, shearedCenter D G c e ∉ bad (label (slot D.scene j e : RowID D)) :=
  escapable D G (fun _ => Finset.univ) (K' := D.K)
    (Eventually.of_forall fun i => by simpa only [Finset.card_univ] using D.hot i) c label

/-- Optional OLD-to-NEW permutation for the *given* visiting pair. Thus the
key in new slot `j` reads old slot `ρ.symm j`. Density, center and labels are
unchanged. The `hkeep` binder is the one provided by the register dichotomy. -/
theorem escapable_first_two (D : Family) (G : Register U D.s 4)
    (keep : ∀ i, Finset (D.scene i).E) {K' : ℕ}
    (hkeep : ∀ᶠ i in U, keep i ⊆ Finset.univ ∧
      (Fintype.card (D.scene i).Sites)^2 ≤ K' * (keep i).card)
    (c : G.L) {Lab : Type*} (label : RowID D → Lab) (u v : Fin 3) (huv : u ≠ v) :
    ∃ ρ : Equiv.Perm (Fin 3), ρ u = 0 ∧ ρ v = 1 ∧
      ∀ (d : ℕ) (bad : Lab → Finset (G.L × G.L)), (∀ l, (bad l).card ≤ d) →
        ∃ e : Events D.scene, (∀ᶠ i in U, e i ∈ keep i) ∧
          ∀ j : Fin 3, shearedCenter D G c e ∉ bad (label (slot D.scene (ρ.symm j) e : RowID D)) := by
  obtain ⟨σ, h0, h1⟩ := RealPatch24.pair_permutation u v huv
  refine ⟨σ.symm, ?_, ?_, ?_⟩
  · rw [← h0, Equiv.symm_apply_apply]
  · rw [← h1, Equiv.symm_apply_apply]
  · intro d bad hb
    obtain ⟨e, he, avoid⟩ := escapable D G keep (hkeep.mono fun _ h => h.2) c label d bad hb
    exact ⟨e, he, fun j => avoid (σ j)⟩

end Erdos101.FrameEscape24
