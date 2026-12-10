import Submission.HNTop.Cutoff
import Submission.HNTop.Sectors
import Submission.Arc.NoQuint

/-! # From the two projective sectors to the finite list obstruction

The inequalities in `Cutoff` concern *projective directions*. The labels here
are the ordinary ambient closure labels at *physical points*. We match those
points explicitly, then sample both copies at one angle and pull all of their
labels back along a single permutation of `Fin 5`.
-/

namespace HNTop.Cutoff
open Set Sectors

private theorem phase_nat_mul (n : ℕ) (x : ℝ) : Arc.phase (n*x) = Arc.phase x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, add_mul, Arc.phase_add, ih, pow_succ]

/-- Physical position of a rotated ring site, with no antipodal identification. -/
theorem ring_position (z : ℂ) (θ : ℝ) (t : Fin 2) (s : Fin 3) (j : Fin 6) :
    Arc.position z (SAT.eta^(t.val+1) * SAT.embed (SAT.ring s j)) θ =
      z + Triangle.dir (angle θ t s j) := by
  change z + Arc.phase θ * _ = z + Arc.phase (angle θ t s j)
  rw [SAT.ring_orientation, angle, Arc.phase_add, Arc.phase_add, phase_nat_mul, phase_nat_mul,
    show Arc.phase (Real.pi/3) = SAT.sixty from SAT.sixty_eq_exp.symm,
    show Arc.phase SAT.hAngle = SAT.eta from SAT.eta_eq_exp.symm]

/-- This is a statement about the full point palette, not the open trace on a circle. -/
theorem doubleLabels_ring (C : Arc.FiveColoring) (z : ℂ) (θ : ℝ)
    (t : Fin 2) (s : Fin 3) (j : Fin 6) (i : Fin 5) :
    Arc.SATPort.doubleLabels C z θ t (SAT.ring s j) i ↔ i ∈ OnRing C.O z (angle θ t s j) := by
  change Arc.position z _ θ ∈ closure (C.O i) ↔ z + Triangle.dir _ ∈ closure (C.O i)
  rw [ring_position]

/-- After naming the short pair `0,1`, the long pair `2,3`, and the missing
central label `4`, the positive clauses of `SectorPair` give exactly `SAT.Pattern`. -/
theorem sector_obstruction (C : Arc.FiveColoring) {z : ℂ} {l L : ℝ} (hL : L ≤ Real.pi/2)
    (σ : Equiv.Perm (Fin 5)) (D : SectorPair C.O z (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) l L) : False := by
  obtain ⟨m, ε, hε, window⟩ := exists_window l L hL
  obtain ⟨θ,hθ,_,covers,edges,glue⟩ := Arc.SATPort.exists_double C z isOpen_Ioo
    (nonempty_Ioo.mpr (lt_add_of_pos_right l hε))
  let R : Fin 2 → SAT.Labels := fun t p i ↦ Arc.SATPort.doubleLabels C z θ t p (σ i)
  apply SAT.double_obstruction m R
  · intro t p hp; obtain ⟨i,hi⟩ := covers t p hp
    exact ⟨σ.symm i, by simpa only [R, Equiv.apply_symm_apply] using hi⟩
  · intro t p hp q hq hpq i; exact edges t p hp q hq hpq (σ i)
  · intro s j i; exact glue s j (σ i)
  · intro t s j
    simp only [R, doubleLabels_ring]
    obtain ⟨inside,outside⟩ := window θ hθ t s j
    by_cases hin : slot t s j < m.val
    · rw [show SAT.firstColor m t s j = 0 from if_pos hin]
      exact (D.inside _ (inside hin)).imp_right pair_subset_iff.mp
    · rw [show SAT.firstColor m t s j = 2 from if_neg hin]
      exact (D.outside _ (outside (le_of_not_gt hin))).imp_right pair_subset_iff.mp

/-- The actual four-link supplies the permutation: append its inactive color to
an injectively ordered list of its four active colors. -/
theorem fourLink_sector_obstruction (C : Arc.FiveColoring) {z : ℂ} {v : Fin 4 → Fin 5} {e : Fin 5}
    (H : FourLink C.O z v e) (w : Fin 4 → Fin 4) (hw : Function.Injective w)
    {l L : ℝ} (hL : L ≤ Real.pi/2)
    (D : SectorPair C.O z (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) e l L) : False := by
  have he : e ∉ range (v ∘ w) := by
    rintro ⟨k,hk⟩; exact H.inactive (hk ▸ H.active (w k))
  let f : Fin 5 → Fin 5 := Fin.snoc (v ∘ w) e
  have hf : Function.Injective f := Fin.snoc_injective_of_injective (H.injective.comp hw) he
  let σ := Equiv.ofBijective f hf.bijective_of_finite
  apply sector_obstruction C hL σ
  exact D

end HNTop.Cutoff
