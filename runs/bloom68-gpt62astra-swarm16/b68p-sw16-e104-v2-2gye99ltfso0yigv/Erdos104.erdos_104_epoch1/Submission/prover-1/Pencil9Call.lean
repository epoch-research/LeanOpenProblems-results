import Submission.Pencil9Readings
import Submission.FFSlowQuota

/-! Strict receiver test for the existing physical witness at the actual pencil; not the terminal contradiction. -/

open Filter Erdos104 Erdos104.Pencil Erdos104.Gaussian Erdos104.StarSupport
open scoped Erdos104.Gaussian

variable {ι : Type*} (u : Ultrafilter ι)
local notation "U" => Germ (u : Filter ι) ℝ
variable {F : IntermediateField ℚ (Germ (u : Filter ι) ℝ)} (p : CommonLine F)

example (s : F × F) (H : ℕ) : FFPool.bounded p.C H (p.site s) ↔ FFEndpoint.within p.C H (p.site s) := Iff.rfl

/- Fixed ambient mark type; the support degree and counting constant may be chosen
   before selecting the finite center set or a tower ordinate. -/
open Classical in
/-- Typed call at the pencil, with a field of witnesses and a fixed ambient mark type. -/
theorem Pencil9Readings.exists_physical (H K c : ℕ) : ∃ D M : ℕ, ∀ (N : ℕ) (S T : Finset (p.K × p.K)) (E : Finset (F × F))
    (slot : F × F → Fin 3 → F × F) (j l : Fin 3),
    let a := fun e => p.site (slot e j); let b := fun e => p.site (slot e l)
    let pair := fun e => (a e, b e)
    S.card ≤ N → T.card ≤ N → N^2 ≤ K * E.card →
    (∀ w ∈ E.image pair, (E.filter fun e => pair e = w).card ≤ c) →
    (∀ e ∈ E, a e ∈ S ∧ b e ∈ T ∧ FFPool.bounded p.C H (a e) ∧ FFPool.bounded p.C H (b e) ∧
        IsSquare (FFEndpoint.delta (a e) (b e)) ∧ Transcendental ℚ (CommonLine.dsq (slot e j) (slot e l))) →
    ∃ s : Fin 4, ∃ f : MvPolynomial (Fin 2) U, f ≠ 0 ∧ f.totalDegree ≤ D ∧
        N^2 ≤ M * (E.filter fun e => let xy := Pencil9Readings.physical p (slot e j) (slot e l) s
          MvPolynomial.eval ![xy.1,xy.2] f = 0).card := by
  classical
  let : IsAlgClosed p.C := p.closedConstants
  obtain ⟨D,M,h⟩ := PhysicalWitness.physical_mark_witness (ι := F×F) p.functionField p.first p.second
    (algebraMap U (G U)) QuadraticAlgebra.omega Pencil9Readings.omega_ne_zero H K c
  refine ⟨D,M,?_⟩
  intro N S T E slot j l a b pair hS hT hmass hcap hgood
  exact h N S T E (fun e j => p.site (slot e j)) j l (fun s e => Pencil9Readings.physical p (slot e j) (slot e l) s)
    hS hT hmass (by
      intro w hw
      apply le_trans _ (hcap w (by simpa only [Finset.mem_image,pair,a,b] using hw))
      apply Finset.card_le_card
      intro e he
      simpa only [Finset.mem_filter,pair,a,b] using he) (fun e he => by
      obtain ⟨ha,hb,h₀,h₁,hs,hm⟩ := hgood e he
      exact ⟨ha,hb,h₀,h₁,hs,Pencil9Readings.old_ne_new p _ _ hm⟩)
    (fun e _ s => Pencil9Readings.observed_eq p _ _ s)

#print axioms Pencil9Readings.exists_physical
