import Submission.E101.Additive.PacketObstruction
import Submission.E101.Additive.PacketRatio
import Submission.E101.Additive.SamplerTranscendental

/-! # Uniform crop threshold, nonuniform redraw precision

Choose the signal alphabet, density and side **before** the crop. Only the
open redraw neighborhood is allowed to depend on that finite crop. -/
noncomputable section
namespace E101.Terminal.Packet
open Pivot Pivot.Role Sampler Finset Filter Topology
open scoped Classical

/-- The calibrated terminal bound. `Named` is `Sampler.Names`: its size,
density, two physical laws, true rank-two pencils, and distinct assigned
pencils are on the physical data. On a sufficiently close simultaneous
redraw only marked collinearities and the independent role caps are used.
No numerical labels are prescribed on the redraw. -/
theorem terminal_bound {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {k : ℕ} (hk : 0 < k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : Role → Type*) [∀ r, Fintype (N r)] (T : Named N z k n),
      (∀ r, Function.Injective (source T r)) →
      ∀ᶠ Y in 𝓝 (source T), Realizes T Y → (∀ b, BankCap (Y (role b))) → False := by
  by_cases alg : IsIntegral ℚ z
  · obtain ⟨P,root,simple⟩ := simple_root alg
    obtain ⟨S,inK,zS,_,symm,kill⟩ := three_state_circuit z P root simple
    let a := zeroTrip zS
    let : Nonempty (Triple S) := ⟨a⟩
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Triple S))
    let e : Triple S ≃ Fin (r+1) := Fintype.equivFinOfCardEq hr
    let d := (minpoly ℚ z).natDegree
    obtain ⟨M,hM,sample⟩ := fixed_steps alg (column z e 1) (column z e 2) (column_field e inK 1)
      (column_field e inK 2) (K := boxCost k d) (by unfold boxCost restrictionCost; positivity)
    obtain ⟨L₀,hL₀,fam⟩ := sample (exception z e) (exception_ne hz h1 e)
    obtain ⟨L₁,_,finish⟩ := no_private_readouts (V := Vec) alg hM
    let L := max L₀ L₁
    have pos : 0 < L := hL₀.trans_le (le_max_left ..)
    refine ⟨cropSize k d L,?_⟩
    intro n large N inst T unique
    obtain ⟨s,u,g,_,⟨frame⟩,mass⟩ := normal_box hz alg hk L pos T.table T.pencils large
    let B₀ := powerBox z d L
    obtain ⟨F⟩ := fam L (le_max_left ..) (patch T.table B₀ s u g) (fun _ h => (mem_patch.mp h).1)
      (by rw [powerBox_card]; exact mass)
    apply family_obstruction hz h1 zS symm kill e T unique frame F a a
    intro A' B' C' ia ib cap law
    apply finish L (le_max_right ..) F (e a) (e a) A' B' C' ia ib _ law
    convert! cap using 1; ext; simp
  · let K := restrictionCost k
    refine ⟨cropSize k ((K^2)^3+1) 2,?_⟩
    intro n large N inst T
    exact False.elim ((transcendental_bound (mt isAlgebraic_iff_isIntegral.mp alg) hk T.table).not_ge large)

end E101.Terminal.Packet
