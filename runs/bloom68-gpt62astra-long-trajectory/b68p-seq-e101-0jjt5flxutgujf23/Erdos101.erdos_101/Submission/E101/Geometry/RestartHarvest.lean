import Submission.E101.Geometry.RestartTops
import Submission.E101.Geometry.RankHarvest

/-! # The physical harvest and the wire bill on the same fourfold rows -/
namespace E101.Restart
noncomputable section
open Finset RankTree RankHarvest

variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {A : Finset R} {gap δ ε : ℝ}

/-- All physical conclusions concern one subset of the original rows. In
particular the arity bound counts the fourth port too, not just chart wires. -/
theorem GoodTop.paid_patch {T : Table D A gap} {j l m : ℕ} {H : Finset Addr}
    (good : GoodTop T δ ε j (l+2) H) (room : j+(m+2) ≤ l)
    (res : Resolution m (lower δ) (cap δ)) (tol : (rates m 1 gap).Admits (m+2) ε) :
    ∃ a, (top l a).cells = H ∧ ∃ Z ⊆ A,
      Patch (j+(m+2)) T.G (Node.quarter l a) (rates m 1 gap) 1 D.pos Z ∧
      ((D.witnessWires Z).card : ℝ) ≤ 64 * cap δ * (2:ℝ)^l := by
  obtain ⟨a, he, F, tree⟩ := harvest_of_top good.fits room good.part good.failure res T.speed tol
    T.cert (fun z _ => T.rank_le z)
  obtain ⟨hc, hf⟩ := rates_pos T.speed m
  obtain ⟨Z, sub, patch⟩ := separated_rows A D.pos D.pos_inj.injOn T.hits tree hc hf zero_lt_one
  exact ⟨a, he, Z, sub, patch, rankCrop_arity_of_top_mean T.G T.left T.right Z (good.extent a he)
    patch.loc (fun z _ => T.flag_le z) (he ▸ good.buffered.2)⟩

/-- Fix resolution, then tolerance, then one bottom. Only then request an
arbitrarily large quarter exponent `l`. No comparable-leaf count, local
fatness, extent, or wire bound is an input. -/
theorem exists_paid_patches (S : ℕ → Source gap δ) (T : ∀ i, Table (S i).D (S i).rows gap)
    (grow : ∀ i, i+2 ≤ (S i).numW) (hδ : 0 < δ) :
    ∃ m j : ℕ, ∀ K : ℕ, ∃ i ≥ K, ∃ l ≥ K, ∃ a, ∃ Z ⊆ (S i).rows,
      Patch (j+(m+2)) (T i).G (Node.quarter l a) (rates m 1 gap) 1 (S i).D.pos Z ∧
      (((S i).D.witnessWires Z).card : ℝ) ≤ 64 * cap δ * (2:ℝ)^l := by
  have hd : 0 < lower δ := by unfold lower; positivity
  obtain ⟨m, res⟩ := exists_resolution hd (show 1 ≤ cap δ from le_max_left ..)
  obtain ⟨hc, hf⟩ := rates_pos (T 0).speed m
  obtain ⟨ε, hε, tol⟩ := (rates m 1 gap).exists_tolerance hc hf (m+2)
  obtain ⟨j, fixed⟩ := exists_fixed_top S T grow hδ hε
  refine ⟨m, j, fun K => ?_⟩
  obtain ⟨i, hi, J, hJ, H, good⟩ := fixed (max K (j+(m+2)) + 2)
  obtain ⟨l, rfl⟩ : ∃ l, J = l+2 := Nat.exists_eq_add_of_le' (by omega)
  obtain ⟨a, _, Z, sub, patch, arity⟩ := good.paid_patch (by omega) res tol
  exact ⟨i, by omega, l, by omega, a, Z, sub, patch, arity⟩

end
end E101.Restart
