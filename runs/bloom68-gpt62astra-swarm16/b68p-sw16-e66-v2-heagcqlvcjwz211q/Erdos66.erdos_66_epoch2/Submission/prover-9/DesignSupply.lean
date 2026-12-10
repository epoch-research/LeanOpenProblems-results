import Submission.DesignHash
import Submission.LayerFlat

/-! # Small-entropy, near-flat, almost simple digit families on prime progressions -/
namespace Erdos66.Design
open Filter PrimeCell

/-- The uncolored mean for the chosen progression and deterministic tag. -/
theorem unmarked (R L : ℕ) (hR : 0<R) (hL : 0<L) (w : LabelSetup.Word (R^4))
    (p : ℕ) [Fact p.Prime] (hp : 2*L^2≤p) (hw : LabelSetup.AtPrime (R^4) p w.σ) :
    Flat (T:=R^4) (L:=L) (p:=p) (6*(R:ℝ)^3) := by
  let T := R^4
  have hT : 0<T := pow_pos hR _
  have hk (i : Fin (T*L^2*L^2)) : i.val%T<T+1 := (Nat.mod_lt _ hT).trans (Nat.lt_succ_self _)
  let Z : PrimeCell.Layer p Unit (T*L^2*L^2) := ⟨dat T (L^2) p L, fun _ ↦ (),
      fun i ↦ hw.ne_zero _ (hk i), fun i j ↦ hw.add_ne_zero _ (hk i) _ (hk j)⟩
  intro h n c hn
  have hF := LayerFlat.untrim_flat Z hT hL hp (LabelSetup.a T p) w.σ (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hw.char_ne_two (fun i hi ↦ hw.ne_zero i (by omega))
    (fun i hi j hj ↦ hw.add_ne_zero i (by omega) j (by omega))
    (fun i _ j _ i' _ j' _ ↦ LabelSetup.a_sum_eq i j i' j') hw.chi (by positivity : 0 ≤ 6*(R:ℝ)^3)
    (fun s _ ↦ word_bound hR w s) h n c hn
  have eq (r s) (o : Fin 2) : Erdos66.Layer.count p (Z.untrim r) (Z.untrim s) n c o =
      (allPairs (dat T (L^2) p L r) (dat T (L^2) p L s) n c o).card :=
    Z.asFamily_rawCount (by positivity) r s n c o
  simpa only [eq] using hF

/-- For every requested error level, one fixed tag length and a reduced
prime class supply arbitrarily large good local layers, with all transfer
estimates uniform in the target and all tag-palette overhead absorbed. -/
theorem apSupply : ∀ ε : ℝ, 0<ε → ∃ q : ℕ, ∃ a : ZMod q, ∃ t : ℕ, q≠0 ∧ IsUnit a ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → (p:ZMod q)=a →
      ∃ D : Erdos66.Layer.Family, D.p=p ∧ D.t=t ∧ D.Good ε ε ∧
        (D.t:ℝ)*(1+Real.log D.K) ≤ ε*Real.log p :=
  supply_of_local (2*AuxCalibrate.gapLoss+1) unmarked hash

end Erdos66.Design
