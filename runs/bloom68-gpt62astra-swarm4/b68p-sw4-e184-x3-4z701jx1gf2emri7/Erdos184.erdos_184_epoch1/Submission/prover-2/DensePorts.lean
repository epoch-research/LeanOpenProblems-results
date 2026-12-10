import Submission.Blueprint
import Submission.DenseCapacities

/-! # Finishing a sparse active graph on a fully covered core family

Full coverage removes the outside term in the porter's quotient-order bound.
The quotient then has so few vertices that using one piece per edge costs at
most the order of the original graph.
-/

namespace E184.Dense

set_option exponentiation.threshold 2048

private theorem card_edges_le_sq {v : Nodes} {e : Edges} (hg : IsGraph v e) :
    e.card ≤ v.card ^ 2 := by
  rw [pow_two]
  apply le_trans _ (Finset.card_image₂_le (fun x y : ℕ => s(x,y)) v v)
  apply Finset.card_le_card
  intro z
  induction z using Sym2.inductionOn with
  | _ x y => exact fun he => Finset.mem_image₂.mpr ⟨x, (hg he).1, y, (hg he).2.1, rfl⟩

/-- Each quotient vertex beyond the `k` cores is charged in units of at
least `b^984`, against a total charge of at most `2 * b^1040`. -/
private theorem quotient_order {b N M w k : ℕ} (hb : 4096 ≤ b) (hN : b ^ 1000 ≤ N)
    (hM : M ≤ b ^ 1040) (hk : k ≤ b ^ 3)
    (hcharge : (w - k) * (N / (b ^ 2) ^ 8) ≤ 2 * M) : w ≤ b ^ 57 := by
  have hb0 : 0 < b := (by decide : 0 < 4096).trans_le hb
  have hunit : b ^ 984 ≤ N / (b ^ 2) ^ 8 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.pow_pos hb0))).mpr
    calc
      b ^ 984 * (b ^ 2) ^ 8 = b ^ (984 + 2 * 8) := by rw [← pow_mul, ← pow_add]
      _ ≤ N := hN
  have hdiff : w - k ≤ 2 * b ^ 56 := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hb0 : 0 < b ^ 984)
    calc
      (w - k) * b ^ 984 ≤ (w - k) * (N / (b ^ 2) ^ 8) := Nat.mul_le_mul_left _ hunit
      _ ≤ 2 * M := hcharge
      _ ≤ 2 * b ^ 1040 := Nat.mul_le_mul_left _ hM
      _ = (2 * b ^ 56) * b ^ 984 := by rw [mul_assoc, ← pow_add]
  have hk' : k ≤ b ^ 56 := hk.trans (Nat.pow_le_pow_right hb0 (by decide))
  calc
    w ≤ 3 * b ^ 56 := by omega
    _ ≤ b * b ^ 56 := Nat.mul_le_mul_right _ ((by decide : 3 ≤ 4096).trans hb)
    _ = b ^ 57 := (pow_succ' b 56).symm

/-- Finish the active cross edges using the porter, retaining the lift's
pointwise bound on the internal bank edges spent. -/
theorem ports_finish (P : PorterSolver) (v : Nodes) (bank active : Edges) (cs : List Nodes) (b : ℕ) :
    IsGraph v bank → IsGraph v active → CoreFamily v bank (v.card / (b ^ 2)) cs →
    carriers cs = v → bank = inner bank cs → Disjoint active bank → inner active cs = ∅ →
    cs.length ≤ b ^ 3 → 4096 ≤ b → b ^ 1000 ≤ v.card → v.card ≤ b ^ 1001 →
    active.card ≤ b ^ 1040 → ∃ used ⊆ bank,
      (∀ z ∈ v, (nbrs v used z).card ≤ (v.card / (b ^ 2)) / 2) ∧
      HasParts (active ∪ used) ((1 + P.choose) * v.card) := by
  intro hbank hactive hfamily hcover hinner hdisj hcross hlen hb hlo _hhi hM
  have hb0 : 0 < b := (by decide : 0 < 4096).trans_le hb
  have hq : 1000 ≤ b ^ 2 := ((by decide : 1000 ≤ 4096).trans hb).trans (Nat.le_self_pow (by decide) b)
  have hsize : (b ^ 2) ^ 100 ≤ v.card := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hb0 (by decide : 2 * 100 ≤ 1000)).trans hlo
  have hmass : active.card * (b ^ 2) ^ 20 ≤ v.card ^ 2 := calc
    _ ≤ b ^ 1040 * (b ^ 2) ^ 20 := Nat.mul_le_mul_right _ hM
    _ = b ^ (1040 + 2 * 20) := by rw [← pow_mul, ← pow_add]
    _ ≤ b ^ (1000 * 2) := Nat.pow_le_pow_right hb0 (by decide)
    _ = (b ^ 1000) ^ 2 := pow_mul b 1000 2
    _ ≤ v.card ^ 2 := Nat.pow_le_pow_left hlo _
  have hout : v \ carriers cs = ∅ := by simp [hcover]
  obtain ⟨v', f, hf, _, _, hcharge, _, lift⟩ := P.choose_spec v bank active ∅ cs (b ^ 2)
    hbank hactive (by simp [IsGraph]) hfamily hinner hdisj (by simp [hout, cut]) hcross hq hsize hmass
  have hv' : v'.card ≤ b ^ 57 := quotient_order hb hlo hM hlen (by simpa [hout] using hcharge)
  have hfcard : f.card ≤ v.card := calc
    _ ≤ v'.card ^ 2 := card_edges_le_sq hf
    _ ≤ (b ^ 57) ^ 2 := Nat.pow_le_pow_left hv' _
    _ = b ^ (57 * 2) := (pow_mul b 57 2).symm
    _ ≤ b ^ 1000 := Nat.pow_le_pow_right hb0 (by decide)
    _ ≤ v.card := hlo
  simpa only [Finset.empty_union, hcover, add_mul, one_mul] using
    lift v.card (hasParts_mono hf.hasParts_card hfcard)

end E184.Dense
