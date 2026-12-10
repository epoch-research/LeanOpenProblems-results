import Submission.PortAPI
import Submission.LocalCores
import Submission.RankGrowth
import Submission.RankRoutes

/-! # Robust routes using the whole core

Set `t = N / q³`. With every core vertex allowed and every internal edge available,
all predecessors are candidates. Thus `m = 3*t + 1` predecessors suffice, and the
same choice bounds the number of growth rounds independently of `N`.
-/

namespace E184

private theorem plain_rank_bounds {N q : ℕ} (hq : 1000 ≤ q) (hN : q^100 ≤ N) :
    let h := N / q
    let m := 3 * (N / q^3) + 1
    4 ≤ h ∧ 8 * (m + 1) * N ≤ h * h ∧ N / (m + 1) + 6 ≤ q^3 := by
  let h := N / q
  let t := N / q^3
  let m := 3*t + 1
  change 4 ≤ h ∧ 8 * (m + 1) * N ≤ h * h ∧ N / (m + 1) + 6 ≤ q^3
  have hq0 : 0 < q := by omega
  have hcube : q^3 ≤ N := (Nat.pow_le_pow_right hq0 (by decide : 3 ≤ 100)).trans hN
  have ht : 0 < t := Nat.div_pos hcube (pow_pos hq0 3)
  have hscale : t * q^2 ≤ h := (Nat.le_div_iff_mul_le hq0).mpr (calc
    t * q^2 * q = t * q^3 := by ring
    _ ≤ N := Nat.div_mul_le_self ..)
  have hh : 4 ≤ h := calc
    4 ≤ q := by omega
    _ ≤ q^2 := Nat.le_self_pow (by decide) _
    _ ≤ t * q^2 := Nat.le_mul_of_pos_left _ ht
    _ ≤ h := hscale
  have hfloor : N < q^3 * (t + 1) := Nat.lt_mul_div_succ _ (pow_pos hq0 3)
  have hbudget : 8 * (m + 1) * N ≤ h * h := calc
    8 * (m + 1) * N ≤ (40*t) * (q^3 * (2*t)) := Nat.mul_le_mul
      (by dsimp only [m]; omega) (hfloor.le.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = 80 * (t^2 * q^3) := by ring
    _ ≤ q * (t^2 * q^3) := Nat.mul_le_mul_right _ (by omega)
    _ = (t * q^2) * (t * q^2) := by ring
    _ ≤ h * h := Nat.mul_le_mul hscale hscale
  let d := N / (m + 1)
  have hd : 2*d < q^3 := Nat.lt_of_mul_lt_mul_right (a := t + 1) (calc
    2*d * (t + 1) = d * (2 * (t + 1)) := by ring
    _ ≤ d * (m + 1) := Nat.mul_le_mul_left _ (by dsimp only [m]; omega)
    _ ≤ N := Nat.div_mul_le_self ..
    _ < q^3 * (t + 1) := hfloor)
  have hlength : 1000 ≤ q^3 := hq.trans (Nat.le_self_pow (by decide) _)
  exact ⟨hh, hbudget, show d + 6 ≤ q^3 by omega⟩

/-- Robust unrestricted-in-core routing at the parameters of `PortAPI`. -/
theorem plainRouter : PlainRouter := by
  classical
  intro v c bank q N hg hc htwo hexp hq hN
  let t := N / q^3
  let m := 3*t + 1
  let D := N / (m + 1) + 4
  let e := cut bank c c
  have hgraph : IsGraph c e := Local.graph_internal hg c
  have hexp' : Expand c e (N / q) := Local.expand_transfer hexp
    (fun _ hx _ hy he => Local.mem_internal.mpr ⟨he, hx, hy⟩)
  obtain ⟨hh, hbudget, hlen⟩ := plain_rank_bounds hq hN
  let C (x : ℕ) (hx : x ∈ c) : RankCert c e m D x := Classical.choice
    (rankCert_of_expand hh (show 1 ≤ m by dsimp only [m]; omega) (Finset.card_le_card hc)
      htwo hgraph hexp' hbudget hx)
  have routed : Routes c e c t (D + 2) := by
    apply routes_of_rankCert hgraph C Finset.Subset.rfl
    intro x hx y hy _
    rw [Finset.filter_true_of_mem (by
      intro z hz
      have hz' := (C x hx).inside y hy hz
      exact ⟨hz', (C x hx).nbr y hy z hz, ((C x hx).seed z hz').mp⟩)]
    exact (Nat.lt_succ_self (3*t)).trans_le ((C x hx).enough y hy)
  exact routed.mono (cut_subset ..) Finset.Subset.rfl le_rfl hlen

end E184
