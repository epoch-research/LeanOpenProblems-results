import Submission.BulkHub
import Submission.BulkRounds

/-! Integer scales for expanding blocks. For `r = 2^j`, use lengths `r^160`, layer depth
`r^40`, and spent-degree threshold `r^120`. Every block uses its own four rounds per
vertex, but the error allowance per vertex is uniform across blocks. -/
namespace EG.Bulk
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A uniform per-vertex error allowance for all blocks below the global scale. -/
theorem dyadic_block (j r : ℕ) (hrj : r = 2^j) (hr : 100 ≤ r)
    (W : Finset V) (E : ES V) (hon : On W E) (hn : W.card ≤ r^180)
    (ex : Expands W E (4*r^160)) :
    ∃ P ⊆ E, Pack P (4*W.card) ∧ (E \ P).card ≤ W.card*(81000*r^161) := by
  classical
  by_cases hw : 2 ≤ W.card
  · have hr0 : 0 < r := by omega
    have p40 : 0 < r^40 := Nat.pow_pos hr0
    have p120 : 0 < r^120 := Nat.pow_pos hr0
    have hp : r^40+1 ≤ 2*r^40 := by omega
    have hj : j ≤ r := hrj ▸ (Nat.lt_two_pow_self (n := j)).le
    have h20 : 100 ≤ r^20 := hr.trans (Nat.le_self_pow (by decide) _)
    have h160 : 2 ≤ r^160 := (by omega : 2 ≤ r).trans (Nat.le_self_pow (by decide) _)
    have h1 : 2*r^160 + 2*r^140 ≤ 4*r^160 := by
      have := Nat.pow_le_pow_right hr0 (show 140 ≤ 160 by decide); omega
    have h2 : 2*(2*r^140)*W.card ≤ (4*r^160)*(2*r^160) := calc
      _ ≤ 2*(2*r^140)*r^180 := Nat.mul_le_mul_left _ hn
      _ = 4*r^320 := by ring
      _ ≤ 8*r^320 := by omega
      _ = _ := by ring
    have h3 : W.card ≤ r^40*(2*r^140) := calc
      _ ≤ r^180 := hn
      _ ≤ 2*r^180 := by omega
      _ = _ := by ring
    have h4 : W.card ≤ r^40*r^140 := by convert hn using 1; ring
    have h5 : 100*r^120 + r^140 ≤ 2*r^140 := by
      have h : 100*r^120 ≤ r^140 := (Nat.mul_le_mul_right _ h20).trans_eq (by ring)
      omega
    have h6 : (W.card*W.card)*(r^40+1) < 2^(j*401) := calc
      _ ≤ (r^180*r^180)*(2*r^40) := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hp
      _ = 2*r^400 := by ring
      _ < r*r^400 := Nat.mul_lt_mul_of_pos_right (by omega : 2 < r) (Nat.pow_pos (n := 400) hr0)
      _ = r^401 := by ring
      _ = _ := by rw [hrj,Nat.pow_mul]
    obtain ⟨U,hUW,hU,route⟩ := expanding_hub ex hw h1 h2 h3 p40 (Nat.pow_pos hr0) h4 h5 h6
    have hUb : U.card ≤ 40100*r^161 := calc
      _ ≤ 100*r^120 * (j*401*r^40) := hU
      _ ≤ 100*r^120 * (r*401*r^40) := by gcongr
      _ = _ := by ring
    have h7 : 4*W.card*(2*r^20*(r^40+1))*2 ≤ (32*r^120)*r^120 := calc
      _ ≤ 4*r^180*(2*r^20*(2*r^40))*2 := by gcongr
      _ = _ := by ring
    have h8 : 32*r^120 + r^20*(r^40+1) + 2*r^120 < 100*r^120 := by
      have hh : r^20*(r^40+1) ≤ 2*r^120 := calc
        _ ≤ r^20*(2*r^40) := Nat.mul_le_mul_left _ hp
        _ = 2*r^60 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr0 (by decide))
      omega
    have h9 : W.card ≤ r^20*r^160 := by convert hn using 1; ring
    obtain ⟨P,hP,hpk,hrest⟩ := hub_pack hon (by omega) hUW route h160 h9 p120 h7 h8
    have h10 : 2*(r^160+U.card+32*r^120) ≤ 81000*r^161 := by
      have := Nat.pow_le_pow_right hr0 (show 120 ≤ 161 by decide)
      have := Nat.pow_le_pow_right hr0 (show 160 ≤ 161 by decide)
      omega
    exact ⟨P,hP,hpk,hrest.trans ((by ring : 2*W.card*(r^160+U.card+32*r^120) =
      W.card*(2*(r^160+U.card+32*r^120))).le.trans (Nat.mul_le_mul_left _ h10))⟩
  · have he0 : E = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro e he
      induction e using Sym2.ind with
      | h a b => exact On.ne_of_mem hon he ((Finset.card_le_one.mp (by omega : W.card ≤ 1))
          a (On.endpoints_mem hon he).1 b (On.endpoints_mem hon he).2))
    exact ⟨∅,empty_subset _,Pack.mono pack_empty (Nat.zero_le _),by simp [he0]⟩

end EG.Bulk
