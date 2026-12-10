import Submission.Route713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Heavy witness lists permit clean one-sided ports without exceptional columns. -/
open Finset SimpleGraph
namespace Route713
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem arc_of_heavy {M b : ℕ} (hM : 16 ≤ M) (hb : b ≤ M) {U : Finset V} {ref : V → Finset V}
    (hload : ∀ v, (U.filter fun x => v ∈ ref x).card ≤ M ^ 8) {T : Lens V}
    (hsupp : Supports G U ref T) {h z : V} {R : Finset V}
    (hports : R ⊆ ports G M h)
    (hmany : ∀ w ∈ R, M ^ 12 ≤ (commonClean G U ref h w).card)
    (hnear : M^2 ≤ (near G R z).card) : Arc G T b h z := by
  classical
  intro W hW
  have hM2 : 2 ≤ M := by omega
  have hMp : 0 < M := by omega
  have hbig : M < M ^ 2 := by nlinarith
  obtain ⟨w,hw,hwW⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := W) (t := near G R z)
    (lt_of_le_of_lt (hW.trans hb) (hbig.trans_le hnear))
  obtain ⟨hwR,hzw⟩ := (mem_near G).mp hw
  have hHW := ((mem_ports G).mp (hports hwR)).1
  let bad := W ∪ W.biUnion (fun v => U.filter (fun x => v ∈ ref x))
  have hbad : bad.card ≤ M + M ^ 9 := calc
    _ ≤ W.card + ∑ v ∈ W, (U.filter (fun x => v ∈ ref x)).card :=
      (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)
    _ ≤ M + W.card * M ^ 8 := by gcongr; exact hW.trans hb; exact sum_le_card_nsmul _ _ _ fun i _ => hload i
    _ ≤ M + M ^ 9 := by rw [pow_succ' M 8]; gcongr; exact hW.trans hb
  have h9 : M ≤ M^9 := by simpa only [pow_one] using Nat.pow_le_pow_right hMp (show 1 ≤ 9 by decide)
  have h9p : 0 < M^9 := pow_pos hMp _
  have hbig' : M + M^9 + 1 < M^12 := calc
    M + M^9 + 1 < 4 * M^9 := by omega
    _ ≤ M^3 * M^9 := Nat.mul_le_mul_right _ (le_trans (by omega : 4 ≤ M) (by simpa using Nat.pow_le_pow_right hMp (show 1 ≤ 3 by decide)))
    _ = _ := by rw [← pow_add]
  let C := commonClean G U ref h w
  obtain ⟨x,hx,hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:=bad) (t:=C)
    (lt_of_le_of_lt hbad (by have := hmany w hwR; dsimp [C]; omega))
  have hxb : (insert x bad).card ≤ M + M^9 + 1 := (card_insert_le ..).trans (by omega)
  obtain ⟨y,hy,hyB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:=insert x bad) (t:=C)
    (lt_of_le_of_lt hxb (hbig'.trans_le (hmany w hwR)))
  obtain ⟨-,hhy,hwy,-,-⟩ := (mem_commonClean G).mp hy
  have hxy : x ≠ y := by rintro rfl; exact hyB (mem_insert_self ..)
  obtain ⟨E,hE,hsub⟩ := hsupp hHW hx hhy hwy hxy
  refine ⟨w,hwW,hzw,E,hE, Finset.disjoint_left.mpr ?_⟩
  intro i hi hiW
  rcases mem_insert.mp (hsub hi) with rfl | h'
  · exact hxB (mem_union_left _ hiW)
  rcases mem_insert.mp h' with rfl | hi'
  · exact hyB (mem_insert_of_mem (mem_union_left _ hiW))
  · exact hxB (mem_union_right _ (mem_biUnion.mpr ⟨i,hiW,
      mem_filter.mpr ⟨((mem_commonClean G).mp hx).1,hi'⟩⟩))

end Route713
