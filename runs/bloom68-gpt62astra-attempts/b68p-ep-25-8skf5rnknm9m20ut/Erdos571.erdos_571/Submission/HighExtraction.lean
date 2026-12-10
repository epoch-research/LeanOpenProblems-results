import Submission.HECounting
import Submission.HEIncidence

/-! A reservoir from many ordered admissible paths with rich ends. -/
namespace E571
open SimpleGraph Finset Function HE

/-- Choose all anchors before pruning. Just one anchor's penultimate layer is
needed for the ordinary graph; richness to every anchor persists under pruning. -/
theorem highExtraction : HighExtraction := by
  classical
  intro h j M K B F hh hj _ _ _
  obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
  have hn : 0 < n := by omega
  -- `d^n ≤ C * |Y|` will hold for the common partners before pruning.
  let H := K^n
  let P := B*F
  let q := P*H+1
  let C := (P*q*K)*(2*q*K)^h
  let N := M*(1+H*C)
  let L := (n+1)*(M*(F*F)) + F*N
  refine ⟨L, 2*q*h, ?_⟩
  intro V _ _ G _ _col _proper d hD hd hdeg good hf he
  have hshort := hf n hn (by omega)
  obtain ⟨s, hdense⟩ := dense_table G good n F L d B hn hshort he
  let X := G.neighborFinset s
  let R (x y : V) := L < (fiber (admissible G good (n+1)) x y).card
  let t (y : V) := (X.filter fun x ↦ R x y).card
  have hX : X.card ≤ K*d := hdeg s
  have hLayer (v : V) : (layer G v n).card ≤ H*d^n := by
    simpa only [H, mul_pow] using card_layer G hdeg v n
  obtain ⟨S, _, hS, hthick⟩ := thick_columns (layer G s n) t P H K d (d^n) hd (hLayer s)
    (fun y _ ↦ (card_filter_le ..).trans hX) hdense
  have nonempty_of_mass {W : Finset V} {c : ℕ} (hw : d^n ≤ c*W.card) : W.Nonempty := by
    by_contra! hempty
    simp only [hempty, card_empty, Nat.mul_zero] at hw
    exact (pow_pos hd n).not_ge hw
  obtain ⟨U, hUX, hU, Y, _, hcommon, hrel⟩ := common_anchors R X S h q K d hd
    (nonempty_of_mass hS) hX hD hthick
  have hYsize : d^n ≤ C*Y.card := calc
    _ ≤ (P*q*K)*S.card := hS
    _ ≤ (P*q*K)*((2*q*K)^h * Y.card) := Nat.mul_le_mul_left _ hcommon
    _ = _ := (mul_assoc ..).symm
  let e : Fin h ≃ U := (Finset.equivFinOfCardEq hU).symm
  let x : Fin h ↪ V := e.toEmbedding.trans (Embedding.subtype _)
  have hx (i : Fin h) : x i ∈ U := (e i).property
  let i₀ : Fin h := ⟨0, hh⟩
  let Z := layer G (x i₀) n
  have hZsize : Z.card ≤ H*C*Y.card := calc
    _ ≤ H*d^n := hLayer _
    _ ≤ H*(C*Y.card) := Nat.mul_le_mul_left _ hYsize
    _ = _ := (mul_assoc ..).symm
  have hN (y : V) (hy : y ∈ Y) : N < (Z.filter (G.Adj y)).card := by
    have hr : L < (fiber (admissible G good (n+1)) (x i₀) y).card := hrel _ (hx i₀) _ hy
    have hb := penultimate_bound G good n F hn hshort (x i₀) y
    have hlt : F*N < F*(Z.filter (G.Adj y)).card :=
      lt_of_le_of_lt (Nat.le_add_left ..) (hr.trans_le hb)
    exact lt_of_not_ge fun hg ↦ hlt.not_ge (Nat.mul_le_mul_left _ hg)
  have surplus : M*(Y.card+Z.card) < ∑ y ∈ Y, (Z.filter (G.Adj y)).card := calc
    _ ≤ M*(Y.card+H*C*Y.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hZsize _)
    _ = Y.card*N := by dsimp only [N]; ring
    _ = ∑ _y ∈ Y, N := by simp
    _ < _ := sum_lt_sum_of_nonempty (nonempty_of_mass hYsize) hN
  obtain ⟨Y', hY', Z', _, hYn, hZn, hminY, hminZ⟩ := prune G.Adj M Y Z surplus
  refine ⟨{ s := s, x := x, adjx := fun i ↦ (G.mem_neighborFinset _ _).mp (hUX (hx i)),
            Y := Y', Z := Z', nonemptyY := hYn, nonemptyZ := hZn,
            minY := ?_, minZ := ?_, link := ?_ }⟩
  · intro y hy
    rw [filter_congr_decidable Z' (G.Adj y) (fun z ↦ Classical.propDecidable (G.Adj y z))]
    exact hminY y hy
  · intro z hz
    rw [filter_congr_decidable Y' (G.Adj z) (fun y ↦ Classical.propDecidable (G.Adj z y)),
      filter_congr (fun y _ ↦ G.adj_comm z y)]
    exact hminZ z hz
  · intro i y hy bad hbad
    exact avoiding_link G good hf (x i) y
      (lt_of_le_of_lt (Nat.le_add_right ..) (hrel _ (hx i) _ (hY' hy))) bad hbad

end E571
