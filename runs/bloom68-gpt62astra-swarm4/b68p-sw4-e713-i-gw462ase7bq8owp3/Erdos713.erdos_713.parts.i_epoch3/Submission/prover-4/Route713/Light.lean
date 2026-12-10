import Submission.Route713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Fresh arcs from light ports

For a blacklist `W`, forbid both `W` and the vertices in `U` referring to a member of
`W`. Outside the exceptional set, each forbidden neighbor of `h` can be a common
neighbor of `h,w` for at most `M ^ 420` ports `w` adjacent to `z`.
-/

namespace Route713

open Finset SimpleGraph

private theorem light_budget_lt {M b : ℕ} (hM : 16 ≤ M) (hb : b ≤ M) :
    b + b * (1 + M ^ 8) * M ^ 420 < M ^ 440 := by
  have hpow {k : ℕ} (hk : k ≤ 429) : M ^ k ≤ M ^ 429 :=
    pow_le_pow_right' (a := M) (by omega) hk
  calc
    b + b * (1 + M ^ 8) * M ^ 420 ≤ M + M * (1 + M ^ 8) * M ^ 420 := by gcongr
    _ = M ^ 1 + M ^ 421 + M ^ 429 := by ring
    _ ≤ M ^ 429 + M ^ 429 + M ^ 429 :=
      Nat.add_le_add_right (Nat.add_le_add (hpow (by decide)) (hpow (by decide))) _
    _ = 3 * M ^ 429 := by omega
    _ ≤ M * M ^ 429 := Nat.mul_le_mul_right _ (by omega)
    _ = M ^ 430 := by rw [pow_succ M 429, mul_comm]
    _ < M ^ 440 := pow_lt_pow_right₀ (by omega) (by decide)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Avoid `W` at the port and `L` at every common neighbor of the hub and the port. -/
private theorem exists_near_avoiding {h z : V} {R W L : Finset V} {D : ℕ}
    (hz : z ∉ Rect.exceptional G h D) (hcard : W.card + L.card * D < (near G R z).card) :
    ∃ w ∈ near G R z, w ∉ W ∧ ∀ i, G.Adj h i → G.Adj w i → i ∉ L := by
  let I := G.neighborFinset h ∩ L
  let C (i : V) := G.neighborFinset z ∩ G.neighborFinset i
  have hC (i : V) (hi : i ∈ I) : (C i).card ≤ D := by
    apply le_of_not_gt
    intro hgt
    apply hz
    exact (Rect.mem_exceptional G).2 (.inr ⟨i, (mem_inter.mp hi).1,
      (Nat.cast_lt (α := ℝ)).2 (show D < Rect.codegree G z i from hgt)⟩)
  have hbad : (W ∪ I.biUnion C).card < (near G R z).card := calc
    _ ≤ W.card + (I.biUnion C).card := card_union_le ..
    _ ≤ W.card + I.card * D := Nat.add_le_add_left (card_biUnion_le_card_mul I C D hC) _
    _ ≤ W.card + L.card * D := Nat.add_le_add_left
      (Nat.mul_le_mul_right D (card_le_card inter_subset_right)) _
    _ < _ := hcard
  obtain ⟨w, hw, hfresh⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨w, hw, fun hwW => hfresh (mem_union_left _ hwW), ?_⟩
  intro i hhi hwi hiL
  apply hfresh
  refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨?_, hiL⟩, mem_inter.mpr ⟨?_, ?_⟩⟩)
  · exact (G.mem_neighborFinset h i).2 hhi
  · exact (G.mem_neighborFinset z w).2 ((mem_near G).1 hw).2
  · exact (G.mem_neighborFinset i w).2 hwi.symm

/-- Many light ports incident to a nonexceptional `z` give a lock avoiding each blacklist
of at most `b` vertices. Only one clean witness per port is required. -/
theorem arc_of_light {M b : ℕ} (hM : 16 ≤ M) (hb : b ≤ M) {U : Finset V} {ref : V → Finset V}
    (hload : ∀ v, (U.filter fun x => v ∈ ref x).card ≤ M ^ 8) {T : Lens V}
    (hsupp : Supports G U ref T) {h z : V} (_hhz : h ≠ z) {R : Finset V}
    (hports : R ⊆ ports G M h) (hclean : ∀ w ∈ R, (commonClean G U ref h w).Nonempty)
    (hz : z ∉ Rect.exceptional G h (M ^ 420 : ℕ)) (hnear : M ^ 440 ≤ (near G R z).card) :
    Arc G T b h z := by
  intro W hW
  let A (v : V) := U.filter fun x => v ∈ ref x
  let L := W ∪ W.biUnion A
  have hL : L.card ≤ b * (1 + M ^ 8) := calc
    _ ≤ W.card + (W.biUnion A).card := card_union_le ..
    _ ≤ W.card + W.card * M ^ 8 := Nat.add_le_add_left
      (card_biUnion_le_card_mul W A _ fun v _ => hload v) _
    _ = W.card * (1 + M ^ 8) := by rw [mul_add, mul_one]
    _ ≤ _ := Nat.mul_le_mul_right _ hW
  have hcard : W.card + L.card * M ^ 420 < (near G R z).card :=
    ((Nat.add_le_add hW (Nat.mul_le_mul_right _ hL)).trans_lt (light_budget_lt hM hb)).trans_le hnear
  obtain ⟨w, hw, hwW, hfresh⟩ := exists_near_avoiding G hz hcard
  obtain ⟨hwR, hzw⟩ := (mem_near G).1 hw
  obtain ⟨x, hx⟩ := hclean w hwR
  obtain ⟨hxU, hhx, hwx, _⟩ := (mem_commonClean G).1 hx
  obtain ⟨hhw, htwo, _⟩ := (mem_ports G).1 (hports hwR)
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (s := G.neighborFinset h ∩ G.neighborFinset w) htwo x
  obtain ⟨hhy, hwy⟩ : G.Adj h y ∧ G.Adj w y := by simpa only [mem_inter, mem_neighborFinset] using hy
  have hxL := hfresh x hhx hwx
  have hyL := hfresh y hhy hwy
  obtain ⟨E, hE, hsub⟩ := hsupp hhw hx hhy hwy hyx.symm
  refine ⟨w, hwW, hzw, E, hE, Disjoint.mono_left hsub ?_⟩
  rw [disjoint_insert_left, disjoint_insert_left, Finset.disjoint_left]
  refine ⟨fun hv => hxL (mem_union_left _ hv), fun hv => hyL (mem_union_left _ hv), ?_⟩
  intro v hv hvW
  exact hxL (mem_union_right _ (mem_biUnion.mpr ⟨v, hvW, mem_filter.mpr ⟨hxU, hv⟩⟩))

end Route713
