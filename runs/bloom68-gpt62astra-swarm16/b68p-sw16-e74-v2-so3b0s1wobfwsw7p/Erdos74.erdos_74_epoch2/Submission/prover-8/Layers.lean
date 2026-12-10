import FormalConjecturesUtil

/-! # Gluing a padded exhaustion of bipartite shells -/
namespace E74

variable {V : Type*}

/-- Union of a finite sequence of center sets up to the current scale. -/
noncomputable def prefixCenters (T : ℕ → Finset V) (i : ℕ) : Finset V := by
  classical exact (Finset.range (i + 1)).biUnion T

theorem mem_prefixCenters_iff (T : ℕ → Finset V) {i : ℕ} {v : V} :
    v ∈ prefixCenters T i ↔ ∃ j ≤ i, v ∈ T j := by
  classical simp [prefixCenters]

theorem prefixCenters_card (T : ℕ → Finset V) (hT : ∀ j, (T j).card ≤ 2*j) (i : ℕ) :
    (prefixCenters T i).card ≤ 2*(i+1)^2 := by
  classical
  calc
    (prefixCenters T i).card ≤ ∑ j ∈ Finset.range (i+1), (T j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (i+1), 2*i := Finset.sum_le_sum fun j hj => (hT j).trans <|
      Nat.mul_le_mul_left _ (by simpa [Nat.lt_succ_iff] using hj)
    _ ≤ 2*(i+1)^2 := by simp; nlinarith [Nat.zero_le i]

theorem subset_prefixCenters (T : ℕ → Finset V) {j i : ℕ} (hji : j ≤ i) :
    T j ⊆ prefixCenters T i := fun _ hv => (mem_prefixCenters_iff T).mpr ⟨j, hji, hv⟩

theorem prefixCenters_mono (T : ℕ → Finset V) : Monotone (prefixCenters T) := by
  intro i j hij v hv
  obtain ⟨k, hk, hv⟩ := (mem_prefixCenters_iff T).mp hv
  exact subset_prefixCenters T (hk.trans hij) hv

/-- In a padded exhaustion adjacent vertices lie in the same or neighboring layers.  Using
one bit for the parity of the layer and one bit for its bipartition thus suffices. -/
theorem layerPalette (G : SimpleGraph V) (U : ℕ → Set V)
    (pad : ∀ ⦃i : ℕ⦄ ⦃x y : V⦄, x ∈ U i → G.Adj x y → y ∈ U (i+1))
    (empty : U 0 = ∅)
    (shell : ∀ i : ℕ, ∃ c : V → Bool,
      ∀ ⦃x y : V⦄, x ∈ U (i+1) \ U i → y ∈ U (i+1) \ U i → G.Adj x y → c x ≠ c y)
    (d : V → Bool)
    (out : ∀ ⦃x y : V⦄, (∀ i, x ∉ U i) → (∀ i, y ∉ U i) → G.Adj x y → d x ≠ d y) :
    G.Colorable 4 := by
  classical
  choose c hc using shell
  let P (v : V) := ∃ i, v ∈ U i
  let rank (v : V) := if h : P v then Nat.find h else 0
  have hmem {v : V} (h : P v) : v ∈ U (rank v) := by simp [rank, h, Nat.find_spec h]
  have hle {v : V} {i : ℕ} (hi : v ∈ U i) : rank v ≤ i := by
    have h : P v := ⟨i, hi⟩
    simpa only [rank, dif_pos h] using Nat.find_min' h hi
  let side (v : V) : Bool := if P v then c (rank v - 1) v else d v
  let col (v : V) : Fin 2 × Bool := (⟨rank v % 2, Nat.mod_lt _ (by decide)⟩, side v)
  have valid {x y : V} (hxy : G.Adj x y) (heq : col x = col y) : False := by
    have hpr : rank x % 2 = rank y % 2 := congrArg (fun p : Fin 2 × Bool => p.1.val) heq
    have hs : side x = side y := congrArg Prod.snd heq
    by_cases hx : P x
    · have hxy' := pad (hmem hx) hxy
      have hy : P y := ⟨_, hxy'⟩
      have h1 := hle hxy'
      have h2 := hle (pad (hmem hy) hxy.symm)
      have hr : rank x = rank y := by omega
      have hpos : rank x ≠ 0 := by
        intro hz
        simpa [hz, empty] using hmem hx
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      change rank x = i + 1 at hi
      have hyy : rank y = i + 1 := hr ▸ hi
      have hxs : x ∈ U (i+1) \ U i := ⟨hi ▸ hmem hx, fun h => by have := hle h; omega⟩
      have hys : y ∈ U (i+1) \ U i := ⟨hyy ▸ hmem hy, fun h => by have := hle h; omega⟩
      apply hc i hxs hys hxy
      simpa only [side, if_pos hx, if_pos hy, hi, hyy, Nat.add_sub_cancel] using hs
    · have hy : ¬ P y := fun h => hx ⟨_, pad (hmem h) hxy.symm⟩
      apply out (fun i hi => hx ⟨i,hi⟩) (fun i hi => hy ⟨i,hi⟩) hxy
      simpa only [side, if_neg hx, if_neg hy] using hs
  simpa using (SimpleGraph.Coloring.mk col (@valid)).colorable

end E74
