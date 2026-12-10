import Submission.P15Fault

/-! # Shell colouring on finite graphs
A nested sequence of bounded-radius neighborhoods of the defect endpoints
stratifies a finite graph. Each layer is bipartite, and edges span at most one layer.
-/
open SimpleGraph

namespace E74
variable {V : Type*}

/-- A bound for the number of centers up through scale `i`. -/
def clusterCap (i : ℕ) : ℕ := (i+1) * (2*i) + i

/-- The ambient ball about a finite center set in the walk metric. -/
def envelope (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {v | ∃ z ∈ S, ∃ p : G.Walk v z, p.length ≤ r}

/-- For finite vertex types the layers may eventually include *all* remaining vertices as centers.
This harmless augmentation gives every vertex a well-defined rank. -/
theorem finiteShell [Fintype V] (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hE : ∀ i, (E i).card ≤ i)
    (palette : ∀ (i : ℕ) (S : Finset V), S.card ≤ clusterCap (i+1) → endpoints (E i) ⊆ S →
      ∃ b : V → Bool, ∀ ⦃x y⦄, x ∈ envelope G S (i+1) → y ∈ envelope G S (i+1) →
        (G.deleteEdges (↑(E i) : Set (Sym2 V))).Adj x y → b x ≠ b y) : G.Colorable 4 := by
  classical
  let B (i : ℕ) := (Finset.range (i+1)).biUnion (fun j ↦ endpoints (E j))
  let C (i : ℕ) : Finset V := if Fintype.card V ≤ i then Finset.univ else B i
  have inB (i j : ℕ) (hij : j ≤ i) : endpoints (E j) ⊆ B i := by
    exact Finset.subset_biUnion_of_mem (fun j ↦ endpoints (E j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))
  have BC (i : ℕ) : B i ⊆ C i := by dsimp only [C]; split <;> simp
  have eC (i j : ℕ) (hij : j ≤ i) : endpoints (E j) ⊆ C i := (inB i j hij).trans (BC i)
  have cmono (i : ℕ) : C i ⊆ C (i+1) := by
    dsimp only [C]; split_ifs with hi hj <;> try simp
    · omega
    · intro x hx
      obtain ⟨j,hj',hx'⟩ := Finset.mem_biUnion.mp hx
      exact inB (i+1) j (by have := Finset.mem_range.mp hj'; omega) hx'
  have cap (i : ℕ) : (C i).card ≤ clusterCap i := by
    dsimp only [C, clusterCap]
    split_ifs with h
    · simp only [Finset.card_univ]; omega
    calc
      (B i).card ≤ ∑ j ∈ Finset.range (i+1), (endpoints (E j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (i+1), 2*i := Finset.sum_le_sum fun j hj ↦
        (card_endpoints_le (E j)).trans <| Nat.mul_le_mul_left 2 ((hE j).trans (by
          have := Finset.mem_range.mp hj; omega))
      _ ≤ _ := by simp
  let U (i : ℕ) := envelope G (C i) i
  have pad {i : ℕ} {x y : V} (hx : x ∈ U i) (hxy : G.Adj x y) : y ∈ U (i+1) := by
    obtain ⟨z,hz,p,hp⟩ := hx
    exact ⟨z,cmono i hz,.cons hxy.symm p, Nat.succ_le_succ hp⟩
  have ex (v : V) : ∃ i, v ∈ U i := by
    exact ⟨Fintype.card V,v,by simp [C],.nil,Nat.zero_le _⟩
  let level (v : V) := Nat.find (ex v)
  have inside (v : V) : v ∈ U (level v) := Nat.find_spec (ex v)
  have minLev (v : V) (i : ℕ) (hv : v ∈ U i) : level v ≤ i := Nat.find_min' (ex v) hv
  have pos (v : V) : 0 < level v := by
    by_contra! hn
    have hci : C 0 = ∅ := by
      have hcard := cap 0
      exact Finset.card_eq_zero.mp (by simpa [clusterCap] using hcard)
    obtain ⟨s,hs,p,hp⟩ := inside v
    simp only [show level v = 0 by omega, hci, Finset.notMem_empty] at hs
  choose bit hbit using fun i ↦ palette i (C (i+1)) (cap (i+1)) (eC (i+1) i (by omega))
  let seg (x : V) := bit (level x - 1) x
  have bit_good {x y : V} (hxy : G.Adj x y) (hs : level x = level y) : seg x ≠ seg y := by
    let i := level x - 1
    have hix : i + 1 = level x := by have := pos x; dsimp [i]; omega
    have hiy : i + 1 = level y := hix.trans hs
    have hx : x ∈ U (i+1) := by rw [hix]; exact inside x
    have hy : y ∈ U (i+1) := by rw [hiy]; exact inside y
    have no : s(x,y) ∉ E i := by
      intro he
      have hu : x ∈ U i := ⟨x,eC i i le_rfl (endpoints_left he),.nil,Nat.zero_le _⟩
      have := minLev x i hu; omega
    simpa [seg, i, hs] using hbit i hx hy (deleteEdges_adj.mpr ⟨hxy,no⟩)
  refine ⟨Coloring.mk (fun x ↦ ⟨2*(level x % 2) + (seg x).toNat, by cases seg x <;> simp <;> omega⟩) ?_⟩
  intro x y hxy he
  have hp := congrArg Fin.val he
  change 2*(level x % 2) + (seg x).toNat = 2*(level y % 2) + (seg y).toNat at hp
  have a := minLev y (level x+1) (pad (inside x) hxy)
  have b := minLev x (level y+1) (pad (inside y) hxy.symm)
  cases hx : seg x <;> cases hy : seg y <;> simp [hx,hy] at hp <;>
    first | omega | exact bit_good hxy (by omega) (hx.trans hy.symm)

end E74
