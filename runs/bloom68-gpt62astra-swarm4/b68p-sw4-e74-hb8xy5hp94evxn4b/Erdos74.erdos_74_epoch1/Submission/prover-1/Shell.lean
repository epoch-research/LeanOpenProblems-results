import Submission.Cover

/-! # Four-coloring by alternating bipartite layers

At scale `i`, suppose there are at most `2*i` terminals such that cutting
edges with ends at the terminals leaves a graph which is bipartite in every
large ball.  Expose these terminals a scale at a time and let the exposed set
grow by one edge at each step.  Each successive layer then misses the previous
terminals, while being covered by bounded-radius balls about a bounded number
of terminals. -/

open SimpleGraph

namespace Erdos74

/-- A walk starting in `C` stays within its length of `C` in the graph with
some edges cut, provided all ends of cut edges also belong to `C`. -/
private lemma walk_near_centers {V : Type*} (G H : SimpleGraph V) (C : Finset V)
    (hcut : ∀ {x y}, G.Adj x y → ¬ H.Adj x y → y ∈ C) {a b : V} (w : G.Walk a b) :
    a ∈ C → ∃ c ∈ C, H.edist c b ≤ (w.length : ℕ∞) := by
  induction w using Walk.concatRec with
  | Hnil => intro ha; exact ⟨_, ha, by simp⟩
  | @Hconcat a b d p hbd ih =>
    intro ha
    by_cases hh : H.Adj b d
    · obtain ⟨c,hc,hb⟩ := ih ha
      refine ⟨c, hc, ?_⟩
      have hd := @SimpleGraph.edist_triangle _ H c b d
      rw [edist_eq_one_iff_adj.mpr hh] at hd
      simpa only [Walk.length_concat, Nat.cast_add, Nat.cast_one] using
        hd.trans (add_le_add hb le_rfl)
    · exact ⟨d, hcut hbd hh, by simp⟩

/-- A finite graph with uniformly small cuts eliminating all local odd cycles
at every scale is four-colorable. -/
theorem shell_colorable {V : Type*} [Finite V] (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ (H : SimpleGraph V) (T : Finset V),
      T.card ≤ 2*i ∧ (∀ {x y}, G.Adj x y → ¬ H.Adj x y → x ∈ T ∧ y ∈ T) ∧
      (∀ x : V, (H.induce {z | H.edist x z ≤ (((i+10)^5 : ℕ) : ℕ∞)}).IsBipartite)) :
    G.Colorable 4 := by
  classical
  let := Fintype.ofFinite V
  choose H T hT hedge hball using h
  -- Artificial terminals make sure every vertex is eventually reached.
  let B (i : ℕ) : Finset V := if Fintype.card V ≤ i then Finset.univ else T i
  have hsub (i : ℕ) : T i ⊆ B i := by simp [B]; split <;> simp
  have hcard (i : ℕ) : (B i).card ≤ 2*i := by
    dsimp only [B]; split_ifs with h
    · simp; omega
    · exact hT i
  -- At time i, expand every set B (j+1) for j ≤ i by i-j steps in G.
  let U (i : ℕ) (x : V) : Prop := ∃ j t, t ∈ B (j+1) ∧ ∃ w : G.Walk t x, j+w.length ≤ i
  have arrival (i : ℕ) (x : V) (hx : x ∈ B (i+1)) : U i x :=
    ⟨i, x, hx, Walk.nil, by simp⟩
  have eventually_in (x : V) : ∃ i, U i x := by
    use Fintype.card V
    exact arrival _ _ (by simp [B])
  let rank (x : V) := Nat.find (eventually_in x)
  have memU (x : V) : U (rank x) x := Nat.find_spec (eventually_in x)
  have first {i : ℕ} {x : V} (hx : U i x) : rank x ≤ i := Nat.find_min' (eventually_in x) hx
  have avoids (x : V) : x ∉ B (rank x) := by
    cases heq : rank x with
    | zero =>
      have hzero : B 0 = ∅ := Finset.card_eq_zero.mp (by simpa using hcard 0)
      simp [hzero]
    | succ i =>
      intro hx
      have hh := first (arrival i x hx)
      omega
  have lipschitz {x y : V} (hxy : G.Adj x y) : rank y ≤ rank x + 1 := by
    obtain ⟨j,t,ht,w,hw⟩ := memU x
    apply first
    exact ⟨j,t,ht,w.concat hxy, by rw [Walk.length_concat]; omega⟩
  -- Number of exposed centers through the current stage is quadratic in i.
  let C (i : ℕ) := (Finset.range (i+2)).biUnion B
  have memC {i j : ℕ} {c : V} (hj : j ≤ i+1) (hc : c ∈ B j) : c ∈ C i :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hc⟩
  have cardC (i : ℕ) : (C i).card ≤ (i+2)*(2*(i+1)) := calc
    _ ≤ ∑ j ∈ Finset.range (i+2), (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (i+2), (2*(i+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hcard j).trans (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp
  -- Each layer is covered by balls in the residual graph, not just in G:
  -- whenever the approach walk crosses a deleted edge we can switch center.
  have level_col (i : ℕ) : ∃ col : V → Fin 2,
      ∀ x, rank x = i → ∀ y, rank y = i → G.Adj x y → col x ≠ col y := by
    let A : Set V := {x | rank x = i}
    have hc : ∀ x ∈ A, ∃ c ∈ C i, (H i).edist c x ≤ (i : ℕ∞) := by
      intro x hx
      have hu := memU x
      rw [show rank x = i from hx] at hu
      obtain ⟨j,t,ht,w,hw⟩ := hu
      have hcuts {u v} (h₁ : G.Adj u v) (h₂ : ¬(H i).Adj u v) : v ∈ C i :=
        memC (by omega : i ≤ i+1) (hsub i (hedge i h₁ h₂).2)
      obtain ⟨c, hc, hcx⟩ := walk_near_centers G (H i) (C i) hcuts w
        (memC (j := j+1) (by omega) ht)
      exact ⟨c, hc, hcx.trans (ENat.natCast_le_natCast.mpr (by omega))⟩
    have hR : (2*i+1)*(C i).card + i ≤ (i+10)^5 := calc
      _ ≤ (2*i+1)*((i+2)*(2*(i+1))) + i := by gcongr; exact cardC i
      _ ≤ _ := by ring_nf; omega
    obtain ⟨col,hcol⟩ := cover_twoColor_balls (H i) (C i) A i ((i+10)^5) hc hR (hball i)
    refine ⟨col, ?_⟩
    intro x hx y hy hxy
    apply hcol x hx y hy
    by_contra hbad
    exact avoids x (hx ▸ hsub i (hedge i hxy hbad).1)
  choose col hcol using level_col
  -- Ranks of adjacent vertices differ by at most one. Equal ranks use the
  -- coloring of that layer; distinct adjacent ranks use opposite palettes.
  let parity (x : V) : Fin 2 := ⟨rank x % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨Coloring.mk (fun x => finProdFinEquiv (parity x, col (rank x) x)) ?_⟩
  intro x y hxy heq
  have he := finProdFinEquiv.injective heq
  have hp : rank x % 2 = rank y % 2 := congrArg (fun z : Fin 2 × Fin 2 ↦ z.1.val) he
  have h₁ := lipschitz hxy
  have h₂ := lipschitz hxy.symm
  have hsame : rank x = rank y := by omega
  have he₂ := congrArg Prod.snd he
  change col (rank x) x = col (rank y) y at he₂
  rw [hsame] at he₂
  exact hcol (rank y) x hsame y rfl hxy he₂

end Erdos74
