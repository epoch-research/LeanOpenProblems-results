import FormalConjecturesUtil

/-! Reassembling bipartite shells. The least layer containing a vertex is a 1-Lipschitz natural-number coordinate; equal parity at adjacent vertices thus implies equal layer. For each finite vertex set we only use finitely many layers and one last exterior part, so ordinary compactness suffices. -/

open SimpleGraph

namespace E74

universe u
variable {V : Type u} {G : SimpleGraph V}

theorem layers_colorable (U : ℕ → Set V) (_inc : Monotone U)
    (nb : ∀ {i x y}, x ∈ U i → G.Adj x y → y ∈ U (i+1))
    (empty : U 0 = ∅)
    (shell : ∀ i, ∃ c : V → Bool, ∀ ⦃x y⦄,
      x ∈ U (i+1) \ U i → y ∈ U (i+1) \ U i → G.Adj x y → c x ≠ c y)
    (outside : ∀ W : Finset V, ∃ N : ℕ, ∃ c : V → Bool, ∀ ⦃x y⦄,
      x ∈ W → y ∈ W → x ∉ U N → y ∉ U N → G.Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  classical
  choose sc hsc using shell
  let K := Fin 2 × Bool
  have localCol (W : Finset V) : ∃ c : V → K,
      ∀ ⦃x y⦄, x ∈ W → y ∈ W → G.Adj x y → c x ≠ c y := by
    obtain ⟨N, ec, hec⟩ := outside W
    have hex (x : V) : ∃ m : ℕ, x ∈ U m ∨ N < m := ⟨N+1, Or.inr (by omega)⟩
    let rank (x : V) := Nat.find (hex x)
    have hspec (x : V) : x ∈ U (rank x) ∨ N < rank x := Nat.find_spec (hex x)
    have hmin {x : V} {j : ℕ} (h : x ∈ U j ∨ N < j) : rank x ≤ j :=
      Nat.find_min' (hex x) h
    have hnext {x y} (hxy : G.Adj x y) : rank y ≤ rank x + 1 := by
      apply hmin
      rcases hspec x with h | h
      · exact Or.inl (nb h hxy)
      · exact Or.inr (by omega)
    have hpos (x : V) : 0 < rank x := by
      by_contra! h
      have hz : rank x = 0 := by omega
      simpa [hz, empty] using hspec x
    have hin (x : V) (h : rank x ≤ N) : x ∈ U ((rank x - 1)+1) \ U (rank x - 1) := by
      have hp := hpos x
      constructor
      · have he : rank x - 1 + 1 = rank x := by omega
        rw [he]
        exact (hspec x).resolve_right (by omega)
      · intro hm
        have := hmin (Or.inl hm : x ∈ U (rank x - 1) ∨ N < rank x - 1)
        omega
    have hout (x : V) (h : N < rank x) : x ∉ U N := fun hx =>
      h.not_ge (hmin (.inl hx))
    let bit (m : ℕ) (x : V) : Bool := if m ≤ N then sc (m - 1) x else ec x
    let c (x : V) : K := (⟨rank x % 2, Nat.mod_lt _ (by decide)⟩, bit (rank x) x)
    refine ⟨c, ?_⟩
    intro x y hx hy hxy heq
    have hmod : rank x % 2 = rank y % 2 := congrArg (fun z : K => z.1.val) heq
    have h1 := hnext hxy
    have h2 := hnext hxy.symm
    have he : rank y = rank x := by omega
    have hh : bit (rank x) x = bit (rank y) y := congrArg Prod.snd heq
    rw [he] at hh
    by_cases hm : rank x ≤ N
    · have hxs := hin x hm
      have hys := hin y (he ▸ hm)
      rw [he] at hys
      exact (hsc (rank x - 1) hxs hys hxy) (by simpa [bit, hm] using hh)
    · exact hec hx hy (hout x (by omega)) (hout y (by omega)) hxy (by simpa [bit, hm] using hh)
  have hcol : Nonempty (G.Coloring K) := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro H hH
    let c := (localCol hH.toFinset).choose
    exact SimpleGraph.Coloring.mk (fun x : H.verts => c x.val) fun {x y} hxy =>
      (localCol hH.toFinset).choose_spec (hH.mem_toFinset.mpr x.property)
        (hH.mem_toFinset.mpr y.property) (H.adj_sub hxy)
  simpa [K] using hcol.some.colorable

end E74
