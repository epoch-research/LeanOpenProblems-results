import Submission.Neighborhood
import Submission.EndpointColoring

/-!
# Six-coloring from nested short-walk covers

The neighborhoods of the endpoints of the covers form nested layers.  Each shell
is three-colorable, and adjacent vertices lie in equal or consecutive shells.
Alternating two three-color palettes colors their union.  Its complement has no
edges to the union and is bipartite, so it can reuse the same colors.
-/

open SimpleGraph

namespace E74

universe u
variable {V : Type u}

/-- Nested finite edge covers with the indicated short-walk bounds give a
six-coloring, without any finiteness assumption on the vertex type. -/
lemma colorable_six_of_covers (G : SimpleGraph V) (L : ℕ → ℕ)
    (F : ℕ → Finset (Sym2 V)) (h0 : F 0 = ∅) (hmono : Monotone F)
    (hcover : ∀ i, ShortEven (G.deleteEdges (F i : Set (Sym2 V))) (L i))
    (hneigh : ∀ i, 8 * (F i).card * (i + 1) + 1 ≤ L i)
    (hsmall : ∀ i, 4 * (F (i + 1)).card + 1 ≤ L i)
    (hlarge : ∀ n, ∃ i, n ≤ L i) : G.Colorable 6 := by
  classical
  let W : ℕ → Set V := fun i => vicinity G i (endpoints (F i))
  let S : ℕ → Set V := fun i => W (i + 1) \ W i
  have hW0 : W 0 = ∅ := by
    simp [W, h0, endpoints]
  have hWmono : Monotone W := by
    intro i j hij
    exact vicinity_mono hij (endpoints_mono (hmono hij))
  have hWstep : ∀ {i x y}, x ∈ W i → G.Adj x y → y ∈ W (i + 1) := by
    intro i x y hx hxy
    exact vicinity_mono_centers (endpoints_mono (hmono (Nat.le_succ i)))
      (vicinity_step hx hxy)
  have hend : ∀ i, (endpoints (F i) : Set V) ⊆ W i := by
    intro i
    exact subset_vicinity G i (endpoints (F i))

  -- Deleting the next cover bipartizes a shell; the previous cover misses it.
  have hScolor : ∀ i, (G.induce (S i)).Colorable 3 := by
    intro i
    have hdel : ((G.deleteEdges (F (i + 1) : Set (Sym2 V))).induce
        (S i)).IsBipartite := by
      exact Colorable.of_hom
        ((G.deleteEdges (F (i + 1) : Set (Sym2 V))).induceHomOfLE
          (show S i ⊆ W (i + 1) from fun _ hx => hx.1)).toHom
        (deleteEdges_vicinity_isBipartite (F (i + 1)) (i + 1)
          (hcover (i + 1)) (hneigh (i + 1)))
    have heq : G.induce (S i) =
        (G.deleteEdges (F i : Set (Sym2 V))).induce (S i) := by
      ext x y
      change G.Adj x.val y.val ↔
        (G.deleteEdges (F i : Set (Sym2 V))).Adj x.val y.val
      rw [deleteEdges_adj]
      constructor
      · intro hxy
        refine ⟨hxy, ?_⟩
        intro he
        exact x.property.2 (hend i (left_mem_endpoints he))
      · exact And.left
    have hshort : ShortEven (G.induce (S i)) (4 * (F (i + 1)).card + 1) := by
      rw [heq]
      exact ((hcover i).induce (S i)).mono_length (hsmall i)
    exact induce_colorable_three_of_deleteEdges_bipartite_shortEven G (S i)
      (F (i + 1)) hdel hshort
  let c : ∀ i, (G.induce (S i)).Coloring (Fin 3) := fun i => (hScolor i).some

  -- Every closed walk in the complement avoids each finite deletion set.
  let C : Set V := {x | ∀ i, x ∉ W i}
  have hCcolor : (G.induce C).IsBipartite := by
    apply two_colorable_iff_forall_loop_even.mpr
    intro x w
    obtain ⟨i, hi⟩ := hlarge w.length
    let φ : G.induce C →g G.deleteEdges (F i : Set (Sym2 V)) := {
      toFun := Subtype.val
      map_rel' := by
        intro a b hab
        refine deleteEdges_adj.mpr ⟨hab, ?_⟩
        intro he
        exact a.property i (hend i (left_mem_endpoints he)) }
    simpa only [Walk.length_map] using
      hcover i x.val (w.map φ) (by simpa only [Walk.length_map] using hi)
  obtain ⟨d⟩ := hCcolor

  -- A vertex in the union belongs to the shell preceding its least level.
  have hlevel_pos : ∀ {x : V} (hx : ∃ i, x ∈ W i), 0 < Nat.find hx := by
    intro x hx
    have hmem := Nat.find_spec hx
    by_contra hn
    have hn0 : Nat.find hx = 0 := by omega
    rw [hn0, hW0] at hmem
    exact hmem
  have hlevel_shell : ∀ {x : V} (hx : ∃ i, x ∈ W i),
      x ∈ S (Nat.find hx - 1) := by
    intro x hx
    have hn := hlevel_pos hx
    refine ⟨?_, ?_⟩
    · have heq : Nat.find hx - 1 + 1 = Nat.find hx := by omega
      simpa only [heq] using Nat.find_spec hx
    · exact Nat.find_min hx (by omega)
  have hlevel_adj : ∀ {x y : V} (hx : ∃ i, x ∈ W i) (hy : ∃ i, y ∈ W i),
      G.Adj x y → Nat.find hx ≤ Nat.find hy + 1 := by
    intro x y hx hy hxy
    exact Nat.find_min' hx (hWstep (Nat.find_spec hy) hxy.symm)

  let color : V → Fin 2 × Fin 3 := fun x =>
    if hx : ∃ i, x ∈ W i then
      (Fin.ofNat 2 (Nat.find hx), c (Nat.find hx - 1) ⟨x, hlevel_shell hx⟩)
    else
      (0, (d ⟨x, fun i hxi => hx ⟨i, hxi⟩⟩).castSucc)
  have hvalid : ∀ {x y : V}, G.Adj x y → color x ≠ color y := by
    intro x y hxy he
    by_cases hx : ∃ i, x ∈ W i <;> by_cases hy : ∃ i, y ∈ W i
    · simp only [color, dif_pos hx, dif_pos hy] at he
      have hpar : Nat.find hx % 2 = Nat.find hy % 2 := by
        simpa using congrArg (fun p : Fin 2 × Fin 3 => p.1.val) he
      have hxyLevel := hlevel_adj hx hy hxy
      have hyxLevel := hlevel_adj hy hx hxy.symm
      have hlevels : Nat.find hx = Nat.find hy := by omega
      have hxS : x ∈ S (Nat.find hy - 1) := by
        simpa only [hlevels] using hlevel_shell hx
      have hcast : ∀ (i j : ℕ) (hij : i = j) (hi : x ∈ S i) (hj : x ∈ S j),
          c i ⟨x, hi⟩ = c j ⟨x, hj⟩ := by
        rintro i j rfl hi hj
        rfl
      have hcolors : c (Nat.find hy - 1) ⟨x, hxS⟩ =
          c (Nat.find hy - 1) ⟨y, hlevel_shell hy⟩ :=
        (hcast _ _ (congrArg (· - 1) hlevels) _ _).symm.trans (congrArg Prod.snd he)
      exact (c (Nat.find hy - 1)).valid
        (show (G.induce (S (Nat.find hy - 1))).Adj ⟨x, hxS⟩
          ⟨y, hlevel_shell hy⟩ from hxy) hcolors
    · obtain ⟨i, hxi⟩ := hx
      exact hy ⟨i + 1, hWstep hxi hxy⟩
    · obtain ⟨i, hyi⟩ := hy
      exact hx ⟨i + 1, hWstep hyi hxy.symm⟩
    · simp only [color, dif_neg hx, dif_neg hy] at he
      have hd : d ⟨x, fun i hxi => hx ⟨i, hxi⟩⟩ =
          d ⟨y, fun i hyi => hy ⟨i, hyi⟩⟩ :=
        Fin.castSucc_injective 2 (congrArg Prod.snd he)
      exact d.valid (show (G.induce C).Adj
        ⟨x, fun i hxi => hx ⟨i, hxi⟩⟩ ⟨y, fun i hyi => hy ⟨i, hyi⟩⟩ from hxy) hd
  simpa using (Coloring.mk color hvalid).colorable

end E74
