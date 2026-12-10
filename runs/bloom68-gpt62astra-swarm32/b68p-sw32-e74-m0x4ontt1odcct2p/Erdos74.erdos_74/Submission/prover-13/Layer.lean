import FormalConjecturesUtil

open SimpleGraph

namespace Erdos74.Disproof

variable {V : Type*}

/-- Two alternating pairs of colors suffice for bipartite annuli, provided
every adjacent pair of vertices belongs to the same or successive annuli. -/
theorem layer_colorable (G : SimpleGraph V) (C : ℕ → Set V)
    (hadj : ∀ i {x y}, x ∈ C i → G.Adj x y → y ∈ C (i + 1))
    (hbase : (G.induce (C 0)).Colorable 2)
    (hdiff : ∀ i, (G.induce (C (i+1) \ C i)).Colorable 2)
    (hout : (G.induce (⋃ i, C i)ᶜ).Colorable 2) : G.Colorable 4 := by
  classical
  let L : ℕ → Set V
    | 0 => C 0
    | i+1 => C (i+1) \ C i
  have hcol : ∀ i, (G.induce (L i)).Colorable 2 := by
    rintro (_|i)
    · exact hbase
    · exact hdiff i
  let U : Set V := ⋃ i, C i
  have hex {x : V} (hx : x ∈ U) : ∃ i, x ∈ C i := Set.mem_iUnion.mp hx
  let idx (x : U) := Nat.find (hex x.2)
  have hmem (x : U) : (x : V) ∈ C (idx x) := Nat.find_spec (hex x.2)
  have hleast (x : U) {i : ℕ} (hi : (x : V) ∈ C i) : idx x ≤ i := Nat.find_min' _ hi
  have hLayer (x : U) : (x : V) ∈ L (idx x) := by
    cases h : idx x with
    | zero => change (x : V) ∈ C 0; simpa only [h] using hmem x
    | succ i =>
      constructor
      · exact h ▸ hmem x
      · intro hxi
        have := hleast x hxi
        omega
  let part (x : U) : Fin 2 := (hcol (idx x)).some ⟨x, hLayer x⟩
  let inner (x : U) : Fin 2 × Fin 2 := (⟨idx x % 2, Nat.mod_lt _ (by decide)⟩, part x)
  have inner_ok {x y : U} (ha : G.Adj x y) : inner x ≠ inner y := by
    intro e
    have hn : idx x % 2 = idx y % 2 := congrArg (fun t : Fin 2 × Fin 2 => (t.1 : ℕ)) e
    have hxy := hleast y (hadj (idx x) (hmem x) ha)
    have hyx := hleast x (hadj (idx y) (hmem y) ha.symm)
    have he : idx x = idx y := by omega
    have e2 : part x = part y := congrArg Prod.snd e
    have diff {i j : ℕ} (hx : (x : V) ∈ L i) (hy : (y : V) ∈ L j) (h : i = j) :
        (hcol i).some ⟨x,hx⟩ ≠ (hcol j).some ⟨y,hy⟩ := by
      subst j
      exact (hcol i).some.valid ha
    exact diff (hLayer x) (hLayer y) he e2
  let outer (x : (Uᶜ : Set V)) : Fin 2 × Fin 2 := (0, hout.some x)
  let color (x : V) : Fin 2 × Fin 2 := if h : x ∈ U then inner ⟨x,h⟩ else outer ⟨x,h⟩
  have connected {x y : V} (hx : x ∈ U) (ha : G.Adj x y) : y ∈ U := by
    rcases hex hx with ⟨i,hi⟩
    exact Set.mem_iUnion.mpr ⟨i+1, hadj i hi ha⟩
  have ok {x y : V} (ha : G.Adj x y) : color x ≠ color y := by
    by_cases hx : x ∈ U
    · have hy := connected hx ha
      simpa only [color, dif_pos hx, dif_pos hy] using (inner_ok (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) ha)
    · have hy : y ∉ U := fun hy => hx (connected hy ha.symm)
      simp only [color, dif_neg hx, dif_neg hy]
      exact fun e => hout.some.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) ha (congrArg Prod.snd e)
  simpa using ((Coloring.mk color (fun {x y} ha => ok ha) : G.Coloring _).colorable)

end Erdos74.Disproof
