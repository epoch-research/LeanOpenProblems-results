import FormalConjecturesUtil

/-!
# Gluing colorings of graph layers

If edges advance by at most one layer, layers of the same parity can reuse a palette.
-/

namespace E74

open SimpleGraph

variable {V : Type*}

/-- Glue the two-colorings of the successive layers and of the remainder, using
separate pairs of colors for even layers, odd layers, and the remainder. -/
theorem colorable_of_layers (G : SimpleGraph V) (S : ℕ → Set V) (hzero : S 0 = ∅)
    (hmono : Monotone S) (hadj : ∀ i {x y}, x ∈ S i → G.Adj x y → y ∈ S (i + 1))
    (hbi : ∀ i, (G.induce (S (i + 1) \ S i)).Colorable 2)
    (hrem : (G.induce {x | ∀ i, x ∉ S i}).Colorable 2) : G.Colorable 6 := by
  classical
  let piece : Option ℕ → Set V
    | none => {x | ∀ i, x ∉ S i}
    | some i => S (i + 1) \ S i
  have covers (x : V) : ∃ a, x ∈ piece a := by
    by_cases hx : ∃ i, x ∈ S i
    · have hmem := Nat.find_spec hx
      cases e : Nat.find hx with
      | zero => rw [e, hzero] at hmem; exact hmem.elim
      | succ i =>
        rw [e] at hmem
        exact ⟨some i, hmem, Nat.find_min hx (by omega)⟩
    · exact ⟨none, fun i hi ↦ hx ⟨i, hi⟩⟩
  choose idx hidx using covers
  let c : (a : Option ℕ) → (G.induce (piece a)).Coloring (Fin 2)
    | none => hrem.some
    | some i => (hbi i).some
  -- An edge from layer i cannot skip over layer i + 1.
  have near {x y : V} {i j : ℕ} (hx : x ∈ S (i + 1)) (hy : y ∉ S j) (hxy : G.Adj x y) :
      j ≤ i + 1 := by
    by_contra! h
    exact hy (hmono (Nat.succ_le_of_lt h) (hadj (i + 1) hx hxy))
  let paint (a : Option ℕ) (x : piece a) := (a.map (Fin.ofNat 2), c a x)
  have valid {a b : Option ℕ} (x : piece a) (y : piece b) (hxy : G.Adj x.val y.val) :
      paint a x ≠ paint b y := by
    intro heq
    suffices hab : a = b by
      subst b
      exact (c a).valid hxy (congrArg Prod.snd heq)
    have htag : a.map (Fin.ofNat 2) = b.map (Fin.ofNat 2) := congrArg Prod.fst heq
    cases a <;> cases b
    · rfl
    · cases htag
    · cases htag
    case some.some i j =>
      have hmod : i % 2 = j % 2 := congrArg Fin.val (Option.some.inj htag)
      have hji := near x.property.1 y.property.2 hxy
      have hij := near y.property.1 x.property.2 hxy.symm
      exact congrArg some (by omega : i = j)
  let C : G.Coloring (Option (Fin 2) × Fin 2) := Coloring.mk
    (fun x ↦ paint (idx x) ⟨x, hidx x⟩) (fun {x y} hxy ↦ valid ⟨x, hidx x⟩ ⟨y, hidx y⟩ hxy)
  simpa using C.colorable

end E74
