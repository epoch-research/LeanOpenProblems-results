import FormalConjecturesUtil

/-!
# Gluing colorings of graph layers

`E74Proof.finiteColorOfLayers` combines two-colorings of the successive differences
of a nested family of vertex sets with a two-coloring of its complement.
-/

namespace E74Proof

open SimpleGraph

/-- Alternate two palettes between successive layers. The outside has no edges to
any layer, so its coloring can reuse one of the palettes. -/
theorem finiteColorOfLayers {V : Type*} (G : SimpleGraph V) (X : ℕ → Set V)
    (hzero : X 0 = ∅) (hstep : ∀ i, X i ⊆ X (i+1))
    (hn : ∀ i {v w : V}, v ∈ X i → G.Adj v w → w ∈ X (i+1))
    (hlayer : ∀ i, ∃ c : V → Fin 2, ∀ {x y : V},
      x ∈ X (i+1) \ X i → y ∈ X (i+1) \ X i → G.Adj x y → c x ≠ c y)
    (hout : (G.induce {v | ∀ i, v ∉ X i}).Colorable 2) : G.chromaticNumber ≠ ⊤ := by
  classical
  choose c hc using hlayer
  obtain ⟨out⟩ := hout
  let inside (v : V) : Prop := ∃ i : ℕ, v ∈ X (i + 1)
  let level {v : V} (hv : inside v) : ℕ := Nat.find hv
  have memLayer {v : V} (hv : inside v) : v ∈ X (level hv + 1) \ X (level hv) := by
    refine ⟨Nat.find_spec hv, ?_⟩
    cases e : level hv with
    | zero => simp [hzero]
    | succ k => exact Nat.find_min hv (show k < level hv by omega)
  have near {v w : V} (hv : inside v) (hw : inside w) (h : G.Adj v w) :
      level hw ≤ level hv + 1 :=
    Nat.find_min' hw (hn (level hv + 1) (memLayer hv).1 h)
  have forward {v w : V} (h : G.Adj v w) : inside v → inside w := by
    rintro ⟨i, hi⟩
    exact ⟨i + 1, hn (i + 1) hi h⟩
  have outside {v : V} (hv : ¬ inside v) : ∀ i, v ∉ X i :=
    fun i hi => hv ⟨i, hstep i hi⟩
  let color (v : V) : Fin 2 × Fin 2 :=
    if hv : inside v then
      (⟨level hv % 2, Nat.mod_lt _ (by decide)⟩, c (level hv) v)
    else
      (0, out ⟨v, outside hv⟩)
  have valid {v w : V} (h : G.Adj v w) : color v ≠ color w := by
    intro he
    by_cases hv : inside v
    · have hw := forward h hv
      simp only [color, dif_pos hv, dif_pos hw] at he
      have hpar : level hv % 2 = level hw % 2 :=
        congrArg (fun t : Fin 2 × Fin 2 => t.1.val) he
      have hvw := near hv hw h
      have hwv := near hw hv h.symm
      have eq : level hv = level hw := by omega
      have hmem := memLayer hw
      have heq : c (level hv) v = c (level hw) w := congrArg Prod.snd he
      rw [← eq] at hmem heq
      exact hc (level hv) (memLayer hv) hmem h heq
    · have hw : ¬ inside w := fun hw => hv (forward h.symm hw)
      simp only [color, dif_neg hv, dif_neg hw] at he
      exact out.valid (v := ⟨v, outside hv⟩) (w := ⟨w, outside hw⟩) h (congrArg Prod.snd he)
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨_, (Coloring.mk color valid).colorable⟩

end E74Proof
