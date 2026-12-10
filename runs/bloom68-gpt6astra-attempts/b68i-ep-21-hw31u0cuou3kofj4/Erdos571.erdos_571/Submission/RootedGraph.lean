import Submission.RootedBalance
import Submission.RootedContainment
import Submission.RootedSeed
import Submission.RationalGeneration

/-! # Rooted graph closure for Erdős 571

This is the public entry point for the finite rooted construction. `Frame` has
explicit vertex/edge types, an ordinary simple graph, a bipartition and a root
predicate. `Valid` requires independent, nonempty, proper roots and connectedness.
`Witness` bundles finite types, validity, and integral incident-edge balance.

The operation `Ak` omits unoccupied anchor classes. The exact counts, balance,
structural closure and rooted-power containment are proved in the imported
helpers. Finally, `ofWord` realizes the existing rational arithmetic by actual
finite graphs, with the exact canonical counts. No extremal theorem is asserted
here; relabeling the finite vertex type as `Fin n` is unnecessary for this layer.
-/

namespace RootedGraph

namespace EdgeGraph
variable {V E : Type*} (N : EdgeGraph V E)

theorem card_edgeFinset [Fintype V] [Fintype E] [DecidableRel N.graph.Adj] :
    N.graph.edgeFinset.card = Fintype.card E := by
  rw [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card]
  exact N.card_edges

end EdgeGraph

namespace Frame
variable {U W : Type*}

/-- Convenient input constructor from a bipartite relation and roots in either class. -/
def ofRelation (B : U → W → Prop) (RU : U → Prop) (RW : W → Prop) :
    Frame (U ⊕ W) (AnchoredGraph.Edge B) where
  net := {
    src e := .inl e.val.1
    dst e := .inr e.val.2
    ne := by intro e; simp
    unique := by
      intro e f h
      rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · apply Subtype.ext
        exact Prod.ext (Sum.inl.inj h₀) (Sum.inr.inj h₁)
      · simp at h₀ }
  root := Sum.elim RU RW
  color := Sum.elim (fun _ => 0) (fun _ => 1)
  src_color _ := rfl
  dst_color _ := rfl

@[simp] theorem ofRelation_adj (B : U → W → Prop) (RU : U → Prop) (RW : W → Prop)
    (u : U) (w : W) : (ofRelation B RU RW).graph.Adj (.inl u) (.inr w) ↔ B u w := by
  constructor
  · rintro ⟨⟨⟨u', w'⟩, hB⟩, h | h⟩
    · have hu : u = u' := Sum.inl.inj h.1
      have hw : w = w' := Sum.inr.inj h.2
      simpa [hu, hw] using hB
    · have hh : (Sum.inl u : U ⊕ W) = Sum.inr w' := h.1
      cases hh
  · intro hB
    exact (ofRelation B RU RW).net.edge_adj ⟨(u, w), hB⟩

@[simp] theorem ofRelation_independent (B : U → W → Prop) (RU : U → Prop) (RW : W → Prop) :
    (ofRelation B RU RW).Independent ↔ ∀ u w, B u w → ¬ (RU u ∧ RW w) := by
  constructor
  · intro h u w hB
    exact h ⟨(u, w), hB⟩
  · rintro h ⟨⟨u, w⟩, hB⟩
    exact h u w hB

variable {V E : Type*} [Fintype V] [Fintype E] (F : Frame V E)

/-- The count transformation is exactly the one in `RationalGeneration`. -/
theorem Ak_counts (k : ℕ) :
    ((F.Ak k).a, (F.Ak k).b) = RationalGeneration.countStep k (F.a, F.b) := by
  simp [Ak_a, Ak_b, RationalGeneration.countStep]

theorem Ak_exponent (hF : F.Valid) {k : ℕ} (hk : 0 < k) :
    1 - ((F.Ak k).a : ℚ) / (F.Ak k).b =
      RationalGeneration.step k (1 - (F.a : ℚ) / F.b) := by
  have h := RationalGeneration.countStep_exponent hk (F.a, F.b) (F.a_pos hF) (F.b_pos hF)
  simpa only [← F.Ak_counts k] using h

/-- Main finite closure package. -/
theorem Ak_closure (hF : F.Valid) (hB : F.Balanced) {k : ℕ} (hk : 0 < k) :
    (F.Ak k).Valid ∧ (F.Ak k).Balanced ∧
    (F.Ak k).a = F.a + (k - 1) * F.b ∧
    (F.Ak k).b = F.a + k * F.b ∧
    ∀ t : ℕ, 0 < t →
      ((F.Ak k).power (F.Ak_independent hF.independent k) t).graph.Connected ∧
      ((F.Ak k).power (F.Ak_independent hF.independent k) t).graph.IsBipartite ∧
      SimpleGraph.IsContained ((F.Ak k).power (F.Ak_independent hF.independent k) t).graph
        (AnchoredGraph.Tk (F.power hF.independent t).relation k) := by
  refine ⟨F.Ak_valid hF hk, F.Ak_balanced hB hk, F.Ak_a k, F.Ak_b k, ?_⟩
  intro t ht
  exact ⟨F.Ak_power_connected hF hk ht, ((F.Ak k).power _ t).isBipartite,
    F.power_contained hF.independent k t⟩

end Frame

/-- A finite balanced connected bipartite rooted witness. -/
structure Witness where
  V : Type
  E : Type
  fintypeV : Fintype V
  fintypeE : Fintype E
  frame : Frame V E
  valid : frame.Valid
  balanced : @Frame.Balanced V E frame (@Finite.of_fintype V fintypeV) fintypeE

attribute [instance] Witness.fintypeV Witness.fintypeE

namespace Witness

noncomputable def a (F : Witness) : ℕ := F.frame.a
noncomputable def b (F : Witness) : ℕ := F.frame.b
noncomputable def exponent (F : Witness) : ℚ := 1 - (F.a : ℚ) / F.b

noncomputable def edge : Witness where
  V := Fin 2
  E := Unit
  fintypeV := inferInstance
  fintypeE := inferInstance
  frame := seed
  valid := seed_valid
  balanced := seed_balanced

noncomputable def Ak (F : Witness) (k : ℕ) (hk : 0 < k) : Witness where
  V := F.frame.AVertex k
  E := F.frame.AEdge k
  fintypeV := inferInstance
  fintypeE := inferInstance
  frame := F.frame.Ak k
  valid := F.frame.Ak_valid F.valid hk
  balanced := F.frame.Ak_balanced F.balanced hk

@[simp] theorem edge_a : edge.a = 1 := seed_a
@[simp] theorem edge_b : edge.b = 1 := seed_b

@[simp] theorem Ak_a (F : Witness) (k : ℕ) (hk : 0 < k) :
    (F.Ak k hk).a = F.a + (k - 1) * F.b := F.frame.Ak_a k
@[simp] theorem Ak_b (F : Witness) (k : ℕ) (hk : 0 < k) :
    (F.Ak k hk).b = F.a + k * F.b := F.frame.Ak_b k

/-- Zero is interpreted as the identity only to make word evaluation total;
admissible words, used in all correctness results, contain no zero. -/
noncomputable def applyLength (F : Witness) (k : ℕ) : Witness :=
  if hk : 0 < k then F.Ak k hk else F

noncomputable def ofWord (ks : List ℕ) : Witness := ks.foldl applyLength edge

@[simp] theorem ofWord_nil : ofWord [] = edge := rfl

theorem ofWord_append (ks : List ℕ) (k : ℕ) (hk : 0 < k) :
    ofWord (ks ++ [k]) = (ofWord ks).Ak k hk := by
  simp [ofWord, List.foldl_append, applyLength, hk]

/-- Actual graph counts agree with the arithmetic word evaluation. -/
theorem ofWord_counts {ks : List ℕ} (hks : RationalGeneration.Admissible ks) :
    ((ofWord ks).a, (ofWord ks).b) = RationalGeneration.counts ks := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih =>
    obtain ⟨hks, hk⟩ := (by simpa using hks : RationalGeneration.Admissible ks ∧ 1 ≤ k)
    rw [ofWord_append ks k hk, Ak_a, Ak_b, RationalGeneration.counts_append_singleton,
      ← ih hks]
    rfl

theorem ofWord_exponent {ks : List ℕ} (hks : RationalGeneration.Admissible ks) :
    (ofWord ks).exponent = RationalGeneration.eval ks := by
  rw [RationalGeneration.eval_eq_exponent hks, ← ofWord_counts hks]
  rfl

/-- Every rational in `[0,1)` has an actual balanced connected finite witness,
with independent nonempty proper roots, and the exact canonical counts. -/
theorem exists_rational (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ F : Witness, F.exponent = β ∧ F.a = β.den - β.num.toNat ∧ F.b = β.den := by
  obtain ⟨ks, hks, heval, hc⟩ := RationalGeneration.exists_word_counts β hβ0 hβ1
  refine ⟨ofWord ks, (ofWord_exponent hks).trans heval, ?_⟩
  have h := (ofWord_counts hks).trans hc
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- In reduced natural form the graph has exactly `q-p` nonroots and `q` edges. -/
theorem exists_fraction {p q : ℕ} (hpq : p < q) (hcop : Nat.Coprime p q) :
    ∃ F : Witness, F.exponent = (p : ℚ) / q ∧ F.a = q - p ∧ F.b = q := by
  obtain ⟨ks, hks, heval, hc⟩ := RationalGeneration.exists_word_fraction hpq hcop
  refine ⟨ofWord ks, (ofWord_exponent hks).trans heval, ?_⟩
  have h := (ofWord_counts hks).trans hc
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end Witness
end RootedGraph
