import Submission.E571.LowerInterpolation

/-! # The bipartite host and scalar coordinates of a copy

There is one named host edge per input, with no randomness in the edge count. The two
colors of the host need not agree with the named orientation of the pattern. Instead we
record which source vertex supplies each of the two endpoints of each host edge.
-/

namespace E571.Lower
open Function SimpleGraph Finset
noncomputable section

abbrev Axes (U A : Type) := U ⊕ A
abbrev Input (U A : Type) := Axes U A ⊕ U

open scoped Classical in
/-- Left vertices are `x`; right vertices store both an input `u` and an output `w`.
An edge is named by the vector formed by concatenating `x` and `u`. -/
def host {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K]
    (U A : Type) [Fintype U] [Fintype A] {r : ℕ} (θ : Coeff k A r → K) : Pattern where
  V := Bool × (Axes U A → K)
  E := Input U A → K
  a x := (false, fun i => x (.inl i))
  b x := (true, Sum.elim (fun u => x (.inr u)) (output θ x))
  side := Prod.fst
  side_a _ := rfl
  side_b _ := rfl
  edge_inj := by
    intro x y h; funext d
    cases d with
    | inl v => exact congrArg (fun p => p.1.2 v) h
    | inr u => exact congrArg (fun p => p.2.2 (.inl u)) h

private theorem namedPair_inj {W : Type} (T : Pattern) (f : T.V → W) (hf : Injective f) :
    Injective (fun e => s(f (T.a e), f (T.b e))) := by
  intro e e' he
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,-⟩
  · exact T.edge_inj (Prod.ext (hf h₁) (hf h₂))
  · have := congrArg T.side (hf h₁); simp [T.side_a, T.side_b] at this

open scoped Classical in
/-- Named edges are in bijection with the unordered edges of the associated graph. -/
lemma card_edges_eq (T : Pattern) : Fintype.card T.E = T.graph.edgeFinset.card := by
  rw [← Fintype.card_coe]
  let f (e : T.E) : T.graph.edgeFinset := ⟨s(T.a e, T.b e), mem_edgeFinset.mpr ⟨e, Or.inl ⟨rfl,rfl⟩⟩⟩
  refine Fintype.card_congr (Equiv.ofBijective f ⟨fun _ _ h =>
    namedPair_inj T id injective_id (congrArg Subtype.val h), ?_⟩)
  rintro ⟨s,hs⟩
  induction s using Sym2.inductionOn with | hf x y
  obtain ⟨e,he⟩ := (T.graph.mem_edgeSet).mp (mem_edgeFinset.mp hs)
  refine ⟨e, Subtype.ext ?_⟩
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Sym2.eq_swap

private lemma copy_names {P Q : Pattern} (f : Copy P.graph Q.graph) :
    ∃ w : P.E → Q.E, Injective w ∧ ∃ l r : P.E → P.V,
      (∀ e, f (l e) = Q.a (w e)) ∧ (∀ e, f (r e) = Q.b (w e)) := by
  classical
  have h (e : P.E) : ∃ e', (f (P.a e) = Q.a e' ∧ f (P.b e) = Q.b e') ∨
      (f (P.b e) = Q.a e' ∧ f (P.a e) = Q.b e') :=
    f.toHom.map_adj (show P.graph.Adj (P.a e) (P.b e) from ⟨e, Or.inl ⟨rfl,rfl⟩⟩)
  choose w hw using h
  have hpair (e : P.E) : s(f (P.a e), f (P.b e)) = s(Q.a (w e), Q.b (w e)) := by
    rcases hw e with he|he
    · exact Sym2.eq_iff.mpr (.inl he)
    · exact Sym2.eq_iff.mpr (.inr ⟨he.2,he.1⟩)
  refine ⟨w, fun e e' he => namedPair_inj P f f.injective (by dsimp only; rw [hpair e, hpair e', he]), ?_⟩
  have hlr (e : P.E) : ∃ l r : P.V, f l = Q.a (w e) ∧ f r = Q.b (w e) := by
    rcases hw e with he|he
    · exact ⟨_,_,he⟩
    · exact ⟨_,_,he⟩
  choose l r hl hr using hlr
  exact ⟨l,r,hl,hr⟩

section
variable {k K U A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K]
  [Fintype U] [Fintype A] {r : ℕ} {θ : Coeff k A r → K}

/-- Exact number of vertices and number of distinct named edges. -/
theorem host_cards : Fintype.card (host U A θ).V =
      2 * Fintype.card K ^ (Fintype.card U + Fintype.card A) ∧
    Fintype.card (host U A θ).E = Fintype.card K ^
      (Fintype.card U + Fintype.card A + Fintype.card U) := by
  classical
  rw [@Fintype.card_eq_nat_card (host U A θ).V (host U A θ).fv,
    @Fintype.card_eq_nat_card (host U A θ).E (host U A θ).fe]
  simp only [host, Axes, Input, Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_fun, Nat.card_sum]
  simp

/-- All data used at our `r` selected edges are entries of the array of vertex coordinates.
The `r` input vectors are distinct, not just the full pairs of endpoints. -/
theorem embedded_data {T : Pattern} (f : Copy T.graph (host U A θ).graph) (edges : Fin r ↪ T.E) :
    let v := fun p : T.V × Axes U A => (f p.1).2 p.2
    ∃ xi : Fin r → Input U A → T.V × Axes U A, ∃ yi : Fin r → A → T.V × Axes U A,
      Injective (fun e d => v (xi e d)) ∧ ∀ e a, v (yi e a) = output θ (fun d => v (xi e d)) a := by
  dsimp only
  obtain ⟨w,hw,l,r',hl,hr⟩ := copy_names f
  let xi (e : Fin r) : Input U A → T.V × Axes U A :=
    Sum.elim (fun i => (l (edges e), i)) (fun u => (r' (edges e), .inl u))
  let yi (e : Fin r) (a : A) : T.V × Axes U A := (r' (edges e), .inr a)
  have hx (e : Fin r) : (fun d => (f (xi e d).1).2 (xi e d).2) = w (edges e) := by
    funext d
    cases d with
    | inl i => change (f (l (edges e))).2 i = _; rw [hl]; rfl
    | inr u => change (f (r' (edges e))).2 (.inl u) = _; rw [hr]; rfl
  refine ⟨xi, yi, ?_, ?_⟩
  · intro i j he
    apply edges.injective; apply hw
    rw [← hx i, ← hx j]; exact he
  · intro e a
    change (f (r' (edges e))).2 (.inr a) = output θ _ a
    rw [hr, hx]; rfl

end
end
end E571.Lower
