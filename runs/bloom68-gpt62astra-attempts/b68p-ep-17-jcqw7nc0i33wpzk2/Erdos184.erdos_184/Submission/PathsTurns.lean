import Submission.DescentInit

/-!
# Partial ascending transitions, without discarding odd-degree edges

Make an even graph from a finite ordered graph by adjoining a second layer and
one twin edge at each odd-degree vertex. Put the shadow layer *below* the real
one. In the ordinary initializer, keep only real-to-real ascending transitions.
Every real terminal edge then descends (including a departure into the shadow),
so its center names it uniquely. A starting edge is named by its center and one
bit: its predecessor is either the unique descending arrival or the unique twin.
-/

namespace EG184.Paths
open SimpleGraph Descent184
noncomputable section

/-- A partial one-to-one successor on actual oriented edges. Stops have unique
centers; a start has one additional bit of information at its center. -/
structure Ascending (V : Type*) [LinearOrder V] (G : SimpleGraph V) where
  dir : G.edgeSet → G.Dart
  edge_dir : ∀ e, (dir e).edge = e.val
  step : G.edgeSet → G.edgeSet → Prop
  next_unique : ∀ {a b c}, step a b → step a c → b = c
  prev_unique : ∀ {a b c}, step a c → step b c → a = b
  link : ∀ {a b}, step a b → (dir a).snd = (dir b).fst
  asc : ∀ {a b}, step a b → (dir a).fst < (dir b).snd
  stop_inj : Set.InjOn (fun a => (dir a).snd) {a | ¬∃ b, step a b}
  bit : G.edgeSet → Bool
  start_inj : Set.InjOn (fun a => ((dir a).fst, bit a)) {b | ¬∃ a, step a b}

namespace Ascending
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
private def twinAdj : V ⊕ₗ V → V ⊕ₗ V → Prop
  | .inlₗ a, .inlₗ b | .inrₗ a, .inrₗ b => G.Adj a b
  | .inlₗ a, .inrₗ b | .inrₗ a, .inlₗ b => a = b ∧ ¬Even (G.degree a)

private def twin : SimpleGraph (V ⊕ₗ V) where
  Adj := twinAdj G
  symm := ⟨by
    intro a b h
    cases a using Sum.rec <;> cases b using Sum.rec
    all_goals first | exact h.symm | (obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩)⟩
  loopless := ⟨by intro a; cases a using Sum.rec <;> exact G.loopless.irrefl _⟩

open scoped Classical in
private theorem degree_count {U : Type*} [Fintype U] (J : SimpleGraph U) (u : U) :
    J.degree u = ∑ v, if J.Adj u v then 1 else 0 := by
  rw [← J.card_neighborFinset_eq_degree, J.neighborFinset_eq_filter, Finset.card_filter]

open scoped Classical in
private theorem even_twin (x : V ⊕ₗ V) : Even ((twin G).degree x) := by
  let n (a : V) := G.degree a
  let _ (p : Prop) : Decidable p := Classical.propDecidable p
  have mix (a : V) : (∑ b : V, if a = b ∧ ¬ Even (n a) then 1 else 0) =
      if Even (n a) then 0 else 1 := by by_cases h : Even (n a) <;> simp [h]
  rw [degree_count, ← (toLex (α := V ⊕ V)).sum_comp _, Fintype.sum_sum_type]
  cases x using Sum.rec with
  | inl a =>
    change Even ((∑ b, if G.Adj a b then 1 else 0) +
      ∑ b : V, if a = b ∧ ¬Even (n a) then 1 else 0)
    rw [mix, ← degree_count G a]; change Even (n a + if Even (n a) then 0 else 1)
    by_cases h : Even (n a) <;> simp [h, ← Nat.not_even_iff_odd]
  | inr a =>
    change Even ((∑ b : V, if a = b ∧ ¬Even (n a) then 1 else 0) +
      ∑ b, if G.Adj a b then 1 else 0)
    rw [mix, ← degree_count G a]; change Even ((if Even (n a) then 0 else 1) + n a)
    by_cases h : Even (n a) <;> simp [h, ← Nat.not_even_iff_odd]

private def old (e : G.edgeSet) : (twin G).edgeSet :=
  ⟨e.val.map Sum.inrₗ, by rcases e with ⟨e,h⟩; induction e using Sym2.ind; exact h⟩

private theorem old_inj : Function.Injective (old G) := fun _ _ h =>
  Subtype.ext (Sym2.map.injective (f := Sum.inrₗ (α := V) (β := V)) Sum.inr_injective
    (congrArg Subtype.val h))

variable (I : Transition (twin G))

private theorem real_dart (a : G.edgeSet) : ∃ d : G.Dart, d.edge = a.val ∧
    (I.dir (old G a)).fst = Sum.inrₗ d.fst ∧ (I.dir (old G a)).snd = Sum.inrₗ d.snd := by
  rcases a with ⟨a,h⟩
  induction a using Sym2.ind with
  | _ x y =>
    let e := old G ⟨s(x,y), h⟩
    have he : s((I.dir e).fst, (I.dir e).snd) = s(Sum.inrₗ x, Sum.inrₗ y) := I.edge_dir e
    rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact ⟨⟨(x,y),h⟩, rfl, hx, hy⟩
    · exact ⟨⟨(y,x),(G.mem_edgeSet.mp h).symm⟩, Sym2.eq_swap, hy, hx⟩

private theorem old_of_real {e : (twin G).edgeSet} {u v : V}
    (h₁ : (I.dir e).fst = Sum.inrₗ u) (h₂ : (I.dir e).snd = Sum.inrₗ v) : ∃ a, old G a = e := by
  have had := (I.dir e).adj
  rw [h₁, h₂] at had
  refine ⟨⟨s(u,v), G.mem_edgeSet.mpr had⟩, Subtype.ext ?_⟩
  change s(Sum.inrₗ u, Sum.inrₗ v) = e.val
  rw [← h₁, ← h₂]; exact I.edge_dir e

/-- Equality in a two-step comparison would traverse the very same edge twice. -/
private theorem tip_ne (a : (twin G).edgeSet) : (I.dir (I.succ a)).snd ≠ (I.dir a).fst := by
  intro h
  apply I.no_fixed a
  apply Subtype.ext
  rw [← I.edge_dir, ← I.edge_dir a]
  change s((I.dir (I.succ a)).fst, (I.dir (I.succ a)).snd) = s((I.dir a).fst, (I.dir a).snd)
  rw [← I.link, h, Sym2.eq_swap]

/-- If an arrival at a real vertex is not real, it must be the twin edge. -/
private theorem only_twin {a : (twin G).edgeSet} {v : V} (h : (I.dir a).snd = Sum.inrₗ v)
    (hn : ¬∃ b, old G b = a) : a.val = s(Sum.inlₗ v, Sum.inrₗ v) := by
  cases ht : (I.dir a).fst using Sum.rec with
  | inl u =>
    have had := (I.dir a).adj
    rw [ht, h] at had
    have huv : u = v := had.1
    rw [← I.edge_dir a]; change s((I.dir a).fst, (I.dir a).snd) = _
    rw [ht, h, huv]
    rfl
  | inr u => exact (hn (old_of_real G I ht h)).elim

variable [LinearOrder V]

/-- Partial ascending transitions for an arbitrary finite ordered simple graph.
Neither connectedness nor even original degrees are needed. -/
theorem exists_system : Nonempty (Ascending V G) := by
  classical
  obtain ⟨I, hi⟩ := Transition.exists_one_per_vertex_of_even (twin G) (even_twin G)
  choose d he hf ht using real_dart G I
  let R (a b : G.edgeSet) := I.succ (old G a) = old G b ∧ (d a).fst < (d b).snd
  let pred (b : G.edgeSet) := I.succ.symm (old G b)
  have pred_eq (b : G.edgeSet) : I.succ (pred b) = old G b := I.succ.apply_symm_apply _
  have pred_center (b : G.edgeSet) : (I.dir (pred b)).snd = Sum.inrₗ (d b).fst := by
    rw [I.link, pred_eq, hf]
  have down_of_stop (a : G.edgeSet) (ha : ¬∃ b, R a b) :
      (I.dir (I.succ (old G a))).snd < (I.dir (old G a)).fst := by
    apply lt_of_le_of_ne _ (tip_ne G I _)
    apply le_of_not_gt
    intro hup
    cases hn : (I.dir (I.succ (old G a))).snd using Sum.rec with
    | inl u => rw [hn, hf] at hup; exact Sum.Lex.not_inr_lt_inl hup
    | inr v =>
      obtain ⟨b,hb⟩ := old_of_real G I ((I.link _).symm.trans (ht a)) hn
      apply ha; refine ⟨b, hb.symm, ?_⟩
      rw [← hb, ht, hf] at hup; exact Sum.Lex.inr_lt_inr_iff.mp hup
  have down_of_start (b : G.edgeSet) (hb : ¬∃ a, R a b) (hp : ∃ a, old G a = pred b) :
      (I.dir (I.succ (pred b))).snd < (I.dir (pred b)).fst := by
    obtain ⟨a,ha⟩ := hp
    apply lt_of_le_of_ne _ (tip_ne G I _)
    apply le_of_not_gt
    intro hup
    rw [pred_eq, ht, ← ha, hf] at hup
    exact hb ⟨a, ha ▸ pred_eq b, Sum.Lex.inr_lt_inr_iff.mp hup⟩
  let bit (b : G.edgeSet) := decide (∃ a, old G a = pred b)
  refine ⟨⟨d, he, R, fun h h' => old_inj G (h.1.symm.trans h'.1),
    fun h h' => old_inj G (I.succ.injective (h.1.trans h'.1.symm)), ?_, fun h => h.2,
    ?_, bit, ?_⟩⟩
  · intro a b h
    have hh := I.link (old G a)
    rw [ht, h.1, hf] at hh; exact Sum.inr.inj hh
  · intro a ha b hb hc
    apply old_inj G
    apply hi (down_of_stop a ha) (down_of_stop b hb)
    exact (ht a).trans ((congrArg Sum.inrₗ hc).trans (ht b).symm)
  · intro a ha b hb hc
    have hc₁ := congrArg Prod.fst hc
    have hc₂ := congrArg Prod.snd hc
    change (d a).fst = (d b).fst at hc₁
    have hiff : (∃ e, old G e = pred a) ↔ ∃ e, old G e = pred b := by
      simpa only [bit, decide_eq_decide] using hc₂
    suffices hp : pred a = pred b by
      apply old_inj G; rw [← pred_eq, ← pred_eq b, hp]
    by_cases hp : ∃ e, old G e = pred a
    · apply hi (down_of_start a ha hp) (down_of_start b hb (hiff.mp hp))
      exact (pred_center a).trans ((congrArg Sum.inrₗ hc₁).trans (pred_center b).symm)
    · exact Subtype.ext <| (only_twin G I (pred_center a) hp).trans <|
        hc₁ ▸ (only_twin G I (pred_center b) (hiff.not.mp hp)).symm

end Ascending
end
end EG184.Paths
