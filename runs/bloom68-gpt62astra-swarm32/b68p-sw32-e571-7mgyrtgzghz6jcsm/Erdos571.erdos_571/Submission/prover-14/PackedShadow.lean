import FormalConjecturesUtil

/-!
# Copies in a packed bipartite shadow

Suppose the two sets of endpoints of a path family are disjoint and each ordered
endpoint pair is used at most once. This family gives at least as many different
edges in its shadow. When a preconnected bipartite graph occurs in that shadow,
its given coloring is respected, up to one global interchange of the two sets.
-/

open SimpleGraph Finset Function

namespace Erdos571.Shadow

/-- On a preconnected graph two proper binary colorings differ by a single flip. -/
lemma color_alignment {W : Type*} (H : SimpleGraph W) (hconn : H.Preconnected)
    (c c' : W → Bool)
    (hc : ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v)
    (hc' : ∀ ⦃u v⦄, H.Adj u v → c' u ≠ c' v) :
    ∃ swap : Bool, ∀ x, c' x = Bool.xor (c x) swap := by
  by_cases hW : Nonempty W
  · obtain ⟨w⟩ := hW
    refine ⟨Bool.xor (c w) (c' w), fun x => ?_⟩
    have h := (H.reachable_iff_reflTransGen w x).mp (hconn _ _)
    induction h with
    | refl => cases c w <;> cases c' w <;> rfl
    | @tail v x h hv hi =>
      have h₁ := hc hv
      have h₂ := hc' hv
      have flip : ∀ a b a' b' t : Bool, a ≠ b → a' ≠ b' → a' = Bool.xor a t →
          b' = Bool.xor b t := by decide
      exact flip _ _ _ _ _ h₁ h₂ hi
  · exact ⟨false, fun x => (hW ⟨x⟩).elim⟩

/-- If `H` occurs in a graph formed by packed paths between `L` and `R`, obtain
an injective labeling of its vertices with endpoints, lifting every edge to its
path, and a consistent orientation for each vertex color (up to a global flip).
Neither every vertex of the host nor every possible pair of endpoints is required
to lie on one of the paths. -/
theorem oriented_copy {W V I : Type*} (H : SimpleGraph W) (hconn : H.Preconnected)
    (c : W → Bool) (hc : ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v)
    (L R : Finset V) (hLR : Disjoint L R) (Q : Finset I) (left right : I → V)
    (hl : ∀ i ∈ Q, left i ∈ L) (hr : ∀ i ∈ Q, right i ∈ R)
    (hpair : Set.InjOn (fun i => (left i, right i)) ↑Q)
    (hbig : extremalNumber (L.card + R.card) H < Q.card) :
    ∃ (φ : W ↪ V) (swap : Bool),
      (∀ u, if c u = swap then φ u ∈ L else φ u ∈ R) ∧
      (∀ ⦃u v⦄, H.Adj u v → c u = swap →
        ∃ i ∈ Q, left i = φ u ∧ right i = φ v) := by
  classical
  let B := L ⊕ R
  let incl : B → V := Sum.elim Subtype.val Subtype.val
  have hi : Injective incl := by
    refine Sum.elim_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective, ?_⟩
    intro a b he
    exact disjoint_left.mp hLR a.prop (he ▸ b.prop)
  let side : B → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let le (i : Q) : B := Sum.inl ⟨left i, hl _ i.prop⟩
  let ri (i : Q) : B := Sum.inr ⟨right i, hr _ i.prop⟩
  have he (i : Q) : le i ≠ ri i := by exact Sum.inl_ne_inr
  let lift (i : Q) := s(le i, ri i)
  let G : SimpleGraph B := fromEdgeSet (Set.range lift)
  have hem (i : Q) : G.Adj (le i) (ri i) := (fromEdgeSet_adj _).2 ⟨⟨i, rfl⟩, he _⟩
  let f (i : Q) : G.edgeSet := ⟨lift i, (mem_edgeSet _).2 (hem i)⟩
  have hinj : Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hpair a.prop b.prop
    have h : s(le a, ri a) = s(le b, ri b) := congrArg Subtype.val hab
    rcases Sym2.eq_iff.mp h with ⟨hlr, hrl⟩ | ⟨hbad, _⟩
    · exact Prod.ext (congrArg incl hlr) (congrArg incl hrl)
    · exact (Sum.inl_ne_inr hbad).elim
  let : Fintype G.edgeSet := G.fintypeEdgeSet
  have hge : Q.card ≤ G.edgeFinset.card := by
    simpa only [Fintype.card_coe, card_edgeSet] using Fintype.card_le_of_injective f hinj
  obtain ⟨ψ⟩ : H ⊑ G := by
    apply IsContained.of_extremalNumber_lt_card_edgeFinset
    simpa only [B, Fintype.card_sum, Fintype.card_coe] using hbig.trans_le hge
  have hg {a b : B} (h : G.Adj a b) :
      ∃ i : Q, (le i = a ∧ ri i = b) ∨ (le i = b ∧ ri i = a) := by
    obtain ⟨⟨i, hi⟩, _⟩ := (fromEdgeSet_adj _).1 h
    exact ⟨i, Sym2.eq_iff.mp hi⟩
  have hcol {u v : W} (h : H.Adj u v) : side (ψ u) ≠ side (ψ v) := by
    rcases hg (ψ.toHom.map_adj h) with ⟨i, ⟨hl', hr'⟩ | ⟨hl', hr'⟩⟩ <;>
      simp only [Copy.toHom_apply] at hl' hr' <;> rw [← hl', ← hr'] <;> simp [side, le, ri]
  obtain ⟨s, hs⟩ := color_alignment H hconn c (fun u => side (ψ u)) hc (fun {_ _} h => hcol h)
  have hleft (u : W) : side (ψ u) = false ↔ c u = s := by
    rw [hs]; cases c u <;> cases s <;> decide
  refine ⟨⟨incl ∘ ψ, hi.comp ψ.injective⟩, s, ?_, ?_⟩
  · intro u
    change if c u = s then incl (ψ u) ∈ L else incl (ψ u) ∈ R
    split_ifs with h
    · have h' := (hleft u).2 h
      cases e : ψ u with
      | inl a => exact a.prop
      | inr b => rw [e] at h'; contradiction
    · replace h := (hleft u).not.mpr h
      cases e : ψ u with
      | inl a => exact (h (e ▸ rfl)).elim
      | inr b => exact b.prop
  · intro u v h huv
    have h' := (hleft u).2 huv
    rcases hg (ψ.toHom.map_adj h) with ⟨i, ⟨hl', hr'⟩ | ⟨hl', hr'⟩⟩
    · exact ⟨i, i.prop, congrArg incl hl', congrArg incl hr'⟩
    · simp only [Copy.toHom_apply] at hr'
      exfalso; rw [← hr'] at h'; contradiction

end Erdos571.Shadow
