import Submission.Frame
import Submission.Indices
import Submission.Host

/-! # From the host arrow property to the graph witness -/

namespace E595

universe u

private structure ReductionArc (X : Type u) [LinearOrder X] where
  src : X
  dst : X
  increasing : src < dst

private theorem arc_ne {X : Type u} [LinearOrder X] (a : ReductionArc X) : a.src ≠ a.dst :=
  a.increasing.ne

/-- Without a collision on consecutive arcs, outgoing color sets distinguish all points. -/
private theorem arc_collision {X C : Type u} [LinearOrder X]
    (large : ∀ g : X → Set C, ¬Function.Injective g) (f : ReductionArc X → C) :
    ∃ t a : ReductionArc X, t.dst = a.src ∧ f t = f a := by
  let out (x : X) : Set C := {i | ∃ (y : X) (h : x < y), f ⟨x, y, h⟩ = i}
  by_contra hn
  apply large out
  have different {x y : X} (h : x < y) : out x ≠ out y := by
    intro he
    have hc : f ⟨x, y, h⟩ ∈ out x := ⟨y, h, rfl⟩
    rw [he] at hc
    obtain ⟨z, hyz, hz⟩ := hc
    exact hn ⟨⟨x, y, h⟩, ⟨y, z, hyz⟩, rfl, hz.symm⟩
  intro x y he
  rcases lt_trichotomy x y with h | h | h
  · exact (different h he).elim
  · exact h
  · exact (different h he.symm).elim

/-- A triangle for every ordered-pair coloring rules out both finite vertices and a
countable cover by triangle-free graphs. -/
private theorem coloring_obstruction {V : Type u} {G : SimpleGraph V}
    (tri : ∀ c : V → V → ℕ, ∃ v w p, G.Adj v w ∧ G.Adj v p ∧ G.Adj w p ∧
      c v w = c v p ∧ c v w = c w p) :
    Infinite V ∧ ¬ ∃ K : ℕ → SimpleGraph V, (∀ i, (K i).CliqueFree 3) ∧ G = ⨆ i, K i := by
  classical
  constructor
  · by_contra h
    have : Finite V := not_infinite_iff_finite.mp h
    obtain ⟨code, hinj⟩ := Countable.exists_injective_nat V
    obtain ⟨v, w, _, hvw, _, _, _, he⟩ := tri (fun v _ => code v)
    exact hvw.ne (hinj he)
  · rintro ⟨K, hK, hG⟩
    have cover (v w : V) (h : G.Adj v w) : ∃ n, (K n).Adj v w := by
      rw [hG] at h
      exact SimpleGraph.iSup_adj.mp h
    let c (v w : V) : ℕ := if h : G.Adj v w then (cover v w h).choose else 0
    have edge {v w : V} (h : G.Adj v w) : (K (c v w)).Adj v w := by
      simpa only [c, dif_pos h] using (cover v w h).choose_spec
    obtain ⟨v, w, p, hvw, hvp, hwp, evp, ewp⟩ := tri c
    apply hK (c v w) {v, w, p}
    exact SimpleGraph.is3Clique_triple_iff.mpr
      ⟨edge hvw, evp.symm ▸ edge hvp, ewp.symm ▸ edge hwp⟩

/-- It suffices to prove the monochromatic triangle arrow for the layered hosts. -/
theorem build_witness
    (arrow : ∀ {I X T V : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [Nonempty X] [Nonempty T] (l r : T → X), (∀ t, l t ≠ r t) →
      (∀ f : T → I → I → ℕ, ∃ t a, r t = l a ∧ f t = f a) →
      (∀ f : I → I → ℕ, ∃ i j k, i < j ∧ j < k ∧ f i j = f i k ∧ f i j = f j k) →
      ∀ (H : Host I (Blocks I X T) (Ports I X T) (Twins I X T) V) (c : V → V → ℕ),
        ∃ v w p, H.G.Adj v w ∧ H.G.Adj v p ∧ H.G.Adj w p ∧
          c v w = c v p ∧ c v w = c w p) :
    ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ ∃ K : ℕ → SimpleGraph V, (∀ i, (K i).CliqueFree 3) ∧ G = ⨆ i, K i := by
  classical
  obtain ⟨I, o, wf, index_tri⟩ := exists_index.{u}
  obtain ⟨i, _⟩ := index_tri (fun _ _ => 0)
  have : Nonempty I := ⟨i⟩
  let X : Type u := Set (Set (I → I → ℕ))
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let T := ReductionArc X
  let l : T → X := ReductionArc.src
  let r : T → X := ReductionArc.dst
  have match_rows (f : T → I → I → ℕ) : ∃ t a, r t = l a ∧ f t = f a :=
    arc_collision (X := X) Function.cantor_injective f
  obtain ⟨t, _⟩ := match_rows (fun _ _ _ => 0)
  have : Nonempty T := ⟨t⟩
  obtain ⟨V, ⟨H⟩⟩ := exists_host I (Blocks I X T) (Ports I X T) (Twins I X T)
  obtain ⟨hinf, hcover⟩ := coloring_obstruction (G := H.G)
    (arrow l r arc_ne match_rows index_tri H)
  exact ⟨V, hinf, H.G, H.free, hcover⟩

end E595
