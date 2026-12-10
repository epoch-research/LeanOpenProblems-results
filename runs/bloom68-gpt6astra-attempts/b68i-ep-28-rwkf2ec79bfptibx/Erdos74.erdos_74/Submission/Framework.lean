import Submission.Cost

/-! Finite connected obstructions and their transfer. -/
namespace BipartiteProfile
open SimpleGraph
universe u v

/-- A small connected induced subgraph whose edge bipartization cost is large. -/
def Core {V : Type u} (G : SimpleGraph V) (k n : ℕ) : Prop :=
  ∃ S : Set V, S.Finite ∧ S.ncard ≤ n ∧ (G.induce S).Connected ∧
    k ≤ cost (G.induce S)

/-- All small connected nonbipartite induced subgraphs lift injectively. -/
def SmallLift {V : Type u} {W : Type v} (H : SimpleGraph W)
    (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ S : Set W, S.Finite → S.ncard ≤ m → (H.induce S).Connected →
    ¬ (H.induce S).IsBipartite →
      ∃ f : H.induce S →g G, Function.Injective f

/-- The alternative supplied by localization at a cost-minimal chromatic obstruction. -/
def LocalStep (k m N : ℕ) : Prop :=
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    G.Connected → ¬ G.Colorable 3 → cost G = k →
      Core G k N ∨
        ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W),
          H.Connected ∧ ¬ H.Colorable 3 ∧ cost H < k ∧ SmallLift H G m

/-- An injective graph homomorphism transports a connected induced cost witness
onto its vertex image. Extra edges in the target can only increase the cost. -/
theorem core_of_injectiveHom {V : Type u} {W : Type v} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k n : ℕ}
    (f : G →g H) (hf : Function.Injective f) (hcore : Core G k n) : Core H k n := by
  classical
  obtain ⟨S, hS, hcard, hconn, hcost⟩ := hcore
  let g : G.induce S →g H.induce (f '' S) :=
    { toFun := fun x => ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
      map_rel' := fun h => f.map_adj h }
  have hginj : Function.Injective g := by
    intro x y h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨f '' S, hS.image f, ?_, Connected.map g hgsurj hconn,
    hcost.trans (cost_mono_injectiveHom g hginj)⟩
  rwa [Set.ncard_image_of_injective S hf]

/-- Increasing the allowed number of vertices preserves a core. -/
theorem Core.mono_bound {V : Type u} {G : SimpleGraph V} {k n N : ℕ}
    (hcore : Core G k n) (hn : n ≤ N) : Core G k N := by
  obtain ⟨S, hS, hcard, hconn, hcost⟩ := hcore
  exact ⟨S, hS, hcard.trans hn, hconn, hcost⟩

/-- A finite connected graph is itself an induced core at its own cost and order. -/
theorem core_of_connected {V : Type u} [Finite V] {G : SimpleGraph V} {k n : ℕ}
    (hconn : G.Connected) (hcost : k ≤ cost G) (hcard : Nat.card V ≤ n) : Core G k n := by
  refine ⟨Set.univ, Set.toFinite _, ?_, (G.induceUnivIso.connected_iff).mpr hconn, ?_⟩
  · simpa only [Set.ncard_univ] using hcard
  · exact hcost.trans_eq (iso_cost G.induceUnivIso).symm

/-- A positive-cost core within the lifting threshold transfers through `SmallLift`. -/
theorem SmallLift.core {V : Type u} {W : Type v} [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {m k n : ℕ}
    (hlift : SmallLift H G m) (hk : 0 < k) (hn : n ≤ m)
    (hcore : Core H k n) : Core G k n := by
  obtain ⟨S, hS, hcard, hconn, hcost⟩ := hcore
  let : Finite S := hS.to_subtype
  have hnb : ¬ (H.induce S).IsBipartite := by
    intro hb
    have hz := (cost_zero_iff_bipartite (H.induce S)).mpr hb
    omega
  obtain ⟨f, hf⟩ := hlift S hS (hcard.trans hn) hconn hnb
  exact core_of_injectiveHom f hf (core_of_connected hconn hcost
    (by simpa only [Nat.card_coe_set_eq] using hcard))

end BipartiteProfile
