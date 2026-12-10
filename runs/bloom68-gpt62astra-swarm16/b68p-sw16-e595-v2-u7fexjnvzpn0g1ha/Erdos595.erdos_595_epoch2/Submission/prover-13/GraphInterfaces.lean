import FormalConjecturesUtil

/-! # Adjacency formulations of the graph conditions -/
open SimpleGraph
namespace Erdos595
variable {V : Type*}

/-- A four-clique is exactly a quadruple in which all six pairs are adjacent. -/
theorem noFourClique (G : SimpleGraph V) :
    G.CliqueFree 4 ↔ ∀ a b c d : V,
      G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → G.Adj c d → False := by
  classical
  constructor
  · intro hg a b c d hab hac had hbc hbd hcd
    have : G.IsNClique 3 {b,c,d} := is3Clique_triple_iff.mpr ⟨hbc,hbd,hcd⟩
    apply hg _ (this.insert (a := a) ?_)
    simpa only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] using
      (show G.Adj a b ∧ G.Adj a c ∧ G.Adj a d from ⟨hab, hac, had⟩)
  · intro h s hs
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp hs.card_eq
    apply h a b c d <;> apply hs.isClique (by simp) (by simp) <;> assumption

/-- Triangle-free graphs in pointwise form. -/
theorem noThreeClique (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ∀ a b c : V, G.Adj a b → G.Adj a c → G.Adj b c → False := by
  classical
  constructor
  · intro h a b c hab hac hbc
    exact h _ (is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)
  · intro h s hs
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
    exact h a b c hab hac hbc

/-- A symmetric edge coloring of `G` which avoids monochromatic triangles. -/
def AvoidsTriangles (G : SimpleGraph V) (f : V → V → ℕ) : Prop :=
  (∀ a b, f a b = f b a) ∧ ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
    f a b = f a c → f a b = f b c → False

theorem triangleCover_iff_coloring (G : SimpleGraph V) :
    (∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) ↔
      ∃ f : V → V → ℕ, AvoidsTriangles G f := by
  classical
  constructor
  · rintro ⟨H, hH, rfl⟩
    let c (e : Sym2 V) : ℕ := if h : ∃ i, e ∈ (H i).edgeSet then h.choose else 0
    refine ⟨fun a b => c s(a,b), (fun a b => congrArg c Sym2.eq_swap), ?_⟩
    have h {a b : V} (ha : (⨆ i, H i).Adj a b) : (H (c s(a,b))).Adj a b := by
      have he : ∃ i, s(a,b) ∈ (H i).edgeSet := iSup_adj.mp ha
      simpa only [c, dif_pos he, mem_edgeSet] using he.choose_spec
    intro a b d hab had hbd h₁ h₂
    apply (noThreeClique (H (c s(a,b)))).mp (hH _) a b d (h hab)
    · change c s(a,b) = c s(a,d) at h₁
      rw [h₁]
      exact h had
    · change c s(a,b) = c s(b,d) at h₂
      rw [h₂]
      exact h hbd
  · rintro ⟨f, hsym, h⟩
    let H (i : ℕ) : SimpleGraph V := {
      Adj := fun a b => G.Adj a b ∧ f a b = i
      symm := ⟨fun a b ⟨hab, hi⟩ => ⟨hab.symm, (hsym _ _).trans hi⟩⟩
      loopless := ⟨fun a ha => G.irrefl ha.1⟩ }
    refine ⟨H, (fun i => (noThreeClique _).mpr ?_), ?_⟩
    · rintro a b d ⟨hab, eab⟩ ⟨had, ead⟩ ⟨hbd, ebd⟩
      exact h a b d hab had hbd (eab.trans ead.symm) (eab.trans ebd.symm)
    · ext a b
      exact ⟨fun hab => iSup_adj.mpr ⟨f a b, hab, rfl⟩,
        fun h => (iSup_adj.mp h).elim fun _ he => he.1⟩
end Erdos595
