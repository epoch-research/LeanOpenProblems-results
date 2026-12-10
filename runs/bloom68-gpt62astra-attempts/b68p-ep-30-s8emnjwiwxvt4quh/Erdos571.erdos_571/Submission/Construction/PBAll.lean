import Submission.Construction.PBDenseSeed

/-! Public entry point. The graph on `Fin` below is an ordinary relabelling
of **one** `BC.power`, not an extremal number for a collection of graphs. -/
namespace PP.PB
open Filter Asymptotics SimpleGraph
noncomputable section
open Classical

abbrev order (T : Page) (t : ℕ) := T.roots.card+t*T.interiors.card

def labelled (T : Page) (t : ℕ) : SimpleGraph (Fin (order T t)) := (graph T t).map finSumFinEquiv

def labelledIso (T : Page) (t : ℕ) : graph T t ≃g labelled T t := Iso.map finSumFinEquiv (graph T t)

theorem packed_iff_labelled {T : Page} {t : ℕ} {V : Type} {G : SimpleGraph V}
    (h : T.lo<T.hi) (ht : 0<t) : Packed T t G ↔ labelled T t ⊑ G := packed_iff_iso h ht (labelledIso ..)

theorem labelled_bipartite {T : Page} (hk : 2≤T.k) (h : T.lo<T.hi) (t : ℕ) : (labelled T t).IsBipartite :=
  Colorable.of_hom (labelledIso T t).symm.toHom (power_bipartite hk h t)

/-- Rational API with an ordinary graph on `Fin (order T t)` for each `t`.
All constants in the big-O may depend on the fixed power, as required. -/
theorem rational_power_lower (β : ℚ) (hb : 0<β) (hh : β<1/2) :
    ∃ T : Page, 2≤T.k ∧ T.lo<T.hi ∧ T.Budget (β:ℝ) ∧ (β:ℝ)=(T.p:ℝ)/T.e ∧
      (base T).edgeFinset.card=T.e ∧ BC.Balanced (base T) T.e ∧ 2-(T.a:ℝ)/T.e=1+(β:ℝ) ∧
      ∃ t₀ : ℕ, ∀ t > t₀, (labelled T t).IsBipartite ∧
        (∀ {V : Type} (G : SimpleGraph V), Packed T t G ↔ labelled T t ⊑ G) ∧
        ((fun n : ℕ => (n:ℝ)^(1+(β:ℝ))) =O[atTop] (fun n => (extremalNumber n (labelled T t):ℝ))) := by
  obtain ⟨T,S⟩ := rational_seed β hb hh
  obtain ⟨t₀,lower⟩ := S.lower
  refine ⟨T,S.length,S.span,S.budget,S.fraction,S.edge_count,S.balanced,?_,t₀,?_⟩
  · simpa only [S.edge_count,S.nonroot_count] using S.exponent
  · intro t ht; refine ⟨labelled_bipartite S.length S.span t,fun _ => packed_iff_labelled S.span (by omega),?_⟩
    simpa only [extremalNumber_congr_right (labelledIso T t)] using lower t ht

end
end PP.PB
