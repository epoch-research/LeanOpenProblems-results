import Submission.Geometry
import Submission.Repair
import Submission.Certificate
import Submission.Compactness
import Submission.SlowBudget

/-!
# A divergent hereditary bipartization budget forcing four-colorability

The finite obstruction size is deliberately generous.  Its size matters only
through the existence of a divergent inverse budget.
-/
namespace Erdos74Proof

universe u
variable {V : Type u}

/-- A bound depending only on the number of edge deletions which are necessary. -/
def witnessBound (t : ℕ) : ℕ := certificateBound (32 * t ^ 4) (t - 1)

/-- If there is some finite global edge-deletion budget, the hereditary slow
budget supplies the local hypotheses of confined repair. -/
theorem budgeted_colorable_four (G : SimpleGraph V) (f : ℕ → ℕ)
    (hf : ∀ t : ℕ, 0 < t → ∀ n : ℕ, n ≤ witnessBound t → f n < t)
    (hfinite : ∃ k, EdgeBudget G k)
    (hbudget : ∀ S : Finset V, EdgeBudget (restrict G (S : Set V)) (f S.card)) :
    G.Colorable 4 := by
  classical
  have hlocal : ∀ (v : V) (R : ℕ), 0 < R →
      ∃ g : V → Bool, ∃ T : Finset V,
        DefectCover (restrict G {x | G.edist v x ≤ (R : ℕ∞)}) g T ∧
          2 * T.card ^ 4 < R := by
    intro v R hR
    let H := restrict G {x | G.edist v x ≤ (R : ℕ∞)}
    have hex : ∃ k, EdgeBudget H k := by
      obtain ⟨k, hk⟩ := hfinite
      exact ⟨k, hk.restrict _⟩
    let t := Nat.find hex
    have ht : EdgeBudget H t := Nat.find_spec hex
    have hsmall : 32 * t ^ 4 < R := by
      by_contra hn
      have hRt : R ≤ 32 * t ^ 4 := by omega
      have htpos : 0 < t := by
        by_contra h
        have : t = 0 := by omega
        simp [this] at hRt
        omega
      have hnot : ¬ EdgeBudget H (t - 1) :=
        Nat.find_min hex (by omega)
      have hrad : ∀ x, x ∈ H.support → H.edist v x ≤ (R : ℕ∞) := by
        intro x hx
        obtain ⟨y, hxy⟩ := H.mem_support.mp hx
        exact closedBall_intrinsic_radius G v R hxy.2.1
      obtain ⟨S, hS, hbad⟩ := bounded_radius_certificate H v R (t - 1)
        neighborhood_clusters hrad hnot
      have hsize : S.card ≤ witnessBound t :=
        hS.trans (certificateBound_mono hRt le_rfl)
      have hfb : f S.card ≤ t - 1 := by
        have := hf t htpos S.card hsize
        omega
      apply hbad
      exact ((hbudget S).mono_graph (restrict_mono (restrict_le G _) Set.Subset.rfl)).mono hfb
    obtain ⟨g, T, hT, hcard⟩ := ht.exists_defectCover
    refine ⟨g, T, hT, lt_of_le_of_lt ?_ hsmall⟩
    calc
      2 * T.card ^ 4 ≤ 2 * (2 * t) ^ 4 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcard 4)
      _ = 32 * t ^ 4 := by ring
  obtain ⟨k, hk⟩ := hfinite
  obtain ⟨g, S, hS, _⟩ := hk.exists_defectCover
  obtain ⟨c, hc, _⟩ := confined_four_color_repair G neighborhood_clusters hlocal
    G le_rfl g S hS
  let e : (Bool × Bool) ≃ Fin 4 := by simpa using Fintype.equivFin (Bool × Bool)
  exact ⟨SimpleGraph.Coloring.mk (fun x => e (c x))
    (fun hxy heq => hc hxy (e.injective heq))⟩

/-- The hereditary slow budget forces four-colorability even for infinite graphs. -/
theorem hereditary_budget_colorable (G : SimpleGraph V) (f : ℕ → ℕ)
    (hf : ∀ t : ℕ, 0 < t → ∀ n : ℕ, n ≤ witnessBound t → f n < t)
    (hbudget : ∀ S : Finset V, EdgeBudget (restrict G (S : Set V)) (f S.card)) :
    G.Colorable 4 := by
  apply colorable_of_finite_restrictions G 4 (by decide)
  intro S
  apply budgeted_colorable_four (restrict G (S : Set V)) f hf
    (exists_edgeBudget_restrict G S)
  intro T
  exact (hbudget T).mono_graph (restrict_restrict_le G (S : Set V) (T : Set V))

end Erdos74Proof
