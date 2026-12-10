import Submission.OrbitDecomp

/-! A bipartite directed circuit has at least two descents of the sum-of-endpoint-ranks key. -/

namespace Erdos184.BipHeavy
open SimpleGraph Equiv Circuit Finset
open scoped Classical

variable {E V : Type*} [Fintype E]

/-- Edge label increasing in the opposite vertex's rank on each star. -/
def key (tail head : E → V) (rank : V → ℕ) : E → ℕ := fun e ↦ rank (tail e) + rank (head e)

theorem two_le_cycleWeight (tail head : E → V) (rank : V → ℕ) (c : V → Bool)
    (hc : ∀ e, c (tail e) ≠ c (head e)) (σ : Perm E) (hσ : ∀ e, tail (σ e) = head e)
    (q : CycleId σ) : 2 ≤ cycleWeight (key tail head rank) σ q := by
  let C := cycleLabels σ q
  have hne : C.Nonempty := cycleLabels_nonempty σ q
  have hit (b : Bool) : ∃ e ∈ C, c (tail e) = b ∧ cost (key tail head rank) e (σ e) = 1 := by
    let S := C.filter (fun e ↦ c (tail e) = b)
    have hs : S.Nonempty := by
      obtain ⟨w, hw⟩ := hne
      have hσw : σ w ∈ C := apply_mem_cycleLabels.mpr hw
      have hn := hc w
      by_cases h : c (tail w) = b
      · exact ⟨w, mem_filter.mpr ⟨hw, h⟩⟩
      · exact ⟨σ w, mem_filter.mpr ⟨hσw, by rw [hσ]; cases b <;> grind⟩⟩
    obtain ⟨e, he, hmax⟩ := S.exists_max_image (rank ∘ tail) hs
    obtain ⟨he', hec⟩ := mem_filter.mp he
    have hcol : c (head (σ e)) = b := by
      have h := hc e
      have h' := hc (σ e)
      rw [hσ] at h'
      cases b <;> grind
    have : σ (σ e) ∈ C := apply_mem_cycleLabels.mpr (apply_mem_cycleLabels.mpr he')
    have hm := hmax (σ (σ e)) (mem_filter.mpr ⟨this, (congrArg c (hσ (σ e))).trans hcol⟩)
    refine ⟨e, he', hec, if_pos ?_⟩
    simp only [Function.comp_apply, hσ] at hm
    simp only [key, hσ]
    omega
  obtain ⟨e, he, hec, he1⟩ := hit true
  obtain ⟨f, hf, hfc, hf1⟩ := hit false
  have hef : e ≠ f := fun h ↦ by simp [h, hfc] at hec
  calc
    2 = ∑ x ∈ ({e,f} : Finset E), cost (key tail head rank) x (σ x) := by simp [hef, he1, hf1]
    _ ≤ ∑ x ∈ C, cost (key tail head rank) x (σ x) :=
      sum_le_sum_of_subset (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    _ = _ := rfl

theorem cycleCount_le_excess (tail head : E → V) (rank : V → ℕ) (c : V → Bool)
    (hc : ∀ e, c (tail e) ≠ c (head e)) (σ : Perm E) (hσ : ∀ e, tail (σ e) = head e) :
    cycleCount σ ≤ excess (key tail head rank) σ := calc
  _ = ∑ _ : CycleId σ, 1 := by simp [cycleCount, Nat.card_eq_fintype_card]
  _ ≤ ∑ q : CycleId σ, (cycleWeight (key tail head rank) σ q - 1) := sum_le_sum fun q _ ↦ by
    have h := two_le_cycleWeight tail head rank c hc σ hσ q
    omega
  _ = _ := sum_cycleWeight_sub_one ..

/-- From a supplied low-winding edge-label successor, get an actual bipartite cycle partition.
Its size is bounded by the supplied successor's weight minus that successor's orbit count. -/
theorem bipartite_circuit_decomposition [Fintype V] (G : SimpleGraph V) (hb : G.IsBipartite)
    (tail head : E → V) (edges : E ≃ G.edgeSet)
    (hends : ∀ e, s(tail e, head e) = (edges e).val) (rank : V → ℕ)
    (σ : Perm E) (hσ : ∀ e, tail (σ e) = head e) :
    ∃ D : Finset G.Subgraph, IsDecomposition G D ∧
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧ D.card ≤ excess (key tail head rank) σ := by
  obtain ⟨χ⟩ := hb
  let c : V → Bool := fun v ↦ finTwoEquiv (χ v)
  have hc (e : E) : c (tail e) ≠ c (head e) := by
    apply finTwoEquiv.injective.ne
    exact χ.valid (G.mem_edgeSet.mp (hends e ▸ (edges e).property))
  obtain ⟨τ, -, hs, hτ, hcost⟩ := exists_vertexSimple_circuits tail head σ hσ
  obtain ⟨D, hdec, hreg, hcard⟩ := OrbitDecomp.exists_decomposition G tail head edges hends τ hτ hs
  exact ⟨D, hdec, hreg, hcard.trans <|
    (cycleCount_le_excess tail head rank c hc τ hτ).trans (hcost _)⟩

end Erdos184.BipHeavy
