import Submission.EG.QuotientCount

/-! # Lifting decompositions of the simple colour quotient -/

namespace EG
namespace Quotient

variable {S U Q : Finset ℕ} {col : ℕ → Fin 3} {M : Edges ℕ} {N : ℕ}

/-- Work directly with the image edge set under `contract`. Its decomposition
lifts without increasing the number of pieces. -/
theorem lift_decomp (h : Compressible S U Q col M N) (hN : S.card = N) {k : ℕ}
    (dec : Decomp (edges S U Q col M) k) :
    ∃ D : Finset Task, LocalPlan D U col ∧ bases D = M ∧ D.card ≤ k ∧ calls D ≤ 3 * N ∧
      (∀ t ∈ D, t.req.length ≤ 3) ∧ (∀ x, (load D x : ℝ) ≤ pw N 844) ∧
      ∀ t ∈ D, ∀ a ∈ t.req, a.avoid = Q := by
  classical
  obtain ⟨F,hpiece,hd,hcover,hcard⟩ := dec
  have lift (P : F) := lift_piece h (hpiece P P.property)
    (hcover ▸ Finset.subset_biUnion_of_mem id P.property)
  choose job hbase hcert using lift
  let D := F.attach.image job
  have hc (t : Task) (ht : t ∈ D) : Certified t U Q col := by
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp ht
    exact hcert P
  have hdj : (D : Set Task).PairwiseDisjoint Task.base := by
    intro t ht u hu hne
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.disjoint_left.mpr; intro e he he'
    rw [hbase] at he he'
    have heq := hd.elim_finset P.property R.property _ (Finset.mem_filter.mp he).2
      (Finset.mem_filter.mp he').2
    exact hne (congrArg job (Subtype.ext heq))
  have sub (t : Task) (ht : t ∈ D) : t.base ⊆ M := by
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp ht
    rw [hbase]; exact Finset.filter_subset ..
  have hb : bases D = M := by
    apply Finset.Subset.antisymm (Finset.biUnion_subset.mpr sub)
    intro e he
    have hf : e.map (contract S U Q col) ∈ F.biUnion id := hcover ▸ Finset.mem_image_of_mem _ he
    obtain ⟨P,hP,hmem⟩ := Finset.mem_biUnion.mp hf
    let j : F := ⟨P,hP⟩
    exact Finset.mem_biUnion.mpr ⟨job j, Finset.mem_image_of_mem _ (Finset.mem_attach _ j),
      (hbase j) ▸ Finset.mem_filter.mpr ⟨he,hmem⟩⟩
  have good : LocalPlan D U col := by
    refine ⟨fun t ht => (hc t ht).sound, hdj, ?_⟩
    intro t ht a ha
    obtain ⟨_,hs,hd⟩ := (hc t ht).pins a ha
    exact ⟨(Finset.mem_sdiff.mp hs.1).1, (Finset.mem_sdiff.mp hd.1).1⟩
  refine ⟨D, good, hb, Finset.card_image_le.trans (Finset.card_attach.le.trans hcard), ?_,
    fun t ht => (hc t ht).width, load_bound h hc hdj sub, fun t ht a ha => ((hc t ht).pins a ha).1⟩
  simpa only [hN] using calls_bound h hc hdj sub

end Quotient

/-- Contract `U \ Q` by colour, using fresh labels and leaving every other label
alone. Any edge/cycle decomposition of this simple quotient yields a local plan
on the original vertices, with one base edge for every edge of `M`. -/
theorem simple_quotient_lifting {S U Q : Finset ℕ} {col : ℕ → Fin 3} {M : Edges ℕ} {N : ℕ}
    (h : Compressible S U Q col M N) (hN : S.card = N) :
    ∃ (S' : Finset ℕ) (E' : Edges ℕ), On E' S' ∧ S'.card ≤ S.card - U.card + Q.card + 3 ∧
      ∀ k : ℕ, Decomp E' k → ∃ D : Finset Task,
        LocalPlan D U col ∧ bases D = M ∧ D.card ≤ k ∧ calls D ≤ 3 * N ∧
        (∀ t ∈ D, t.req.length ≤ 3) ∧ (∀ x, (load D x : ℝ) ≤ pw N 844) ∧
        ∀ t ∈ D, ∀ a ∈ t.req, a.avoid = Q :=
  ⟨Quotient.vertices S U Q col, Quotient.edges S U Q col M,
    Quotient.on_vertices h, Quotient.card_vertices h, fun _ => Quotient.lift_decomp h hN⟩

end EG
