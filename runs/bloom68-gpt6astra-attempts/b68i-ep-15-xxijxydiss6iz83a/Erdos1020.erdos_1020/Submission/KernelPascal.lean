import Submission.KernelExtension

/-!
# One-step Pascal identities for upper kernels

Adjoining a fresh vertex to the codimension-one upper kernel gives exact
identities for the family size and every kernel rank `1 ≤ j ≤ r`.
Support alone suffices: no uniformity or ground-size hypothesis is needed.
In particular these identities apply to every supported `r`-uniform family.
-/

namespace Erdos1020Aux

private theorem pascal_erase_subset {n : ℕ} {V A : Finset (Fin n)} {v : Fin n}
    (hA : A ⊆ insert v V) : A.erase v ⊆ V := by
  intro x hx
  exact (Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hx))).resolve_left
    (Finset.ne_of_mem_erase hx)

private theorem pascal_subset_of_avoids {n : ℕ} {V A : Finset (Fin n)} {v : Fin n}
    (hA : A ⊆ insert v V) (hvA : v ∉ A) : A ⊆ V := by
  intro x hx
  exact (Finset.mem_insert.mp (hA hx)).resolve_left
    (fun h => hvA (h ▸ hx))

private theorem pascal_insert_injOn {n : ℕ} {V : Finset (Fin n)}
    {G : Finset (Finset (Fin n))} {v : Fin n}
    (hv : v ∉ V) (hG : ∀ A ∈ G, A ⊆ V) :
    Set.InjOn (insert v) (G : Set (Finset (Fin n))) := by
  intro A hA B hB h
  have hvA : v ∉ A := fun h => hv (hG A hA h)
  have hvB : v ∉ B := fun h => hv (hG B hB h)
  have he := congrArg (fun S : Finset (Fin n) => S.erase v) h
  simpa only [Finset.erase_insert hvA, Finset.erase_insert hvB] using he

private theorem pascal_disjoint {n : ℕ} {V : Finset (Fin n)}
    {G H : Finset (Finset (Fin n))} {v : Fin n}
    (hv : v ∉ V) (hG : ∀ A ∈ G, A ⊆ V) : Disjoint G (H.image (insert v)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro A hA hB
  obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hB
  exact hv (hG _ hA (Finset.mem_insert_self _ _))

/-- The old and new edges are disjoint, and insertion is injective on the
old kernel traces. This also holds without uniformity or positivity. -/
theorem kernelExtension_card {n r : ℕ} {V : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hv : v ∉ V) (hV : ∀ A ∈ F, A ⊆ V) :
    (kernelExtension V F r v).card = F.card + (upperKernel V F r (r - 1)).card := by
  classical
  rw [kernelExtension, Finset.card_union_of_disjoint (pascal_disjoint hv hV),
    Finset.card_image_of_injOn (pascal_insert_injOn hv
      (fun _ h => (mem_upperKernel.mp h).1))]

private theorem pascal_old_edge {n r : ℕ} {V A : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hA : A ∈ kernelExtension V F r v) (hvA : v ∉ A) : A ∈ F := by
  rcases mem_kernelExtension.mp hA with hA | ⟨S, _, rfl⟩
  · exact hA
  · exact False.elim (hvA (Finset.mem_insert_self _ _))

private theorem pascal_new_trace {n r : ℕ} {V A : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hv : v ∉ V) (hV : ∀ B ∈ F, B ⊆ V)
    (hA : A ∈ kernelExtension V F r v) (hvA : v ∈ A) :
    A.erase v ∈ upperKernel V F r (r - 1) := by
  rcases mem_kernelExtension.mp hA with hA | ⟨S, hS, rfl⟩
  · exact False.elim (hv (hV A hA hvA))
  · have hvS : v ∉ S := fun h => hv ((mem_upperKernel.mp hS).1 h)
    simpa only [Finset.erase_insert hvS] using hS

/-- The exact one-vertex kernel identity, including the top rank `j = r`
and the first rank `j = 1`. No bound on `V.card` is required. -/
theorem upperKernel_kernelExtension {n r j : ℕ} {V : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hv : v ∉ V) (hV : ∀ A ∈ F, A ⊆ V) (hj : 1 ≤ j) (hjr : j ≤ r) :
    upperKernel (insert v V) (kernelExtension V F r v) r j =
      upperKernel V F r j ∪ (upperKernel V F r (j - 1)).image (insert v) := by
  classical
  ext T
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hT
    have ht := mem_upperKernel.mp hT
    by_cases hvT : v ∈ T
    · right
      refine ⟨T.erase v, mem_upperKernel.mpr ⟨pascal_erase_subset ht.1, ?_, ?_⟩,
        Finset.insert_erase hvT⟩
      · rw [Finset.card_erase_of_mem hvT, ht.2.1]
      · intro E hEV hEc hTE
        have hlt : (T.erase v).card < E.card := by
          rw [Finset.card_erase_of_mem hvT, ht.2.1, hEc]
          omega
        obtain ⟨x, hxE, hxT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hvE : v ∉ E := fun h => hv (hEV h)
        have hvEx : v ∉ E.erase x := fun h => hvE (Finset.mem_of_mem_erase h)
        have hEx : (E.erase x).card = r - 1 := by
          rw [Finset.card_erase_of_mem hxE, hEc]
        have hnew : insert v (E.erase x) ∈ kernelExtension V F r v := by
          apply ht.2.2
          · exact Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans hEV)
          · rw [Finset.card_insert_of_notMem hvEx, hEx]
            omega
          · intro y hy
            by_cases hyv : y = v
            · exact Finset.mem_insert.mpr (Or.inl hyv)
            · have hyT : y ∈ T.erase v := Finset.mem_erase.mpr ⟨hyv, hy⟩
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun hyx => hxT (hyx ▸ hyT), hTE hyT⟩)
        have htrace := pascal_new_trace hv hV hnew (Finset.mem_insert_self _ _)
        rw [Finset.erase_insert hvEx] at htrace
        exact (mem_upperKernel.mp htrace).2.2 E hEV hEc (Finset.erase_subset _ _)
    · left
      refine mem_upperKernel.mpr ⟨pascal_subset_of_avoids ht.1 hvT, ht.2.1, ?_⟩
      intro E hEV hEc hTE
      exact pascal_old_edge
        (ht.2.2 E (hEV.trans (Finset.subset_insert _ _)) hEc hTE)
        (fun h => hv (hEV h))
  · rintro (hT | ⟨S, hS, rfl⟩)
    · have ht := mem_upperKernel.mp hT
      refine mem_upperKernel.mpr
        ⟨ht.1.trans (Finset.subset_insert _ _), ht.2.1, ?_⟩
      intro E hEV hEc hTE
      by_cases hvE : v ∈ E
      · apply mem_kernelExtension.mpr
        right
        refine ⟨E.erase v, mem_upperKernel.mpr ⟨pascal_erase_subset hEV, ?_, ?_⟩,
          Finset.insert_erase hvE⟩
        · rw [Finset.card_erase_of_mem hvE, hEc]
        · intro A hAV hAc hEA
          apply ht.2.2 A hAV hAc
          exact (Finset.subset_erase.mpr ⟨hTE, fun h => hv (ht.1 h)⟩).trans hEA
      · exact subset_kernelExtension V F r v
          (ht.2.2 E (pascal_subset_of_avoids hEV hvE) hEc hTE)
    · have hs := mem_upperKernel.mp hS
      have hvS : v ∉ S := fun h => hv (hs.1 h)
      refine mem_upperKernel.mpr ⟨Finset.insert_subset_insert _ hs.1, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvS, hs.2.1]
        omega
      · intro E hEV hEc hSE
        have hvE : v ∈ E := hSE (Finset.mem_insert_self _ _)
        apply mem_kernelExtension.mpr
        right
        refine ⟨E.erase v, mem_upperKernel.mpr ⟨pascal_erase_subset hEV, ?_, ?_⟩,
          Finset.insert_erase hvE⟩
        · rw [Finset.card_erase_of_mem hvE, hEc]
        · intro A hAV hAc hEA
          apply hs.2.2 A hAV hAc
          exact (Finset.subset_erase.mpr
            ⟨(Finset.subset_insert _ _).trans hSE, hvS⟩).trans hEA

/-- Cardinal Pascal recurrence for one kernel extension. The two summands
are separated by whether the fresh vertex is present. -/
theorem cardinalPascal {n r j : ℕ} {V : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hv : v ∉ V) (hV : ∀ A ∈ F, A ⊆ V) (hj : 1 ≤ j) (hjr : j ≤ r) :
    (upperKernel (insert v V) (kernelExtension V F r v) r j).card =
      (upperKernel V F r j).card + (upperKernel V F r (j - 1)).card := by
  classical
  rw [upperKernel_kernelExtension hv hV hj hjr,
    Finset.card_union_of_disjoint
      (pascal_disjoint hv (fun _ h => (mem_upperKernel.mp h).1)),
    Finset.card_image_of_injOn
      (pascal_insert_injOn hv (fun _ h => (mem_upperKernel.mp h).1))]

end Erdos1020Aux
