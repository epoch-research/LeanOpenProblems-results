import Submission.EG.ProxyPartition

/-! Transport each original occurrence's edge set by an injective decoding,
and credit only that occurrence's own link. Pairwise disjointness makes the
union calculation an equality of multisets, with no change of multiplicity. -/
namespace EG.Proxy
open Route

variable {ι : Type*} {K : Finset ι}

open scoped Classical in
noncomputable def credit (K : Finset ι) (paths : K → List ℕ) (i : ι) : Edges :=
  if hi : i ∈ K then pathEdges (paths ⟨i,hi⟩) else ∅

variable [Fintype ι] {Q O E : Edges} {a : ι → Edges}

theorem credit_union (K : Finset ι) (paths : K → List ℕ) :
    Finset.univ.biUnion (credit K paths) = usedEdges Finset.univ paths := by
  classical
  ext e
  simp only [usedEdges, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i ∈ K
    · exact ⟨⟨i,h⟩, by simpa only [credit, dif_pos h] using hi⟩
    · simp only [credit, dif_neg h, Finset.notMem_empty] at hi
  · rintro ⟨i, hi⟩
    exact ⟨i.val, by simpa only [credit, dif_pos i.prop] using hi⟩

/-- Exact edge partition after all links are credited. The only mixed
collision possible a priori is excluded by disjointness from the core supply. -/
theorem lifted_parts {B : VSet} {q : K → Request} {h : ℝ} {len : ℕ}
    (d : Parts Q a) (f : Edge → Edge) (inj : (Q : Set Edge).InjOn f) (imageEq : Q.image f = O)
    (dis : Disjoint O E) (r : Routing q E B h len)
    (atom : ∀ i, Atom ((a i).image f ∪ credit K r.paths i)) :
    Parts (O ∪ r.used) (fun i => (a i).image f ∪ credit K r.paths i) := by
  classical
  have mixed (i j : ι) : Disjoint ((a i).image f) (credit K r.paths j) := by
    apply dis.mono
    · exact (Finset.image_subset_image (d.sub i)).trans imageEq.subset
    · exact (Finset.subset_biUnion_of_mem (credit K r.paths) (Finset.mem_univ j)).trans
        ((credit_union K r.paths).subset.trans (r.used_inside.trans (Finset.filter_subset ..)))
  refine ⟨atom, ?_, ?_⟩
  · intro i j hn
    apply Finset.disjoint_union_left.mpr
    refine ⟨Finset.disjoint_union_right.mpr ⟨?_, mixed i j⟩,
      Finset.disjoint_union_right.mpr ⟨(mixed j i).symm, ?_⟩⟩
    · apply Finset.disjoint_left.mpr
      intro e he ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp ht
      obtain rfl := inj (d.sub j hy) (d.sub i hx) heq
      exact hn (d.same hx hy)
    · by_cases hi : i ∈ K <;> by_cases hj : j ∈ K <;> simp only [credit, hi, hj, ↓reduceDIte,
          Finset.disjoint_empty_right, Finset.disjoint_empty_left]
      apply r.edge_disjoint
      exact fun he => hn (congrArg Subtype.val he)
  · rw [Finset.biUnion_union, ← Finset.biUnion_image, d.total, imageEq, credit_union]

/-- Binding the lifted occurrences counts *each edge exactly once*. -/
theorem Parts.bind_eq (d : Parts Q a) :
    ((Finset.univ : Finset ι).val.map a).bind Finset.val = Q.val := by
  have hd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint a := fun _ _ _ _ hn => d.separate hn
  calc
    _ = (Finset.univ.disjiUnion a hd).val := by rw [Finset.disjiUnion_val, Multiset.bind_map]
    _ = Q.val := congrArg Finset.val ((Finset.disjiUnion_eq_biUnion _ _ hd).trans d.total)

theorem Parts.cover (d : Parts Q a) {b : ℝ} (hb : (Fintype.card ι : ℝ) ≤ b) : Cover Q b := by
  refine ⟨Finset.univ.val.map a, ?_, d.bind_eq, by simpa using hb⟩
  intro A hA
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hA
  exact d.atom i

end EG.Proxy
