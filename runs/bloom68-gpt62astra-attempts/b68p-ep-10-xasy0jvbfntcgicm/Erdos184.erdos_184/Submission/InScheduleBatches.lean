import Submission.InSchedulePaths

/-! Endpoint coloring and capped batching of the inside paths. A color can
be reused in every block. Batch sizes are cardinalities of fibers, so empty
batches are harmless and each path is charged exactly once. -/

open SimpleGraph Finset Function
namespace EGSolve.Pool.InSchedule
noncomputable section

/-- Color a finite symmetric conflict relation with neighborhoods of size at
most twelve. At each insertion some color is absent from the neighborhood. -/
private theorem greedy {I : Type*} [Fintype I] (bad : I → Finset I)
    (sym : ∀ i j, j ∈ bad i → i ∈ bad j) (bound : ∀ i, (bad i).card ≤ 12) :
    ∃ c : I → Fin 13, ∀ ⦃i j⦄, i ≠ j → j ∈ bad i → c i ≠ c j := by
  classical
  have paint (s : Finset I) : ∃ c : I → Fin 13,
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → j ∈ bad i → c i ≠ c j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      have hlt : ((bad a).image c).card < (univ : Finset (Fin 13)).card :=
        (card_image_le.trans (bound a)).trans_lt (by simp)
      obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
      have unused (j : I) (hj : j ∈ bad a) : k ≠ c j :=
        fun e => hk (mem_image.mpr ⟨j, hj, e.symm⟩)
      refine ⟨fun i => if i = a then k else c i, ?_⟩
      intro i hi j hj hij hbad
      by_cases hia : i = a
      · subst i
        simpa [hij.symm] using unused j hbad
      by_cases hja : j = a
      · subst j
        simpa [hia] using (unused i (sym i a hbad)).symm
      simpa [hia, hja] using hc i ((mem_insert.mp hi).resolve_left hia) j
        ((mem_insert.mp hj).resolve_left hja) hij hbad
  obtain ⟨c, hc⟩ := paint univ
  exact ⟨c, fun {_ _} h => hc _ (mem_univ _) _ (mem_univ _) h⟩

open Classical in
private theorem color_ends {W : Type*} [Fintype W] {H : SimpleGraph W}
    (d : BoundedPathDecomposition H) : ∃ c : Fin d.m → Fin 13,
      ∀ ⦃i j⦄, i ≠ j → c i = c j → Disjoint ({d.a i, d.b i} : Finset W) {d.a j, d.b j} := by
  classical
  let atEnd (v : W) := univ.filter fun j => d.a j = v ∨ d.b j = v
  let near (i : Fin d.m) := atEnd (d.a i) ∪ atEnd (d.b i)
  have meet (i j : Fin d.m) : j ∈ near i ↔
      ¬ Disjoint ({d.a i, d.b i} : Finset W) {d.a j, d.b j} := by
    simp only [near, atEnd, mem_union, mem_filter, mem_univ, true_and,
      disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton]
    grind
  have bound (i : Fin d.m) : (near i).card ≤ 12 :=
    (card_union_le ..).trans (Nat.add_le_add (d.endpoint_le (d.a i)) (d.endpoint_le (d.b i)))
  obtain ⟨c, hc⟩ := greedy near (fun i j h => (meet j i).mpr (fun hd => (meet i j).mp h hd.symm)) bound
  refine ⟨c, fun {i j} hij heq => ?_⟩
  by_contra hn
  exact hc hij ((meet i j).mpr hn) heq

variable {V : Type*} {G : SimpleGraph V} {T : Finset V} {P : Finset (Finset V)}

open Classical in
/-- Local endpoint colors on the subtype lift to global endpoint colors:
paths in different blocks have disjoint endpoints regardless of color. -/
private theorem path_colors (hp : (P : Set (Finset V)).PairwiseDisjoint id) :
    ∃ c : Idx G T P → Fin 13, ∀ ⦃i j⦄, i ≠ j → c i = c j →
      Disjoint ({first i, last i} : Finset V) {first j, last j} := by
  classical
  choose c hc using fun B : P => color_ends (decomp G (T ∩ B.val))
  have sub (i : Idx G T P) : ({first i, last i} : Finset V) ⊆ i.1.val := by
    exact insert_subset ((path_shape i).2.2 _ (path i).start_mem_support).2
      (singleton_subset_iff.mpr ((path_shape i).2.2 _ (path i).end_mem_support).2)
  refine ⟨fun i => c i.1 i.2, ?_⟩
  rintro ⟨B, i⟩ ⟨C, j⟩ hij hcolor
  by_cases h : B = C
  · subst C
    have hd := hc B (i := i) (j := j) (fun e => hij (congrArg (Sigma.mk B) e)) hcolor
    let f : (T ∩ B.val : Finset V) ↪ V := Function.Embedding.subtype _
    have hmap := (Finset.disjoint_map f).mpr hd
    simp only [Finset.map_insert, Finset.map_singleton] at hmap
    exact hmap
  · exact (hp B.prop C.prop (Subtype.val_injective.ne h)).mono (sub ⟨B, i⟩) (sub ⟨C, j⟩)

/-- Put the indices in an `N` by `cap` rectangle. Each row, further
restricted by color, still injects into `Fin cap` by its column. -/
private theorem cap_colors {I : Type*} [Fintype I] {N cap k : ℕ} (c : I → Fin k)
    (h : Fintype.card I ≤ N * cap) : ∃ b : I → Fin N × Fin k,
      (∀ i, (b i).2 = c i) ∧ ∀ j, Nat.card {i // b i = j} ≤ cap := by
  classical
  let slot (i : I) : Fin N × Fin cap := finProdFinEquiv.symm ((Fintype.equivFin I i).castLE h)
  have hs : Injective slot := finProdFinEquiv.symm.injective.comp
    ((Fin.castLE_injective h).comp (Fintype.equivFin I).injective)
  let b (i : I) := ((slot i).1, c i)
  refine ⟨b, fun _ => rfl, ?_⟩
  intro j
  rw [Nat.card_eq_fintype_card]
  let f (a : {i // b i = j}) := (slot a.val).2
  apply (Fintype.card_le_of_injective f ?_).trans_eq (Fintype.card_fin cap)
  intro a d heq
  have hrow := congrArg Prod.fst (a.prop.trans d.prop.symm)
  exact Subtype.ext (hs (Prod.ext hrow heq))

/-- All possible (row, color) pairs, including any empty fibers. -/
abbrev Classes (n : ℕ) := Fin (8000000 * (Hierarchy.Q n)^5) × Fin 13

theorem card_classes {n : ℕ} (sc : Hierarchy.Scales n) : Fintype.card (Classes n) ≤ (Hierarchy.Q n)^12 := by
  let q := Hierarchy.Q n
  have hq : 10^9 ≤ q := sc.q_large
  change Fintype.card (Fin (8000000*q^5) × Fin 13) ≤ q^12
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  calc (8000000*q^5)*13 = 104000000*q^5 := by ring
       _ ≤ q*q^5 := Nat.mul_le_mul_right _ (by omega)
       _ = q^6 := by ring
       _ ≤ q^12 := pow_right_mono₀ (show 1 ≤ q by omega) (by decide : 6 ≤ 12)

open Classical in
theorem path_batches [Fintype V] {n : ℕ} (hn : Fintype.card V = n) (sc : Hierarchy.Scales n)
    (hp : (P : Set (Finset V)).PairwiseDisjoint id) : ∃ b : Idx G T P → Classes n,
      (∀ j, Nat.card {i // b i = j} ≤ Hierarchy.classSize n) ∧
      ∀ ⦃i j⦄, i ≠ j → b i = b j → Disjoint ({first i, last i} : Finset V) {first j, last j} := by
  obtain ⟨c, hc⟩ := path_colors (G := G) (T := T) hp
  have room : Fintype.card (Idx G T P) ≤ (8000000 * (Hierarchy.Q n)^5) * Hierarchy.classSize n := calc
    _ ≤ 2 * Fintype.card V := card_idx_le hp
    _ = 2*n := by rw [hn]
    _ ≤ 2*((4000000*(Hierarchy.Q n)^5)*Hierarchy.classSize n) := Nat.mul_le_mul_left _ sc.capacity_bounds.2.2
    _ = _ := by ring
  obtain ⟨b, hcolor, hcap⟩ := cap_colors c room
  exact ⟨b, hcap, fun {i j} hij e => hc hij ((hcolor i).symm.trans ((congrArg Prod.snd e).trans (hcolor j)))⟩

open Classical in
/-- The price identity for a partition into fibers (not an upper bound by
number of fibers times the largest fiber). -/
theorem sum_fiber_sizes {I J : Type*} [Fintype I] [Fintype J] (b : I → J) :
    (∑ j, Fintype.card {i // b i = j}) = Fintype.card I := by
  simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv b)

end
end EGSolve.Pool.InSchedule
