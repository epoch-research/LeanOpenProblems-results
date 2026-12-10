import Submission.DenseTypes

/-!
# Dense cells from a maximum-potential partition

We count ordered edges. At weight `k`, joining two disjoint parts changes the
integer potential by twice `k` times their cross-edge count minus twice the
product of their sizes. Optimality under both splits and merges gives the two
opposite cut inequalities needed below.
-/

open SimpleGraph Finset
open scoped Classical

namespace EGDense

variable {V : Type*}

private theorem cross_eq_sum_nb (G : SimpleGraph V) (s t : Finset V) :
    cross G s t = ∑ x ∈ s, (nb G t x).card := by
  simp only [cross, nb, card_filter, sum_product]

private theorem cross_symm (G : SimpleGraph V) (s t : Finset V) :
    cross G s t = cross G t s := by
  have := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) s t

private theorem cross_union_left (G : SimpleGraph V) {a d : Finset V}
    (h : Disjoint a d) (t : Finset V) :
    cross G (a ∪ d) t = cross G a t + cross G d t := by
  simp only [cross_eq_sum_nb, sum_union h]

private theorem cross_union_right (G : SimpleGraph V) (t : Finset V) {a d : Finset V}
    (h : Disjoint a d) : cross G t (a ∪ d) = cross G t a + cross G t d := by
  rw [cross_symm G t, cross_union_left G h, cross_symm G a t, cross_symm G d t]

private noncomputable def weight (G : SimpleGraph V) (k : ℕ) (s : Finset V) : ℤ :=
  (k : ℤ) * cross G s s - (s.card : ℤ) ^ 2

private theorem weight_empty (G : SimpleGraph V) (k : ℕ) : weight G k ∅ = 0 := by
  simp [weight, cross]

private theorem weight_union (G : SimpleGraph V) (k : ℕ) {a d : Finset V}
    (h : Disjoint a d) : weight G k (a ∪ d) = weight G k a + weight G k d +
      2 * ((k : ℤ) * cross G a d - (a.card : ℤ) * d.card) := by
  simp only [weight, cross_union_left G h, cross_union_right G _ h, cross_symm G d a,
    card_union_of_disjoint h, Nat.cast_add]
  ring

private abbrev value {s : Finset V} (w : Finset V → ℤ) (P : Finpartition s) : ℤ :=
  ∑ c ∈ P.parts, w c

/- Removing or adjoining a part exposes the common remainder in a local
comparison. An empty part contributes zero but is never stored in a partition. -/

private theorem removePart (w : Finset V → ℤ) {s c : Finset V} (P : Finpartition s)
    (hc : c ∈ P.parts) : ∃ (t : Finset V) (R : Finpartition t),
      R.parts = P.parts.erase c ∧ Disjoint c t ∧ c ∪ t = s ∧
        value w P = w c + value w R := by
  let r := P.parts.erase c
  refine ⟨r.sup id, P.ofSubset (erase_subset c P.parts) rfl, rfl,
    supIndep_iff_disjoint_erase.mp P.supIndep c hc, ?_, (add_sum_erase _ w hc).symm⟩
  change id c ⊔ r.sup id = s
  rw [← sup_insert]
  simpa only [r, insert_erase hc] using P.sup_parts

private theorem addPart (w : Finset V → ℤ) (hw : w ∅ = 0) {s c u : Finset V}
    (P : Finpartition s) (hd : Disjoint c s) (hu : c ∪ s = u) :
    ∃ Q : Finpartition u, value w Q = w c + value w P := by
  subst u
  obtain rfl | hc := eq_or_ne c ∅
  · refine ⟨P.copy (empty_union s).symm, ?_⟩
    change value w P = w ∅ + value w P
    rw [hw, zero_add]
  · have hn : c ∉ P.parts := fun h ↦ hc (hd.eq_bot_of_le (P.le h))
    refine ⟨P.extend hc hd.symm (union_comm s c), ?_⟩
    exact sum_insert hn

private theorem split_le (w : Finset V → ℤ) (hw : w ∅ = 0) {s c a d : Finset V}
    (P : Finpartition s) (hmax : ∀ Q : Finpartition s, value w Q ≤ value w P)
    (hc : c ∈ P.parts) (had : Disjoint a d) (he : a ∪ d = c) : w a + w d ≤ w c := by
  obtain ⟨t, R, -, hct, hct', hp⟩ := removePart w P hc
  rw [← he, disjoint_union_left] at hct
  obtain ⟨R', hr'⟩ := addPart w hw R hct.2 rfl
  have hu : a ∪ (d ∪ t) = s := by rw [← union_assoc, he, hct']
  obtain ⟨Q, hq⟩ := addPart w hw R' (disjoint_union_right.mpr ⟨had, hct.1⟩) hu
  have h := hmax Q
  rw [hq, hr', hp] at h
  omega

private theorem merge_le (w : Finset V → ℤ) (hw : w ∅ = 0) {s c d : Finset V}
    (P : Finpartition s) (hmax : ∀ Q : Finpartition s, value w Q ≤ value w P)
    (hc : c ∈ P.parts) (hd : d ∈ P.parts) (hcd : c ≠ d) : w (c ∪ d) ≤ w c + w d := by
  obtain ⟨t, R, hR, hct, hct', hp⟩ := removePart w P hc
  have hd' : d ∈ R.parts := by rw [hR]; exact mem_erase.mpr ⟨hcd.symm, hd⟩
  obtain ⟨r, T, -, hdr, hdr', hr⟩ := removePart w R hd'
  rw [← hdr', disjoint_union_right] at hct
  have hu : (c ∪ d) ∪ r = s := by rw [union_assoc, hdr', hct']
  obtain ⟨Q, hq⟩ := addPart w hw T (disjoint_union_left.mpr ⟨hct.2, hdr⟩) hu
  have h := hmax Q
  rw [hq, hp, hr] at h
  omega

/-- In a maximizing partition, cuts inside a part have density at least `1/k`
(in division-free form) and cuts between distinct parts have density at most `1/k`. -/
private theorem exists_stable_partition (G : SimpleGraph V) (k : ℕ) (s : Finset V) :
    ∃ P : Finpartition s,
      (∀ c ∈ P.parts, ∀ a ⊆ c, a.card * (c \ a).card ≤ k * cross G a (c \ a)) ∧
      (∀ c ∈ P.parts, ∀ d ∈ P.parts, c ≠ d → k * cross G c d ≤ c.card * d.card) := by
  let w := weight G k
  obtain ⟨P, _, hP⟩ := exists_max_image (univ : Finset (Finpartition s)) (value w) univ_nonempty
  have hmax : ∀ Q : Finpartition s, value w Q ≤ value w P := fun Q ↦ hP Q (mem_univ _)
  refine ⟨P, ?_, ?_⟩
  · intro c hc a ha
    have H := split_le w (weight_empty G k) P hmax hc disjoint_sdiff (union_sdiff_of_subset ha)
    have W := weight_union G k (disjoint_sdiff : Disjoint a (c \ a))
    rw [union_sdiff_of_subset ha] at W
    dsimp only [w] at H
    have : (a.card : ℤ) * (c \ a).card ≤ (k : ℤ) * cross G a (c \ a) := by linarith only [H, W]
    exact_mod_cast this
  · intro c hc d hd hcd
    have H := merge_le w (weight_empty G k) P hmax hc hd hcd
    have W := weight_union G k (a := c) (d := d) (P.disjoint hc hd hcd)
    dsimp only [w] at H
    have : (k : ℤ) * cross G c d ≤ (c.card : ℤ) * d.card := by linarith only [H, W]
    exact_mod_cast this

/-- The weighted sum of degrees out of `c` is at most `|c| * |V|` by the
merge inequalities. Bound the internal ordered edges by `|c|²`, then cancel `|c|`. -/
private theorem part_degree_bound [Fintype V] (G : SimpleGraph V) (k δ : ℕ)
    (P : Finpartition (univ : Finset V)) (hδ : ∀ x, δ ≤ G.degree x)
    (hmerge : ∀ c ∈ P.parts, ∀ d ∈ P.parts, c ≠ d → k * cross G c d ≤ c.card * d.card)
    {c : Finset V} (hc : c ∈ P.parts) : k * δ ≤ k * c.card + Fintype.card V := by
  have hdeg : c.card * δ ≤ cross G c univ := by
    rw [cross_eq_sum_nb]
    calc
      c.card * δ = ∑ _x ∈ c, δ := by simp
      _ ≤ ∑ x ∈ c, (nb G univ x).card := sum_le_sum fun x _ ↦ by
        simpa only [degree, neighborFinset_eq_filter, nb] using hδ x
  have hrest : ∑ d ∈ P.parts.erase c, k * cross G c d ≤ c.card * Fintype.card V := calc
    _ ≤ ∑ d ∈ P.parts.erase c, c.card * d.card := sum_le_sum fun d hd ↦
      hmerge c hc d (mem_of_mem_erase hd) (ne_of_mem_erase hd).symm
    _ ≤ ∑ d ∈ P.parts, c.card * d.card := sum_le_sum_of_subset (erase_subset _ _)
    _ = _ := by rw [← mul_sum, P.sum_card_parts, card_univ]
  have htot : cross G c univ = ∑ d ∈ P.parts, cross G c d :=
    Rel.card_interedges_finpartition_right G.Adj c P
  apply Nat.le_of_mul_le_mul_left (c := c.card) _ (P.nonempty_of_mem_parts hc).card_pos
  calc
    c.card * (k * δ) = k * (c.card * δ) := by ac_rfl
    _ ≤ k * cross G c univ := Nat.mul_le_mul_left k hdeg
    _ = k * cross G c c + ∑ d ∈ P.parts.erase c, k * cross G c d := by
      rw [htot, ← add_sum_erase P.parts (cross G c) hc, mul_add, mul_sum]
    _ ≤ k * (c.card * c.card) + c.card * Fintype.card V :=
      Nat.add_le_add (Nat.mul_le_mul_left k (G.card_interedges_le_mul c c)) hrest
    _ = c.card * (k * c.card + Fintype.card V) := by ring

/-- The cells exist already for `2 ≤ b`; no lower bound on the graph order is needed. -/
theorem exists_cellData_of_card_le [Fintype V] (G : SimpleGraph V) (b : ℕ) (hb : 2 ≤ b)
    (hhi : Fintype.card V ≤ b ^ 100) (hdeg : ∀ v : V, b ^ 98 ≤ G.degree v) :
    Nonempty (CellData G b) := by
  obtain ⟨P, hsplit, hmerge⟩ := exists_stable_partition G (b ^ 3) univ
  have hbpos : 0 < b := by omega
  have hk : 0 < b ^ 3 := pow_pos hbpos _
  have hN : Fintype.card V ≤ b ^ 3 * b ^ 97 := by rw [← pow_add]; exact hhi
  have hsize (c : Finset V) (hc : c ∈ P.parts) : b ^ 97 ≤ c.card := by
    have h : b ^ 3 * b ^ 98 ≤ b ^ 3 * (c.card + b ^ 97) := calc
      _ ≤ b ^ 3 * c.card + Fintype.card V := part_degree_bound G _ _ P hdeg hmerge hc
      _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_left hN _
    have h' := Nat.le_of_mul_le_mul_left h hk
    have htwo : b ^ 97 + b ^ 97 ≤ b ^ 98 := by
      rw [← Nat.mul_two, pow_succ b 97]
      exact Nat.mul_le_mul_left _ hb
    omega
  have hcount : P.parts.card ≤ b ^ 3 := by
    apply Nat.le_of_mul_le_mul_right (c := b ^ 97) _ (pow_pos hbpos _)
    calc
      P.parts.card * b ^ 97 = ∑ _c ∈ P.parts, b ^ 97 := by simp
      _ ≤ ∑ c ∈ P.parts, c.card := sum_le_sum hsize
      _ = Fintype.card V := P.sum_card_parts
      _ ≤ _ := hN
  have hlocal (c : Finset V) (hc : c ∈ P.parts) (x : V) (hx : x ∈ c) :
      b ^ 93 ≤ (nb G c x).card := by
    have hs : {x} ⊆ c := singleton_subset_iff.mpr hx
    have hcut := hsplit c hc {x} hs
    simp only [card_sdiff_of_subset hs, card_singleton, one_mul, cross_eq_sum_nb, sum_singleton]
      at hcut
    have hlt := (Nat.pow_lt_pow_right (a := b) (m := 96) (n := 97) hb (by decide)).trans_le
      (hsize c hc)
    have hnum : b ^ 3 * b ^ 93 ≤ c.card - 1 := by
      rw [← pow_add]; change b ^ 96 ≤ c.card - 1; omega
    have hsub : nb G (c \ {x}) x ⊆ nb G c x := filter_subset_filter _ sdiff_subset
    exact (Nat.le_of_mul_le_mul_left (hnum.trans hcut) hk).trans (card_le_card hsub)
  -- Inject the actual parts into the allowed labels. Only labels in the image
  -- have a nonempty fiber.
  let e : P.parts ↪ Fin (b ^ 4) := P.parts.equivFin.toEmbedding.trans
    (Fin.castLEEmb (hcount.trans (Nat.pow_le_pow_right hbpos (by decide))))
  let part (x : V) : P.parts := ⟨P.part x, P.part_mem.mpr (mem_univ _)⟩
  let lab (x : V) := e (part x)
  have hf (c : P.parts) : fiber lab (e c) = c.val := by
    ext x
    rw [mem_fiber]
    change e (part x) = e c ↔ x ∈ c.val
    rw [e.injective.eq_iff, Subtype.ext_iff]
    exact P.part_eq_iff_mem c.property
  refine ⟨{ lab := lab, deg := ?_, expand := ?_ }⟩
  · intro x
    change b ^ 93 ≤ (nb G (fiber lab (e (part x))) x).card
    rw [hf]
    exact hlocal _ (part x).property x (P.mem_part (mem_univ x))
  · intro i a ha
    by_cases hi : ∃ c : P.parts, e c = i
    · obtain ⟨c, rfl⟩ := hi
      rw [hf] at ha ⊢
      exact hsplit _ c.property a ha
    · have he : fiber lab i = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hi ⟨part x, (mem_fiber lab x i).mp hx⟩
      simp [he]

/-- Dense-cell existence in the stated large-`b` size window. -/
theorem exists_cellData [Fintype V] (G : SimpleGraph V) (b : ℕ) (hb : 1000 ≤ b)
    (_hlo : b ^ 99 ≤ Fintype.card V) (hhi : Fintype.card V ≤ b ^ 100)
    (hdeg : ∀ v : V, b ^ 98 ≤ G.degree v) : Nonempty (CellData G b) :=
  exists_cellData_of_card_le G b (by omega) hhi hdeg

end EGDense
