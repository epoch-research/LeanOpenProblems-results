import Submission.BSCyclic

/-! Incidence lemmas for deleting vertices and cycle edges. -/
namespace EG184

lemma covered_on {V A : Finset ℕ} {E B : Edges} (h : On V E)
    (hcov : ∀ ⦃a b⦄, a ∈ A → s(a,b) ∈ E → s(a,b) ∈ B) : On (V \ A) (E \ B) := by
  intro a b hab
  obtain ⟨he, hout⟩ := Finset.mem_sdiff.mp hab
  obtain ⟨ha, hb, hne⟩ := h he
  refine ⟨Finset.mem_sdiff.mpr ⟨ha, fun haA => hout (hcov haA he)⟩,
    Finset.mem_sdiff.mpr ⟨hb, ?_⟩, hne⟩
  rw [Sym2.eq_swap (a := a) (b := b)] at he hout
  exact fun hbA => hout (hcov hbA he)

lemma peel {V S : Finset ℕ} {E : Edges} {d : ℕ} (h : On V E) (hS : S ⊆ V)
    (hd : ∀ x ∈ S, (nbr V E x).card ≤ d) :
    ∃ B ⊆ E, Cost B (d * S.card) ∧ ∀ ⦃a b⦄, a ∈ S → s(a,b) ∈ E → s(a,b) ∈ B := by
  let star (x : ℕ) := (nbr V E x).image fun y => s(x,y)
  have hsub : S.biUnion star ⊆ ind V E := by
    intro e he
    obtain ⟨x, hx, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hyV, hxy⟩ := mem_nbr.mp hy
    exact mem_ind.mpr ⟨hxy, hS hx, hyV⟩
  refine ⟨S.biUnion star, hsub.trans (Finset.filter_subset _ _), (cost_edges _).mono ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact Finset.card_biUnion_le_card_mul S star d fun x hx =>
      Finset.card_image_le.trans (hd x hx)
  · intro a b ha hab
    exact Finset.mem_biUnion.mpr ⟨a, ha,
      Finset.mem_image_of_mem _ (mem_nbr.mpr ⟨(h hab).2.1, hab⟩)⟩

/-- Entry `i` is joined to its successor, wrapping back to the first entry. -/
private lemma cycle_step {p : List ℕ} (hpos : 0 < p.length) (i : Fin p.length) :
    s(p.get i, p[(i.val + 1) % p.length]'(Nat.mod_lt _ hpos)) ∈ ce p := by
  rw [← BS.edges_eq_ce, List.mem_toFinset, List.mem_iff_getElem]
  refine ⟨i.val, by simp [cyclicEdges], ?_⟩
  simp [cyclicEdges, List.getElem_rotate]

lemma cycle_decreases {p : List ℕ} {V : Finset ℕ} {E : Edges} (h : On V E)
    (hn : p.Nodup) (hl : 3 ≤ p.length) (he : ce p ⊆ E) {x : ℕ} (hx : x ∈ p) :
    (nbr V (E \ ce p) x).card < (nbr V E x).card := by
  obtain ⟨i, hi⟩ := (hn.getEquiv p).surjective ⟨x, hx⟩
  have hix : p.get i = x := congrArg Subtype.val hi
  have hxy := cycle_step (p := p) (by omega) i
  rw [hix] at hxy
  have hsub : nbr V (E \ ce p) x ⊆ nbr V E x := by
    intro y hy
    obtain ⟨hyV, hyE⟩ := mem_nbr.mp hy
    exact mem_nbr.mpr ⟨hyV, Finset.sdiff_subset hyE⟩
  apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
  exact ⟨_, mem_nbr.mpr ⟨(h (he hxy)).2.1, he hxy⟩,
    fun hy => (Finset.mem_sdiff.mp (mem_nbr.mp hy).2).2 hxy⟩

lemma cycle_nonempty {p : List ℕ} (hl : 3 ≤ p.length) : (ce p).Nonempty :=
  ⟨_, cycle_step (p := p) (by omega) ⟨0, by omega⟩⟩

lemma local_nbr {V T : Finset ℕ} {E : Edges} {x : ℕ} (h : On V E) (hx : x ∈ T)
    (hN : nbr V E x ⊆ T) : nbr T (ind T E) x = nbr V E x := by
  ext y
  constructor
  · intro hy
    have he := (mem_ind.mp (mem_nbr.mp hy).2).1
    exact mem_nbr.mpr ⟨(h he).2.1, he⟩
  · intro hy
    exact mem_nbr.mpr ⟨hN hy, mem_ind.mpr ⟨(mem_nbr.mp hy).2, hx, hN hy⟩⟩

end EG184
