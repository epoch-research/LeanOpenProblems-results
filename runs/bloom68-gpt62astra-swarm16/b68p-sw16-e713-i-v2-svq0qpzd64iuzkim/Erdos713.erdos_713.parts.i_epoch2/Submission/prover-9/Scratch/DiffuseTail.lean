import FormalConjecturesUtil

/-! # A finite local codegree tail

Inside the neighborhood of a fixed vertex, count the pairs `(z, S)` such
that `S` is an `h`-subset of the neighborhood and all its vertices see `z`.
The host need not be bipartite. In particular the diagonal `z = u` is included.
-/

namespace Erdos713.Diffuse

open SimpleGraph Finset

/-- Label a bipartite graph's vertices by distinct numbers, using opposite copies of the
label type for the two colors. Isolated vertices can be put on either side. -/
theorem bipartite_isContained_completeBipartite {A : Type*} [Fintype A]
    {H : SimpleGraph A} (hH : H.IsBipartite) :
    H ⊑ completeBipartiteGraph (Fin (Fintype.card A)) (Fin (Fintype.card A)) := by
  classical
  obtain ⟨s, t, hst⟩ := hH.exists_isBipartiteWith
  let e := Fintype.equivFin A
  let f (x : A) : Fin (Fintype.card A) ⊕ Fin (Fintype.card A) :=
    if x ∈ s then Sum.inl (e x) else Sum.inr (e x)
  have hlabel (x : A) : Sum.elim id id (f x) = e x := by
    by_cases hx : x ∈ s <;> simp [f, hx]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro x y hxy
    rcases hst.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hny : y ∉ s := Set.disjoint_right.mp hst.disjoint hy
      simp [f, hx, hny]
    · have hnx : x ∉ s := Set.disjoint_right.mp hst.disjoint hx
      simp [f, hy, hnx]
  · intro x y hxy
    apply e.injective
    exact (hlabel x).symm.trans ((congrArg (Sum.elim id id) hxy).trans (hlabel y))

/-- Excluding a finite bipartite `H` excludes the balanced biclique with
`Fintype.card A` vertices on each side. -/
theorem completeBipartite_free_of_bipartite_free {A V : Type*} [Fintype A]
    {H : SimpleGraph A} {G : SimpleGraph V} (hH : H.IsBipartite) (hf : H.Free G) :
    (completeBipartiteGraph (Fin (Fintype.card A)) (Fin (Fintype.card A))).Free G :=
  fun hKG ↦ hf ((bipartite_isContained_completeBipartite hH).trans hKG)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The local codegree, including the diagonal (where it equals the degree). -/
abbrev codegree (u z : V) : ℕ := Fintype.card (G.commonNeighbors u z)

/-- The full threshold set of vertices, with no restriction `z ≠ u`. -/
def heavy (u : V) (k : ℕ) : Finset V := univ.filter fun z ↦ k ≤ codegree G u z

@[simp] theorem mem_heavy {u z : V} {k : ℕ} : z ∈ heavy G u k ↔ k ≤ codegree G u z := by
  simp [heavy]

/-- Every `s`-set `S` has at most `t - 1` common neighbors in a `K_{s,t}`-free graph. -/
theorem common_neighbor_cap {s t : ℕ} (hf : (completeBipartiteGraph (Fin s) (Fin t)).Free G)
    {S T : Finset V} (hS : S.card = s) (hST : ∀ z ∈ T, S ⊆ G.neighborFinset z) :
    T.card ≤ t - 1 := by
  by_contra! hlt
  obtain ⟨U, hUT, hU⟩ := exists_subset_card_eq (s := T) (n := t) (by omega)
  refine hf (completeBipartiteGraph_isContained_iff.mpr ⟨S, U, by simpa using hS,
    by simpa using hU, ?_⟩)
  intro x hx z hz
  exact ((G.mem_neighborFinset z x).mp (hST z (hUT hz) hx)).symm

/-- A finset version of the codegree. -/
theorem codegree_eq_card_inter [DecidableEq V] (u z : V) :
    codegree G u z = (G.neighborFinset u ∩ G.neighborFinset z).card := by
  calc
    _ = (G.commonNeighbors u z).toFinset.card := (Set.toFinset_card _).symm
    _ = _ := by
      congr 1
      ext x
      simp [mem_commonNeighbors]

/-- Double count incidences of vertices with `h`-subsets of `N(u)`. This also
works if the two forbidden class sizes are unequal. -/
theorem sum_choose_codegree_le {h t : ℕ}
    (hf : (completeBipartiteGraph (Fin h) (Fin t)).Free G) (u : V) :
    ∑ z, (codegree G u z).choose h ≤ (t - 1) * (G.degree u).choose h := by
  classical
  let L := (G.neighborFinset u).powersetCard h
  let r (z : V) (S : Finset V) : Prop := S ⊆ G.neighborFinset z
  have hA (z : V) : L.bipartiteAbove r z = (G.neighborFinset u ∩ G.neighborFinset z).powersetCard h := by
    ext S
    simp only [L, r, mem_bipartiteAbove, mem_powersetCard, subset_inter_iff]
    tauto
  have hB (S : Finset V) (hs : S ∈ L) : (univ.bipartiteBelow r S).card ≤ t - 1 :=
    common_neighbor_cap G hf (mem_powersetCard.mp hs).2 (fun z hz ↦ ((mem_bipartiteBelow r).mp hz).2)
  calc
    _ = ∑ z ∈ (univ : Finset V), (L.bipartiteAbove r z).card := by
      simp only [hA, card_powersetCard, codegree_eq_card_inter]
    _ = ∑ S ∈ L, (univ.bipartiteBelow r S).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _ ∈ L, (t - 1) := sum_le_sum hB
    _ = _ := by simp [L, Nat.mul_comm]

/-- The binomial tail, in division-free form (thus valid for *every* `k`). -/
theorem heavy_mul_choose_le {h : ℕ} (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G)
    (u : V) (k : ℕ) : (heavy G u k).card * k.choose h ≤ (h - 1) * (G.degree u).choose h := by
  calc
    _ = ∑ _ ∈ heavy G u k, k.choose h := by simp
    _ ≤ ∑ z ∈ heavy G u k, (codegree G u z).choose h :=
      sum_le_sum fun _ hz ↦ Nat.choose_le_choose h ((mem_heavy G).mp hz)
    _ ≤ ∑ z, (codegree G u z).choose h := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ ≤ _ := sum_choose_codegree_le G hf u

/-- The exact upper bound on the heavy fiber as a natural-number quotient. -/
theorem heavy_card_le_div {h k : ℕ} (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G)
    (hk : h ≤ k) (u : V) :
    (heavy G u k).card ≤ (h - 1) * (G.degree u).choose h / k.choose h :=
  (Nat.le_div_iff_mul_le (Nat.choose_pos hk)).mpr (heavy_mul_choose_le G hf u k)

/-- Multiplying the binomial tail by `h!` on both sides cancels the factorial
loss. The falling factorial at `k` is at least `(k + 1 - h)^h`. -/
theorem heavy_mul_pow_sub_le {h : ℕ} (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G)
    (u : V) (k : ℕ) : (heavy G u k).card * (k + 1 - h)^h ≤ (h - 1) * (G.degree u)^h := by
  calc
    _ ≤ (heavy G u k).card * k.descFactorial h :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial k h)
    _ = ((heavy G u k).card * k.choose h) * h.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ ((h - 1) * (G.degree u).choose h) * h.factorial :=
      Nat.mul_le_mul_right _ (heavy_mul_choose_le G hf u k)
    _ = (h - 1) * (G.degree u).descFactorial h := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

/-- A denominator-free polynomial tail in terms of any bound on maximum degree. -/
theorem heavy_mul_pow_le {h Δ k : ℕ} (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G)
    (hd : G.maxDegree ≤ Δ) (hk : 2 * h ≤ k) (u : V) :
    (heavy G u k).card * (k / 2)^h ≤ h * Δ^h := by
  calc
    _ ≤ (heavy G u k).card * (k + 1 - h)^h :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) h)
    _ ≤ (h - 1) * (G.degree u)^h := heavy_mul_pow_sub_le G hf u k
    _ ≤ _ := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_left ((G.degree_le_maxDegree u).trans hd) h)

end Erdos713.Diffuse
