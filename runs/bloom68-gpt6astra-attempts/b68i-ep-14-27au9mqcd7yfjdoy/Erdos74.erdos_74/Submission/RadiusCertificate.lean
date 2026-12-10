import FormalConjecturesUtil

/-!
# Bounded-radius certificates for edge bipartization

The proof uses short walks from the root and the endpoints of deleted edges,
rather than a BFS tree. A finite enumeration of anchor colorings gives a small
nonbipartite witness after every allowed deletion history. A full branching
argument then gives a finite induced subgraph resisting the same edge budget.
-/

namespace Erdos74Aux

universe u

variable {V : Type u}

open SimpleGraph

/-- At most `k` unordered pairs can be deleted to make `G` bipartite.
The pairs need not belong to the edge set. -/
def EdgeBudget (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset (Sym2 V), D.card ≤ k ∧
    (G.deleteEdges (D : Set (Sym2 V))).IsBipartite

/-- Every assignment of two colors has a monochromatic edge with both ends in `S`. -/
def TwoColorObstruction (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ c : V → Fin 2, ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ c x = c y

private def flipColor (c : Fin 2) : Fin 2 := if c = 0 then 1 else 0

private theorem eq_flipColor_of_ne {a b : Fin 2} (h : a ≠ b) :
    b = flipColor a := by
  fin_cases a <;> fin_cases b <;> simp_all [flipColor]

private def alternateColor : ℕ → Fin 2 → Fin 2
  | 0, c => c
  | n + 1, c => alternateColor n (flipColor c)

/-- Two colors are forced along a walk once its initial color is fixed. -/
private theorem walk_color_forced {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (c : V → Fin 2)
    (hc : ∀ a ∈ p.support, ∀ b ∈ p.support, G.Adj a b → c a ≠ c b) :
    c y = alternateColor p.length (c x) := by
  induction p with
  | nil => rfl
  | @cons x z y h p ih =>
    have hcz : c z = flipColor (c x) := eq_flipColor_of_ne
      (hc x (by simp) z (by simp) h)
    have htail : ∀ a ∈ p.support, ∀ b ∈ p.support, G.Adj a b → c a ≠ c b := by
      intro a ha b hb hab
      exact hc a (by simp [ha]) b (by simp [hb]) hab
    simpa only [SimpleGraph.Walk.length_cons, alternateColor, ← hcz] using ih htail

/-- The last deleted edge of a walk leaves a short surviving suffix. -/
private theorem surviving_walk_suffix (G : SimpleGraph V) (D : Finset (Sym2 V))
    {x y : V} (p : G.Walk x y) :
    ∃ a, (a = x ∨ ∃ e ∈ D, a ∈ e) ∧
      ∃ q : (G.deleteEdges (D : Set (Sym2 V))).Walk a y, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, Or.inl rfl, .nil, le_rfl⟩
  | @cons x z y h p ih =>
    obtain ⟨a, ha, q, hq⟩ := ih
    rcases ha with haz | ha
    · subst a
      by_cases he : s(x, z) ∈ D
      · exact ⟨z, Or.inr ⟨s(x, z), he, Sym2.mem_mk_right x z⟩, q,
          hq.trans (Nat.le_succ _)⟩
      · exact ⟨x, Or.inl rfl, .cons (SimpleGraph.deleteEdges_adj.mpr ⟨h, he⟩) q,
          Nat.succ_le_succ hq⟩
    · exact ⟨a, Or.inr ha, q, hq.trans (Nat.le_succ _)⟩

/-- Removing finitely many edges leaves a bounded-radius cover by their endpoints
and the old root. No spanning tree or finiteness assumption is required. -/
theorem residual_anchor_cover (G : SimpleGraph V) (v : V) (R : ℕ)
    (hR : ∀ w, ∃ p : G.Walk v w, p.length ≤ R) (D : Finset (Sym2 V)) :
    ∃ A : Finset V, A.card ≤ 2 * D.card + 1 ∧
      ∀ w, ∃ a ∈ A, ∃ p : (G.deleteEdges (D : Set (Sym2 V))).Walk a w,
        p.length ≤ R := by
  classical
  let A := insert v (D.biUnion Sym2.toFinset)
  refine ⟨A, ?_, ?_⟩
  · have hends : (D.biUnion Sym2.toFinset).card ≤ D.card * 2 := by
      apply Finset.card_biUnion_le_card_mul
      intro e _
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    have hcard := Finset.card_insert_le v (D.biUnion Sym2.toFinset)
    dsimp [A]
    omega
  · intro w
    obtain ⟨p, hp⟩ := hR w
    obtain ⟨a, ha, q, hq⟩ := surviving_walk_suffix G D p
    refine ⟨a, ?_, q, hq.trans hp⟩
    rcases ha with rfl | ⟨e, he, hae⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨e, he, Sym2.mem_toFinset.mpr hae⟩)

/-- A nonbipartite graph covered by short walks from finitely many anchors has
a small two-color obstruction. Enumerating all anchor colorings avoids any
need to extract a shortest odd cycle. -/
theorem obstruction_of_anchor_cover (G : SimpleGraph V) (A : Finset V) (R : ℕ)
    (hcover : ∀ w, ∃ a ∈ A, ∃ p : G.Walk a w, p.length ≤ R)
    (hG : ¬ G.IsBipartite) :
    ∃ S : Finset V, S.card ≤ 2 ^ A.card * (2 * (R + 1)) ∧
      TwoColorObstruction G S := by
  classical
  have hpaths : ∀ w, ∃ a : A, ∃ p : G.Walk (a : V) w, p.length ≤ R := by
    intro w
    obtain ⟨a, ha, p, hp⟩ := hcover w
    exact ⟨⟨a, ha⟩, p, hp⟩
  choose a p hp using hpaths
  let candidate : (A → Fin 2) → V → Fin 2 :=
    fun t w => alternateColor (p w).length (t (a w))
  have hbad : ∀ t : A → Fin 2, ∃ x y, G.Adj x y ∧ candidate t x = candidate t y := by
    intro t
    by_contra ht
    apply hG
    refine ⟨SimpleGraph.Coloring.mk (candidate t) ?_⟩
    intro x y hxy heq
    exact ht ⟨x, y, hxy, heq⟩
  choose x y hxy heq using hbad
  let W : (A → Fin 2) → Finset V := fun t =>
    (p (x t)).support.toFinset ∪ (p (y t)).support.toFinset
  let S : Finset V := Finset.univ.biUnion W
  have hpath_card : ∀ w, (p w).support.toFinset.card ≤ R + 1 := by
    intro w
    calc
      (p w).support.toFinset.card ≤ (p w).support.length := List.toFinset_card_le _
      _ = (p w).length + 1 := (p w).length_support
      _ ≤ R + 1 := Nat.add_le_add_right (hp w) 1
  have hWcard : ∀ t, (W t).card ≤ 2 * (R + 1) := by
    intro t
    have hc := Finset.card_union_le (p (x t)).support.toFinset (p (y t)).support.toFinset
    have hx := hpath_card (x t)
    have hy := hpath_card (y t)
    dsimp [W]
    omega
  have hWsub (t : A → Fin 2) : W t ⊆ S := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hz⟩
  have hleft (t : A → Fin 2) : (p (x t)).support.toFinset ⊆ S := by
    intro z hz
    exact hWsub t (Finset.mem_union_left _ hz)
  have hright (t : A → Fin 2) : (p (y t)).support.toFinset ⊆ S := by
    intro z hz
    exact hWsub t (Finset.mem_union_right _ hz)
  refine ⟨S, ?_, ?_⟩
  · have hc := Finset.card_biUnion_le_card_mul Finset.univ W (2 * (R + 1))
      (fun t _ => hWcard t)
    simpa [S, Fintype.card_fun] using hc
  · intro c
    by_contra h
    have hc : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
      intro u hu w hw huw heq'
      exact h ⟨u, hu, w, hw, huw, heq'⟩
    let t : A → Fin 2 := fun z => c z
    have hxcol : c (x t) = candidate t (x t) :=
      walk_color_forced (p (x t)) c (by
        intro u hu w hw huw
        exact hc u (hleft t (List.mem_toFinset.mpr hu))
          w (hleft t (List.mem_toFinset.mpr hw)) huw)
    have hycol : c (y t) = candidate t (y t) :=
      walk_color_forced (p (y t)) c (by
        intro u hu w hw huw
        exact hc u (hright t (List.mem_toFinset.mpr hu))
          w (hright t (List.mem_toFinset.mpr hw)) huw)
    exact hc (x t) (hleft t (by simp)) (y t) (hright t (by simp))
      (hxy t) (hxcol.trans ((heq t).trans hycol.symm))

/-- Uniform size of one obstruction after at most `k` edge deletions. -/
def anchorWitnessBound (R k : ℕ) : ℕ := 2 ^ (2 * k + 1) * (2 * (R + 1))

/-- Every deletion history of allowed size admits a uniformly small obstruction. -/
theorem residual_twoColorObstruction (G : SimpleGraph V) (v : V) (R k : ℕ)
    (hR : ∀ w, ∃ p : G.Walk v w, p.length ≤ R) (hG : ¬ EdgeBudget G k)
    (D : Finset (Sym2 V)) (hD : D.card ≤ k) :
    ∃ S : Finset V, S.card ≤ anchorWitnessBound R k ∧
      TwoColorObstruction (G.deleteEdges (D : Set (Sym2 V))) S := by
  have hnot : ¬ (G.deleteEdges (D : Set (Sym2 V))).IsBipartite :=
    fun h => hG ⟨D, hD, h⟩
  obtain ⟨A, hA, hcover⟩ := residual_anchor_cover G v R hR D
  obtain ⟨S, hS, hobs⟩ := obstruction_of_anchor_cover _ A R hcover hnot
  refine ⟨S, hS.trans ?_, hobs⟩
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Enlarging the vertex set preserves a two-color obstruction. -/
theorem TwoColorObstruction.mono {G : SimpleGraph V} {S T : Finset V}
    (h : TwoColorObstruction G S) (hST : S ⊆ T) : TwoColorObstruction G T := by
  intro c
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := h c
  exact ⟨x, hST hx, y, hST hy, hxy, heq⟩

/-- A loose bound for full branching on all ordered pairs of a witness. -/
def certificateBranchBound (M : ℕ) : ℕ → ℕ
  | 0 => M
  | n + 1 => M + M * M * certificateBranchBound M n

/-- The finite branching argument, abstracted from the radius assumption.
`A` is the deletion history, and `n` is the remaining deletion budget. -/
theorem branch_twoColorObstructions (G : SimpleGraph V) (M k : ℕ)
    (hsmall : ∀ A : Finset (Sym2 V), A.card ≤ k →
      ∃ S : Finset V, S.card ≤ M ∧
        TwoColorObstruction (G.deleteEdges (A : Set (Sym2 V))) S)
    (n : ℕ) (A : Finset (Sym2 V)) (hAn : A.card + n ≤ k) :
    ∃ S : Finset V, S.card ≤ certificateBranchBound M n ∧
      ∀ D : Finset (Sym2 V), D.card ≤ n →
        TwoColorObstruction (G.deleteEdges ((A : Set (Sym2 V)) ∪ (D : Set (Sym2 V)))) S := by
  classical
  induction n generalizing A with
  | zero =>
    obtain ⟨S, hS, hobs⟩ := hsmall A (by omega)
    refine ⟨S, hS, ?_⟩
    intro D hD
    have hDz : D = ∅ := Finset.card_eq_zero.mp (by omega)
    subst D
    simpa only [Finset.coe_empty, Set.union_empty] using hobs
  | succ n ih =>
    obtain ⟨S₀, hS₀, hobs⟩ := hsmall A (by omega)
    have hchild : ∀ z : V × V, ∃ T : Finset V,
        T.card ≤ certificateBranchBound M n ∧
          ∀ D : Finset (Sym2 V), D.card ≤ n →
            TwoColorObstruction
              (G.deleteEdges ((insert s(z.1, z.2) A : Set (Sym2 V)) ∪
                (D : Set (Sym2 V)))) T := by
      intro z
      simpa only [Finset.coe_insert] using ih (insert s(z.1, z.2) A) (by
        have hi := Finset.card_insert_le s(z.1, z.2) A
        omega)
    choose T hTcard hTobs using hchild
    let S : Finset V := S₀ ∪ (S₀.product S₀).biUnion T
    have hsub₀ : S₀ ⊆ S := Finset.subset_union_left
    have hsubT (z : V × V) (hz : z ∈ S₀.product S₀) : T z ⊆ S := by
      intro w hw
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz, hw⟩)
    refine ⟨S, ?_, ?_⟩
    · calc
        S.card ≤ S₀.card + ((S₀.product S₀).biUnion T).card := Finset.card_union_le _ _
        _ ≤ S₀.card + (S₀.product S₀).card * certificateBranchBound M n :=
          Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _
            (fun z _ => hTcard z)) _
        _ = S₀.card + (S₀.card * S₀.card) * certificateBranchBound M n := by
          simp only [Finset.product_eq_sprod, Finset.card_product]
        _ ≤ M + M * M * certificateBranchBound M n :=
          Nat.add_le_add hS₀ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hS₀ hS₀))
        _ = certificateBranchBound M (n + 1) := rfl
    · intro D hD c
      obtain ⟨x, hx, y, hy, hxy, heq⟩ := hobs c
      by_cases heD : s(x, y) ∈ D
      · have hD' : (D.erase s(x, y)).card ≤ n := by
          have he := Finset.card_erase_add_one heD
          omega
        have hsets : ((insert s(x, y) A : Set (Sym2 V)) ∪
            (D.erase s(x, y) : Set (Sym2 V))) =
            ((A : Set (Sym2 V)) ∪ (D : Set (Sym2 V))) := by
          ext e
          simp only [Set.mem_union, Finset.mem_coe, Finset.mem_erase]
          by_cases he : e = s(x, y)
          · subst e
            simp [heD]
          · simp [he]
        have hres : TwoColorObstruction
            (G.deleteEdges ((A : Set (Sym2 V)) ∪ (D : Set (Sym2 V)))) (T (x, y)) := by
          simpa only [hsets] using hTobs (x, y) (D.erase s(x, y)) hD'
        exact hres.mono (hsubT (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)) c
      · refine ⟨x, hsub₀ hx, y, hsub₀ hy, ?_, heq⟩
        obtain ⟨hxyG, heA⟩ := SimpleGraph.deleteEdges_adj.mp hxy
        exact SimpleGraph.deleteEdges_adj.mpr ⟨hxyG, by simpa using And.intro heA heD⟩

/-- Ambient obstructions against all deletion sets transfer to the requested
edge-budget statement on the induced subgraph, whose edges have subtype endpoints. -/
theorem not_edgeBudget_induce_of_obstructions (G : SimpleGraph V) (S : Finset V) (k : ℕ)
    (h : ∀ D : Finset (Sym2 V), D.card ≤ k →
      TwoColorObstruction (G.deleteEdges (D : Set (Sym2 V))) S) :
    ¬ EdgeBudget (G.induce (S : Set V)) k := by
  classical
  rintro ⟨D, hD, ⟨C⟩⟩
  let D' : Finset (Sym2 V) :=
    D.image (Sym2.map (fun z : (S : Set V) => (z : V)))
  have hD' : D'.card ≤ k := (Finset.card_image_le).trans hD
  let c : V → Fin 2 := fun x => if hx : x ∈ S then C ⟨x, hx⟩ else 0
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := h D' hD' c
  obtain ⟨hxyG, heD⟩ := SimpleGraph.deleteEdges_adj.mp hxy
  have hadj : ((G.induce (S : Set V)).deleteEdges (D : Set _)).Adj
      ⟨x, hx⟩ ⟨y, hy⟩ := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxyG, ?_⟩
    intro he
    apply heD
    exact Finset.mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), he, rfl⟩
  exact C.valid hadj (by simpa [c, hx, hy] using heq)

/-- The single-witness bound is monotone in both parameters. -/
theorem anchorWitnessBound_mono {R R' k k' : ℕ} (hR : R ≤ R') (hk : k ≤ k') :
    anchorWitnessBound R k ≤ anchorWitnessBound R' k' := by
  unfold anchorWitnessBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)

/-- Increasing the allowed witness size increases the branching bound. -/
theorem certificateBranchBound_mono_size (n : ℕ) :
    Monotone (fun M => certificateBranchBound M n) := by
  intro M M' hM
  induction n with
  | zero => exact hM
  | succ n ih =>
    exact Nat.add_le_add hM (Nat.mul_le_mul (Nat.mul_le_mul hM hM) ih)

/-- Increasing the branching depth increases the branching bound. -/
theorem certificateBranchBound_mono_depth (M : ℕ) :
    Monotone (certificateBranchBound M) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact Nat.le_add_right _ _
  | succ n ih =>
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (M * M) ih) M

/-- A uniform natural-valued bound for an induced certificate resisting `k`
edge deletions in a graph with root-to-vertex walks of length at most `R`.

Explicitly, put `M = 2^(2*k+1) * (2*(R+1))` and iterate
`F(0)=M`, `F(n+1)=M+M*M*F(n)` to depth `k`. -/
def radiusCertificateBound (R k : ℕ) : ℕ :=
  certificateBranchBound (anchorWitnessBound R k) k

/-- The certificate bound is monotone in both the radius and the deletion budget. -/
theorem radiusCertificateBound_mono {R R' k k' : ℕ} (hR : R ≤ R') (hk : k ≤ k') :
    radiusCertificateBound R k ≤ radiusCertificateBound R' k' := by
  exact (certificateBranchBound_mono_size k (anchorWitnessBound_mono hR hk)).trans
    (certificateBranchBound_mono_depth (anchorWitnessBound R' k') hk)

/-- **Bounded-radius edge certificate.** If deleting at most `k` edges never
makes `G` bipartite, a uniformly bounded finite induced subgraph has the same
property. The result is stronger than the finite-graph version: no finiteness
assumption on `V` is needed. -/
theorem bounded_radius_edge_certificate (G : SimpleGraph V) (v : V) (R k : ℕ)
    (hR : ∀ w, ∃ p : G.Walk v w, p.length ≤ R) (hG : ¬ EdgeBudget G k) :
    ∃ S : Finset V, S.card ≤ radiusCertificateBound R k ∧
      ¬ EdgeBudget (G.induce (S : Set V)) k := by
  have hsmall := residual_twoColorObstruction G v R k hR hG
  obtain ⟨S, hS, hobs⟩ :=
    branch_twoColorObstructions G (anchorWitnessBound R k) k hsmall k ∅ (by simp)
  refine ⟨S, hS, not_edgeBudget_induce_of_obstructions G S k ?_⟩
  intro D hD
  simpa only [Finset.coe_empty, Set.empty_union] using hobs D hD

/-- Threshold version: failure of every deletion of fewer than `b` edges is
inherited by an induced subgraph of size at most `radiusCertificateBound R b`.
For a slightly smaller bound, use the budget version at `k = b - 1`. -/
theorem bounded_radius_edge_certificate_pos (G : SimpleGraph V) (v : V) (R b : ℕ)
    (hR : ∀ w, ∃ p : G.Walk v w, p.length ≤ R)
    (hG : ¬ EdgeBudget G (b - 1)) (_hb : 0 < b) :
    ∃ S : Finset V, S.card ≤ radiusCertificateBound R b ∧
      ¬ EdgeBudget (G.induce (S : Set V)) (b - 1) := by
  obtain ⟨S, hS, hnot⟩ := bounded_radius_edge_certificate G v R (b - 1) hR hG
  exact ⟨S, hS.trans (radiusCertificateBound_mono le_rfl (Nat.sub_le b 1)), hnot⟩

end Erdos74Aux
