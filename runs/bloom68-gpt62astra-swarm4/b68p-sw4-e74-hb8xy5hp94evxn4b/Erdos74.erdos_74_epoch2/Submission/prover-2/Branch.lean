import FormalConjecturesUtil

/-!
# Bounded witnesses for hitting short odd walks
-/

namespace Erdos74

open SimpleGraph Filter

/-- Number of vertices needed to certify that no `k` edges hit all odd walks
of length at most `r`. -/
def witnessBound (r : ℕ) : ℕ → ℕ
  | 0 => r + 1
  | k + 1 => r + 1 + r * witnessBound r k

/-- A bounded branching certificate for failure of a hitting-set condition.
An object `x` in the family has vertices `verts x` and edges `edges x`. -/
private lemma finite_obstruction {ι V B : Type*} (verts : ι → Finset V) (edges : ι → Finset B)
    (r k : ℕ) (P : ι → Prop)
    (hv : ∀ x, P x → (verts x).card ≤ r + 1) (he : ∀ x, P x → (edges x).card ≤ r)
    (h : ∀ T : Finset B, T.card ≤ k → ∃ x, P x ∧ Disjoint (edges x) T) :
    ∃ s : Finset V, s.card ≤ witnessBound r k ∧
      ∀ T : Finset B, T.card ≤ k → ∃ x, P x ∧ verts x ⊆ s ∧ Disjoint (edges x) T := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨a, ha, _⟩ := h ∅ (by simp)
    refine ⟨verts a, hv a ha, fun T hT => ?_⟩
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨a, ha, fun _ hx => hx, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha, _⟩ := h ∅ (by simp)
    have branch (e : B) : ∃ s : Finset V, s.card ≤ witnessBound r k ∧
        ∀ T : Finset B, T.card ≤ k → ∃ x, (P x ∧ e ∉ edges x) ∧ verts x ⊆ s ∧
          Disjoint (edges x) T := by
      refine ih (fun x => P x ∧ e ∉ edges x) (fun x hx => hv x hx.1) (fun x hx => he x hx.1) ?_
      intro T hT
      obtain ⟨x, hx, hdis⟩ := h (insert e T) ((Finset.card_insert_le ..).trans (by omega))
      exact ⟨x, ⟨hx, fun he' => Finset.disjoint_left.mp hdis he' (Finset.mem_insert_self ..)⟩,
        hdis.mono_right (Finset.subset_insert ..)⟩
    choose S hS hchild using branch
    refine ⟨verts a ∪ (edges a).biUnion S, ?_, ?_⟩
    · calc
        _ ≤ (verts a).card + ((edges a).biUnion S).card := Finset.card_union_le ..
        _ ≤ r+1 + ∑ e ∈ edges a, (S e).card := Nat.add_le_add (hv a ha) Finset.card_biUnion_le
        _ ≤ r+1 + ∑ _e ∈ edges a, witnessBound r k := by gcongr with e; exact hS e
        _ = r+1 + (edges a).card * witnessBound r k := by simp
        _ ≤ witnessBound r (k+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (he a ha)) _
    · intro T hT
      by_cases hd : Disjoint (edges a) T
      · exact ⟨a, ha, Finset.subset_union_left, hd⟩
      obtain ⟨e, hea, heT⟩ := Finset.not_disjoint_iff.mp hd
      have hc : (T.erase e).card ≤ k := by rw [Finset.card_erase_of_mem heT]; omega
      obtain ⟨x, ⟨hx, hex⟩, hsub, hdis⟩ := hchild e (T.erase e) hc
      refine ⟨x, hx, hsub.trans (fun v hv' => Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e, hea, hv'⟩)), Finset.disjoint_left.mpr ?_⟩
      intro b hbx hbT
      exact Finset.disjoint_left.mp hdis hbx (Finset.mem_erase.mpr ⟨fun heq => hex (heq ▸ hbx), hbT⟩)

/-- If every bounded vertex sample can be made bipartite by deleting at most
`k` edges, then there is one global set of at most `k` edges meeting every odd
closed walk of length at most `r`. -/
theorem localToShort {V : Type*} (G : SimpleGraph V) (r k : ℕ)
    (h : ∀ s : Finset V, s.card ≤ witnessBound r k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ((G.deleteEdges (E : Set (Sym2 V))).induce (s : Set V)).Colorable 2) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ v (p : (G.deleteEdges (E : Set (Sym2 V))).Walk v v), p.length ≤ r → Even p.length := by
  classical
  by_contra hno
  push Not at hno
  let I := Σ v : V, G.Walk v v
  let verts : I → Finset V := fun x => x.2.support.toFinset
  let edges : I → Finset (Sym2 V) := fun x => x.2.edges.toFinset
  let P : I → Prop := fun x => x.2.length ≤ r ∧ ¬ Even x.2.length
  have hv : ∀ x, P x → (verts x).card ≤ r+1 := by
    intro x hx
    calc _ ≤ x.2.support.length := List.toFinset_card_le _
         _ ≤ r+1 := by rw [Walk.length_support]; exact Nat.add_le_add_right hx.1 1
  have he : ∀ x, P x → (edges x).card ≤ r := by
    intro x hx
    calc _ ≤ x.2.edges.length := List.toFinset_card_le _
         _ ≤ r := by rw [Walk.length_edges]; exact hx.1
  have hbad (T : Finset (Sym2 V)) (hT : T.card ≤ k) : ∃ x, P x ∧ Disjoint (edges x) T := by
    obtain ⟨v, p, plen, hp⟩ := hno T hT
    let q := p.mapLe (G.deleteEdges_le (↑T : Set (Sym2 V)))
    refine ⟨⟨v,q⟩, ?_, ?_⟩
    · change q.length ≤ r ∧ ¬ Even q.length
      simpa [q, Walk.length_mapLe] using And.intro plen hp
    · apply Finset.disjoint_left.mpr
      intro e he'
      have hem : e ∈ p.edges := by
        simpa [edges, q, Walk.edges_mapLe_eq_edges] using he'
      have := p.edges_subset_edgeSet hem
      rw [edgeSet_deleteEdges] at this
      exact this.2
  obtain ⟨s, hs, hobs⟩ := finite_obstruction verts edges r k P hv he hbad
  obtain ⟨T, hTk, hcol⟩ := h s hs
  obtain ⟨⟨v, p⟩, hp, hsub, hdis⟩ := hobs T hTk
  have hpT : ∀ e ∈ p.edges, e ∉ (T : Set (Sym2 V)) := by
    intro e he'
    apply Finset.disjoint_left.mp hdis
    exact List.mem_toFinset.mpr he'
  let q := p.toDeleteEdges (↑T : Set _) hpT
  have hqs : ∀ v ∈ q.support, v ∈ (s : Set V) := by
    intro v hv'
    apply hsub
    exact List.mem_toFinset.mpr (by simpa [q, Walk.toDeleteEdges] using hv')
  have hEven := two_colorable_iff_forall_loop_even.mp hcol _ (q.induce (s : Set V) hqs)
  apply hp.2
  have hindlen : (q.induce (s : Set V) hqs).length = q.length := by
    rw [← Walk.length_map (f := (Embedding.induce _).toHom) (p := q.induce (s : Set V) hqs),
      Walk.map_induce]
    rfl
  simpa [hindlen, q, Walk.toDeleteEdges] using hEven

private lemma slow_exists (r : ℕ → ℕ) (n : ℕ) : ∃ i : ℕ, n ≤ max i (witnessBound (r i) i) :=
  ⟨n, le_max_left ..⟩

/-- A divergent function chosen small at the finite-certificate scales. -/
noncomputable def slowFunction (r : ℕ → ℕ) (n : ℕ) : ℕ := Nat.find (slow_exists r n)

theorem slowFunction_le (r : ℕ → ℕ) (i n : ℕ) (hn : n ≤ witnessBound (r i) i) :
    slowFunction r n ≤ i := Nat.find_min' _ (hn.trans (le_max_right ..))

theorem tendsto_slowFunction (r : ℕ → ℕ) : Tendsto (slowFunction r) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  let M (i : ℕ) := max i (witnessBound (r i) i)
  refine ⟨(Finset.range k).sup M + 1, ?_⟩
  intro n hn
  by_contra! hlt
  have h₁ : n ≤ M (slowFunction r n) := Nat.find_spec (slow_exists r n)
  have h₂ : M (slowFunction r n) ≤ (Finset.range k).sup M :=
    Finset.le_sup (f := M) (Finset.mem_range.mpr hlt)
  omega

end Erdos74
