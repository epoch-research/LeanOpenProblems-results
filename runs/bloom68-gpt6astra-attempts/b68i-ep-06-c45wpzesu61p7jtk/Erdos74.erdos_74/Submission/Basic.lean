import FormalConjecturesUtil

/-! Auxiliary graph invariants used in the counterexample to Erdős 74. -/

open SimpleGraph

namespace E74

universe u
variable {V : Type u}

/-- Every closed walk up to the indicated length has even length. -/
def ShortEven (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (v : V) (w : G.Walk v v), w.length ≤ L → Even w.length

/-- An edge-deletion bound on every finite set of vertices. -/
def CutBudget (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ s : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f s.card ∧
    ((G.deleteEdges (E : Set (Sym2 V))).induce (s : Set V)).IsBipartite

/-- The endpoints of a finite edge set, including endpoints of nonedges if present. -/
noncomputable def endpoints (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

/-- The closed radius-`r` neighborhood of a finite vertex set. -/
def vicinity (G : SimpleGraph V) (r : ℕ) (Z : Finset V) : Set V :=
  {v | ∃ z ∈ Z, ∃ w : G.Walk z v, w.length ≤ r}

lemma mem_endpoints {F : Finset (Sym2 V)} {v : V} :
    v ∈ endpoints F ↔ ∃ e ∈ F, v ∈ e := by
  classical
  simp [endpoints]

lemma endpoints_card (F : Finset (Sym2 V)) : (endpoints F).card ≤ 2 * F.card := by
  classical
  calc
    (endpoints F).card ≤ ∑ e ∈ F, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := by
      apply Finset.sum_le_sum
      intro e he
      rw [Sym2.card_toFinset]
      split <;> omega
    _ = 2 * F.card := by simp [Nat.mul_comm]

lemma endpoints_mono {E F : Finset (Sym2 V)} (h : E ⊆ F) :
    endpoints E ⊆ endpoints F := by
  intro v hv
  obtain ⟨e, he, hv⟩ := mem_endpoints.mp hv
  exact mem_endpoints.mpr ⟨e, h he, hv⟩

lemma left_mem_endpoints {F : Finset (Sym2 V)} {v w : V} (h : s(v,w) ∈ F) :
    v ∈ endpoints F := mem_endpoints.mpr ⟨_, h, by simp⟩

lemma right_mem_endpoints {F : Finset (Sym2 V)} {v w : V} (h : s(v,w) ∈ F) :
    w ∈ endpoints F := mem_endpoints.mpr ⟨_, h, by simp⟩

lemma ShortEven.mono_length {G : SimpleGraph V} {L M : ℕ}
    (h : ShortEven G L) (hML : M ≤ L) : ShortEven G M :=
  fun v w hw => h v w (hw.trans hML)

lemma ShortEven.of_le {G H : SimpleGraph V} {L : ℕ}
    (h : ShortEven G L) (hHG : H ≤ G) : ShortEven H L := by
  intro v w hw
  simpa using h v (w.map (.ofLE hHG)) (by simpa using hw)

lemma ShortEven.induce {G : SimpleGraph V} {L : ℕ}
    (h : ShortEven G L) (s : Set V) : ShortEven (G.induce s) L := by
  intro v w hw
  let φ : G.induce s →g G := (Embedding.induce s).toHom
  have hl : (w.map φ).length = w.length := Walk.length_map φ w
  have hh := h v.val (w.map φ) (hl ▸ hw)
  exact hl ▸ hh

lemma shortEven_of_bipartite {G : SimpleGraph V} (h : G.IsBipartite) (L : ℕ) :
    ShortEven G L := by
  intro v w _
  exact (two_colorable_iff_forall_loop_even.mp h) v w

end E74
