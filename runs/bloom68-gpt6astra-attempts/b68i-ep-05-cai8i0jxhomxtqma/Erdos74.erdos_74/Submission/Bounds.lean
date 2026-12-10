import Submission.Basic

/-!
Bounds and restriction lemmas for small edge bipartizations.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- Small bipartizations are inherited by graphs with fewer edges. -/
lemma SmallBipartizations.mono {G H : SimpleGraph V} {M : ℕ → ℕ}
    (h : SmallBipartizations G M) (hHG : H ≤ G) : SmallBipartizations H M := by
  intro A t ht hA hAt
  let B : G.Subgraph :=
    { verts := A.verts
      Adj := A.Adj
      adj_sub := fun hxy => hHG (A.adj_sub hxy)
      edge_vert := A.edge_vert
      symm := A.symm }
  exact h B t ht hA hAt

/-- Small bipartizations are inherited by a subgraph viewed on its own vertex set. -/
lemma SmallBipartizations.coe {G : SimpleGraph V} {M : ℕ → ℕ}
    (h : SmallBipartizations G M) (A : G.Subgraph) : SmallBipartizations A.coe M := by
  intro B t ht hB hBt
  let C : G.Subgraph := A.coeSubgraph B
  have hC : C.verts.Finite := hB.image (Subtype.val : A.verts → V)
  have hcard : C.verts.ncard = B.verts.ncard :=
    Set.ncard_image_of_injective B.verts Subtype.val_injective
  obtain ⟨E, hE, hEf, hEb, hEt⟩ := h C t ht hC (hcard.trans_le hBt)
  let f : Sym2 A.verts → Sym2 V := Sym2.map Subtype.val
  have hf : Function.Injective f := Sym2.map.injective Subtype.val_injective
  let F : Set (Sym2 A.verts) := f ⁻¹' E
  have hCE : C.edgeSet = f '' B.edgeSet := Subgraph.edgeSet_map A.hom B
  have hF : F ⊆ B.edgeSet := by
    intro e he
    have he' : f e ∈ f '' B.edgeSet := hCE ▸ hE he
    obtain ⟨e', he', heq⟩ := he'
    exact hf heq ▸ he'
  have hFf : F.Finite := hEf.preimage hf.injOn
  have hFcard : F.ncard ≤ E.ncard :=
    Set.ncard_le_ncard_of_injOn f (fun _ he => he) hf.injOn hEf
  let ψ : (B.deleteEdges F).coe →g (C.deleteEdges E).coe :=
    { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
      map_rel' := by
        intro x y hxy
        exact ⟨⟨x.val, y.val, hxy.1, rfl, rfl⟩, hxy.2⟩ }
  exact ⟨F, hF, hFf, Colorable.of_hom ψ hEb, hFcard.trans_lt hEt⟩

/-- The size threshold used in the multiscale argument. -/
def witnessBound (t : ℕ) : ℕ := 2 ^ (64 * t ^ 2)

lemma witnessBound_mono : Monotone witnessBound := by
  intro s t hst
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hst 2))

lemma le_witnessBound (t : ℕ) : t ≤ witnessBound t := by
  have ht : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
  exact (Nat.lt_two_pow_self (n := t)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega : t ≤ 64 * t ^ 2))

lemma witnessBound_tendsto : Filter.Tendsto witnessBound Filter.atTop Filter.atTop := by
  exact Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun t ht => ht.trans (le_witnessBound t)⟩

lemma exists_le_witnessBound_succ (n : ℕ) : ∃ k : ℕ, n ≤ witnessBound (k + 1) :=
  ⟨n, (Nat.le_succ n).trans (le_witnessBound (n + 1))⟩

/-- A slowly growing budget, the inverse of the shifted size threshold. -/
noncomputable def slowBudget (n : ℕ) : ℕ := Nat.find (exists_le_witnessBound_succ n)

lemma slowBudget_spec (n : ℕ) : n ≤ witnessBound (slowBudget n + 1) :=
  Nat.find_spec (exists_le_witnessBound_succ n)

lemma slowBudget_lt {n t : ℕ} (ht : 0 < t) (h : n ≤ witnessBound t) :
    slowBudget n < t := by
  have hle : slowBudget n ≤ t - 1 :=
    Nat.find_min' (exists_le_witnessBound_succ n) (by simpa [Nat.sub_add_cancel ht] using h)
  omega

lemma slowBudget_tendsto : Filter.Tendsto slowBudget Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro k
  refine ⟨witnessBound k + 1, ?_⟩
  intro n hn
  by_contra hkn
  have hsmall : slowBudget n + 1 ≤ k := by omega
  have hle := (slowBudget_spec n).trans (witnessBound_mono hsmall)
  omega

/-- A finite-subgraph deletion budget of `slowBudget` gives the required small bipartizations. -/
lemma smallBipartizations_of_slowBudget {G : SimpleGraph V}
    (h : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ slowBudget A.verts.ncard) :
    SmallBipartizations G witnessBound := by
  intro A t ht hA hAt
  obtain ⟨E, hE, hEf, hEb, hEc⟩ := h A hA
  exact ⟨E, hE, hEf, hEb, hEc.trans_lt (slowBudget_lt ht hAt)⟩

end Erdos74Proof
