import Submission.Subdivision
import Submission.LowerBound

/-!
# Upper Bound Reductions for Rooted Bipartite Blowups

This file establishes:
1. Color-preserving copies `F.HasColorCopy t G c` of `F.blowup t` in 2-colored host graphs `(G, c)`.
2. The Bipartite Cut Lemma (`exists_bipSubgraph_card_edgeFinset`): every graph `H` on `Fin n` has a
   bipartite spanning subgraph with at least half its edges.
3. The $K$-Almost-Regular Subgraph Reduction (`hasExponentUpperBound_of_almostRegular`): reduces
   `F.HasExponentUpperBound t (1 + ε)` to finding a color-preserving copy of `F.blowup t` in any
   2-colored bipartite graph on `Fin m` with degrees in `[δ, K * δ]` where `δ ≥ C₀ * m ^ ε`.
4. The Kang–Kim–Liu Densification Upper Bound (`hasExponentUpperBound_densify` and
   `hasExponentUpperBound_densifyIter`).
5. The base star graph `starRooted : RootedBipartiteGraph 2 1` ($K_{1,2}$ with 2 leaf roots) and
   the upper bound for `starRooted.densifyIter d` (covering all integer densities $\rho = m \ge 2$).
-/

open SimpleGraph Finset

namespace Erdos571

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- The canonical 2-coloring of `F.blowup t` inherited from `F.color`. -/
def blowupColor (t : ℕ) : Fin r ⊕ (Fin t × Fin a) → Bool
  | Sum.inl i => F.color (Sum.inl i)
  | Sum.inr ku => F.color (Sum.inr ku.2)

lemma blowup_valid_color (t : ℕ) {x y : Fin r ⊕ (Fin t × Fin a)}
    (hadj : (F.blowup t).Adj x y) :
    F.blowupColor t x ≠ F.blowupColor t y := by
  cases x with
  | inl i =>
    cases y with
    | inl j => exact False.elim hadj
    | inr kv => exact F.valid_color hadj
  | inr ku =>
    cases y with
    | inl j => exact F.valid_color hadj
    | inr kv => exact F.valid_color hadj.2

/-- A 2-colored graph `(G, c)` on vertex type `V` contains a color-preserving copy of `F.blowup t`
if there is an injective graph homomorphism `φ : F.blowup t → G` such that
`c (φ x) = F.blowupColor t x` for all `x`. -/
def HasColorCopy (t : ℕ) {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∃ φ : Fin r ⊕ (Fin t × Fin a) ↪ V,
    (∀ x y, (F.blowup t).Adj x y → G.Adj (φ x) (φ y)) ∧
    (∀ x, c (φ x) = F.blowupColor t x)

lemma not_free_of_hasColorCopy {t : ℕ} {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (h : F.HasColorCopy t G c) :
    ¬ (F.blowup t).Free G := by
  rcases h with ⟨φ, hadj, _⟩
  intro hfree
  exact hfree ⟨{
    toHom := ⟨φ, fun hxy => hadj _ _ hxy⟩
    injective' := φ.injective
  }⟩

lemma hasColorCopy_map {t : ℕ} {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    {cU : U → Bool} {cV : V → Bool} (f : U ↪ V)
    (hadj : ∀ u₁ u₂, G.Adj u₁ u₂ → H.Adj (f u₁) (f u₂))
    (hcol : ∀ u, cV (f u) = cU u)
    (hcopy : F.HasColorCopy t G cU) :
    F.HasColorCopy t H cV := by
  rcases hcopy with ⟨φ, hφ_adj, hφ_col⟩
  refine ⟨φ.trans f, ?_, ?_⟩
  · intro x y hxy
    exact hadj (φ x) (φ y) (hφ_adj x y hxy)
  · intro x
    change cV (f (φ x)) = F.blowupColor t x
    rw [hcol, hφ_col]

/-- Upper bound property for color-preserving copies of `F.blowup t` with exponent `α`. -/
def HasExponentUpperBound (t : ℕ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n → Bool),
      (∀ u v, G.Adj u v → c u ≠ c v) →
      ¬ F.HasColorCopy t G c →
      (#G.edgeFinset : ℝ) ≤ C * (n : ℝ) ^ α

end RootedBipartiteGraph

/- ### Section 2: Bipartite Cut Lemma -/

/-- Spanning bipartite subgraph of `H` induced by a 2-coloring `c : V → Bool`. -/
def bipSubgraph {V : Type*} (H : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ h => ⟨H.symm.symm _ _ h.1, h.2.symm⟩⟩
  loopless := ⟨fun v h => H.loopless.irrefl v h.1⟩

instance {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) :
    DecidableRel (bipSubgraph H c).Adj := fun u v => by
  dsimp [bipSubgraph]
  infer_instance

lemma bipSubgraph_valid_color {V : Type*} (H : SimpleGraph V) (c : V → Bool) {u v : V}
    (hadj : (bipSubgraph H c).Adj u v) : c u ≠ c v :=
  hadj.2

lemma bipSubgraph_le {V : Type*} (H : SimpleGraph V) (c : V → Bool) :
    bipSubgraph H c ≤ H :=
  fun _ _ h => h.1

/-- Flipping the color of vertex `u` in `c : Fin n → Bool`. -/
def flipColorAt {n : ℕ} (u : Fin n) (c : Fin n → Bool) : Fin n → Bool :=
  Function.update c u (!c u)

lemma flipColorAt_involutive {n : ℕ} (u : Fin n) :
    Function.Involutive (flipColorAt u) := by
  intro c
  ext x
  dsimp [flipColorAt]
  by_cases h : x = u
  · subst h; simp
  · simp [h]

lemma card_colorings_diff_eq_same {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    #(univ.filter (fun c : Fin n → Bool => c u ≠ c v)) =
      #(univ.filter (fun c : Fin n → Bool => c u = c v)) := by
  refine Finset.card_bij (fun c _ => flipColorAt u c) ?_ ?_ ?_
  · intro c hc
    rw [mem_filter] at hc ⊢
    refine ⟨mem_univ _, ?_⟩
    have hcu : flipColorAt u c u = !c u := by simp [flipColorAt]
    have hcv : flipColorAt u c v = c v := by simp [flipColorAt, hne.symm]
    rw [hcu, hcv]
    cases h1 : c u <;> cases h2 : c v <;> simp_all
  · intro c₁ _ c₂ _ heq
    have := congrArg (flipColorAt u) heq
    rwa [flipColorAt_involutive u c₁, flipColorAt_involutive u c₂] at this
  · intro c hc
    rw [mem_filter] at hc
    refine ⟨flipColorAt u c, ?_, flipColorAt_involutive u c⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hcu : flipColorAt u c u = !c u := by simp [flipColorAt]
    have hcv : flipColorAt u c v = c v := by simp [flipColorAt, hne.symm]
    rw [hcu, hcv, hc.2]
    cases c v <;> simp

lemma two_mul_card_colorings_diff {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    2 * #(univ.filter (fun c : Fin n → Bool => c u ≠ c v)) = Fintype.card (Fin n → Bool) := by
  have hpart : #(univ.filter (fun c : Fin n → Bool => c u = c v)) +
      #(univ.filter (fun c : Fin n → Bool => c u ≠ c v)) = #(univ : Finset (Fin n → Bool)) :=
    Finset.card_filter_add_card_filter_not (fun c : Fin n → Bool => c u = c v)
  rw [← card_colorings_diff_eq_same hne, card_univ] at hpart
  omega

/-- Every graph `H` on `Fin n` has a 2-coloring `c : Fin n → Bool` such that the bipartite
subgraph `bipSubgraph H c` contains at least half the edges of `H`. -/
lemma exists_bipSubgraph_card_edgeFinset {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∃ c : Fin n → Bool, #H.edgeFinset ≤ 2 * #(bipSubgraph H c).edgeFinset := by
  have hedge_cut : ∀ e ∈ H.edgeFinset,
      2 * #(univ.filter (fun c : Fin n → Bool => e ∈ (bipSubgraph H c).edgeFinset)) =
        Fintype.card (Fin n → Bool) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj : H.Adj u v := mem_edgeFinset.mp he
    have hne : u ≠ v := H.ne_of_adj hadj
    have hfilt : (univ.filter (fun c : Fin n → Bool => s(u, v) ∈ (bipSubgraph H c).edgeFinset)) =
        univ.filter (fun c : Fin n → Bool => c u ≠ c v) := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_edgeFinset]
      change H.Adj u v ∧ c u ≠ c v ↔ c u ≠ c v
      exact and_iff_right hadj
    rw [hfilt]
    exact two_mul_card_colorings_diff hne
  have hsum : ∑ c : Fin n → Bool, 2 * #(bipSubgraph H c).edgeFinset =
      ∑ _c : Fin n → Bool, #H.edgeFinset := by
    rw [← mul_sum]
    have hswap : (∑ c : Fin n → Bool, #(bipSubgraph H c).edgeFinset) =
        ∑ e ∈ H.edgeFinset, #(univ.filter (fun c : Fin n → Bool => e ∈ (bipSubgraph H c).edgeFinset)) := by
      have hsub : ∀ c : Fin n → Bool, (bipSubgraph H c).edgeFinset =
          H.edgeFinset.filter (fun e => e ∈ (bipSubgraph H c).edgeFinset) := by
        intro c
        ext e
        simp only [mem_filter]
        exact ⟨fun he => ⟨edgeFinset_mono (bipSubgraph_le H c) he, he⟩, fun h => h.2⟩
      calc (∑ c : Fin n → Bool, #(bipSubgraph H c).edgeFinset)
        _ = ∑ c : Fin n → Bool, ∑ e ∈ H.edgeFinset,
              (if e ∈ (bipSubgraph H c).edgeFinset then 1 else 0) := by
            refine sum_congr rfl (fun c _ => ?_)
            conv_lhs => rw [hsub c]
            rw [card_filter]
        _ = ∑ e ∈ H.edgeFinset, ∑ c : Fin n → Bool,
              (if e ∈ (bipSubgraph H c).edgeFinset then 1 else 0) := sum_comm
        _ = ∑ e ∈ H.edgeFinset,
              #(univ.filter (fun c : Fin n → Bool => e ∈ (bipSubgraph H c).edgeFinset)) := by
            refine sum_congr rfl (fun e _ => ?_)
            rw [card_filter]
    rw [hswap, mul_sum]
    calc (∑ e ∈ H.edgeFinset, 2 * #(univ.filter (fun c : Fin n → Bool => e ∈ (bipSubgraph H c).edgeFinset)))
      _ = ∑ _e ∈ H.edgeFinset, Fintype.card (Fin n → Bool) :=
          sum_congr rfl (fun e he => hedge_cut e he)
      _ = #H.edgeFinset * Fintype.card (Fin n → Bool) := by simp
      _ = ∑ _c : Fin n → Bool, #H.edgeFinset := by simp [mul_comm]
  rcases Finset.exists_le_of_sum_le univ_nonempty (le_of_eq hsum.symm) with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- `F.HasExponentUpperBound t α` implies the upper bound `extremalNumber n (F.blowupFin t) ≤ C' * n ^ α`. -/
lemma extremalNumber_upper_bound_of_hasExponentUpperBound {t : ℕ} {α : ℝ}
    (h : F.HasExponentUpperBound t α) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ n : ℕ, (extremalNumber n (F.blowupFin t) : ℝ) ≤ C' * (n : ℝ) ^ α := by
  rcases h with ⟨C, hC_pos, hC⟩
  refine ⟨2 * C, by positivity, fun n => ?_⟩
  rcases F.blowupFin_iso t with ⟨iso⟩
  rw [← SimpleGraph.extremalNumber_congr_right iso]
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  conv_lhs => rw [← hcard]
  rw [SimpleGraph.extremalNumber_le_iff_of_nonneg (F.blowup t) (by positivity)]
  intro H _ hfree
  rcases exists_bipSubgraph_card_edgeFinset H with ⟨c, hcard_le⟩
  have hnot_copy : ¬ F.HasColorCopy t (bipSubgraph H c) c := by
    intro hcopy
    apply F.not_free_of_hasColorCopy hcopy
    rintro ⟨f⟩
    exact hfree ⟨{
      toHom := (SimpleGraph.Hom.ofLE (bipSubgraph_le H c)).comp f.toHom
      injective' := f.injective
    }⟩
  have hbip_bound := hC n (bipSubgraph H c) c (fun _ _ hadj => hadj.2) hnot_copy
  have hreal_le : (#H.edgeFinset : ℝ) ≤ 2 * (#(bipSubgraph H c).edgeFinset : ℝ) := by
    exact_mod_cast hcard_le
  linarith

end RootedBipartiteGraph

/- ### Section 3: Almost-Regular Subgraph Reduction -/

/-- Spanning subgraph of `G` retaining only edges with both endpoints in `S`. -/
def restrictGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    DecidableRel (restrictGraph G S).Adj := fun u v => by
  dsimp [restrictGraph]
  infer_instance

lemma restrictGraph_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    restrictGraph G S ≤ G :=
  fun _ _ h => h.1

lemma restrictGraph_mono {n : ℕ} (G : SimpleGraph (Fin n)) {S₁ S₂ : Finset (Fin n)}
    (hsub : S₁ ⊆ S₂) : restrictGraph G S₁ ≤ restrictGraph G S₂ :=
  fun _ _ h => ⟨h.1, hsub h.2.1, hsub h.2.2⟩

lemma restrictGraph_univ_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (restrictGraph G univ).edgeFinset = G.edgeFinset := by
  ext e
  induction e using Sym2.ind with | _ x y =>
  simp only [mem_edgeFinset]
  change (G.Adj x y ∧ x ∈ univ ∧ y ∈ univ) ↔ G.Adj x y
  simp

lemma restrictGraph_neighborFinset_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u : Fin n) :
    (restrictGraph G S).neighborFinset u ⊆ S := by
  intro v hv
  rw [mem_neighborFinset] at hv
  exact hv.2.2

lemma restrictGraph_degree_le_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u : Fin n) :
    (restrictGraph G S).degree u ≤ #S := by
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card (restrictGraph_neighborFinset_subset G S u)

lemma restrictGraph_degree_eq_zero_of_not_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) {u : Fin n} (hu : u ∉ S) :
    (restrictGraph G S).degree u = 0 := by
  rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_neighborFinset] at hv
  exact hu hv.2.1

lemma sum_restrictGraph_degree_eq_twice_card_edges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ∑ u ∈ S, (restrictGraph G S).degree u = 2 * #(restrictGraph G S).edgeFinset := by
  rw [← (restrictGraph G S).sum_degrees_eq_twice_card_edges]
  refine sum_subset (subset_univ S) (fun u _ hu => ?_)
  exact restrictGraph_degree_eq_zero_of_not_mem G S hu

lemma two_mul_card_restrictGraph_edgeFinset_le_sq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    2 * #(restrictGraph G S).edgeFinset ≤ #S * #S := by
  rw [← sum_restrictGraph_degree_eq_twice_card_edges]
  calc ∑ u ∈ S, (restrictGraph G S).degree u
    _ ≤ ∑ _u ∈ S, #S := sum_le_sum (fun u _ => restrictGraph_degree_le_card G S u)
    _ = #S * #S := by simp

lemma card_restrictGraph_edgeFinset_erase_add_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) (v : Fin n) :
    #(restrictGraph G (S.erase v)).edgeFinset + (restrictGraph G S).degree v =
      #(restrictGraph G S).edgeFinset := by
  rw [← (restrictGraph G S).card_incidenceFinset_eq_degree v]
  have h1 : (restrictGraph G (S.erase v)).edgeFinset =
      (restrictGraph G S).edgeFinset.filter (fun e => v ∉ e) := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    rw [mem_filter, mem_edgeFinset, mem_edgeFinset, Sym2.mem_iff, not_or]
    change (G.Adj x y ∧ x ∈ S.erase v ∧ y ∈ S.erase v) ↔
      (G.Adj x y ∧ x ∈ S ∧ y ∈ S) ∧ ¬v = x ∧ ¬v = y
    simp only [mem_erase]
    tauto
  have h2 : (restrictGraph G S).incidenceFinset v =
      (restrictGraph G S).edgeFinset.filter (fun e => v ∈ e) := by
    ext e
    rw [mem_filter, mem_edgeFinset, incidenceFinset, Set.mem_toFinset, incidenceSet]
    rfl
  rw [h1, h2, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun e => v ∈ e)

/-- Partition of a finite set `S` into `p` parts each of size at most `#S / p + 1`. -/
lemma exists_balanced_partition {α : Type*} [DecidableEq α] (S : Finset α) {p : ℕ} (hp : 0 < p) :
    ∃ g : α → Fin p, ∀ r : Fin p, #(S.filter (fun x => g x = r)) ≤ #S / p + 1 := by
  have hcard : Fintype.card S = #S := Fintype.card_coe S
  let e : S ≃ Fin #S := Fintype.equivFinOfCardEq hcard
  let g : α → Fin p := fun x =>
    if hx : x ∈ S then ⟨(e ⟨x, hx⟩).val % p, Nat.mod_lt _ hp⟩ else ⟨0, hp⟩
  refine ⟨g, fun r => ?_⟩
  let q : α → Fin (#S / p + 1) := fun x =>
    if hx : x ∈ S then
      ⟨(e ⟨x, hx⟩).val / p, Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt (e ⟨x, hx⟩).isLt))⟩
    else ⟨0, Nat.succ_pos _⟩
  have hinj : Set.InjOn q (S.filter (fun x => g x = r)) := by
    intro x₁ hx₁ x₂ hx₂ hq
    simp only [mem_coe, mem_filter] at hx₁ hx₂
    have hmod₁ : (e ⟨x₁, hx₁.1⟩).val % p = r.val := by
      have := congrArg Fin.val hx₁.2
      simpa [g, hx₁.1] using this
    have hmod₂ : (e ⟨x₂, hx₂.1⟩).val % p = r.val := by
      have := congrArg Fin.val hx₂.2
      simpa [g, hx₂.1] using this
    have hdiv : (e ⟨x₁, hx₁.1⟩).val / p = (e ⟨x₂, hx₂.1⟩).val / p := by
      have := congrArg Fin.val hq
      simpa [q, hx₁.1, hx₂.1] using this
    have hval : (e ⟨x₁, hx₁.1⟩).val = (e ⟨x₂, hx₂.1⟩).val := by
      calc (e ⟨x₁, hx₁.1⟩).val
        _ = p * ((e ⟨x₁, hx₁.1⟩).val / p) + (e ⟨x₁, hx₁.1⟩).val % p := (Nat.div_add_mod _ _).symm
        _ = p * ((e ⟨x₂, hx₂.1⟩).val / p) + (e ⟨x₂, hx₂.1⟩).val % p := by rw [hdiv, hmod₁, hmod₂]
        _ = (e ⟨x₂, hx₂.1⟩).val := Nat.div_add_mod _ _
    have heq := e.injective (Fin.ext hval)
    exact congrArg Subtype.val heq
  calc #(S.filter (fun x => g x = r))
    _ = #((S.filter (fun x => g x = r)).image q) := (card_image_of_injOn hinj).symm
    _ ≤ #(univ : Finset (Fin (#S / p + 1))) := card_le_card (subset_univ _)
    _ = #S / p + 1 := by simp

/-- Transporting `restrictGraph G S` to `SimpleGraph (Fin #S)` via `equivFinOfCardEq`. -/
noncomputable def inducedFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin #S) :=
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  G.comap (fun i => (e i).val)

noncomputable def inducedFinEmbed {n : ℕ} (S : Finset (Fin n)) : Fin #S ↪ Fin n :=
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  e.toEmbedding.trans (Function.Embedding.subtype _)

lemma inducedFinGraph_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (i j : Fin #S) :
    (inducedFinGraph G S).Adj i j ↔ G.Adj (inducedFinEmbed S i) (inducedFinEmbed S j) :=
  Iff.rfl

noncomputable instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    DecidableRel (inducedFinGraph G S).Adj := fun i j => by
  rw [inducedFinGraph_adj_iff]
  infer_instance

lemma inducedFinGraph_degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (i : Fin #S) :
    (inducedFinGraph G S).degree i = (restrictGraph G S).degree (inducedFinEmbed S i) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine Finset.card_bij (fun j _ => inducedFinEmbed S j) ?_ ?_ ?_
  · intro j hj
    rw [mem_neighborFinset] at hj ⊢
    exact ⟨hj, (e i).property, (e j).property⟩
  · intro j₁ _ j₂ _ heq
    exact (inducedFinEmbed S).injective heq
  · intro v hv
    rw [mem_neighborFinset] at hv
    let j : Fin #S := e.symm ⟨v, hv.2.2⟩
    have hj_eq : inducedFinEmbed S j = v := by
      change (e (e.symm ⟨v, hv.2.2⟩)).val = v
      simp
    refine ⟨j, ?_, hj_eq⟩
    rw [mem_neighborFinset, inducedFinGraph_adj_iff, hj_eq]
    exact hv.1

lemma card_inducedFinGraph_edgeFinset_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    #(inducedFinGraph G S).edgeFinset = #(restrictGraph G S).edgeFinset := by
  have h2 : 2 * #(inducedFinGraph G S).edgeFinset = 2 * #(restrictGraph G S).edgeFinset := by
    rw [← (inducedFinGraph G S).sum_degrees_eq_twice_card_edges,
      ← sum_restrictGraph_degree_eq_twice_card_edges G S]
    let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    refine Finset.sum_bij (fun i _ => inducedFinEmbed S i) ?_ ?_ ?_ ?_
    · intro i _
      exact (e i).property
    · intro i₁ _ i₂ _ heq
      exact (inducedFinEmbed S).injective heq
    · intro v hv
      refine ⟨e.symm ⟨v, hv⟩, mem_univ _, ?_⟩
      change (e (e.symm ⟨v, hv⟩)).val = v
      simp
    · intro i _
      exact inducedFinGraph_degree_eq G S i
  omega

lemma card_restrictGraph_edgeFinset_le_add_biUnion {n p : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S B₁ : Finset (Fin n)) (g : Fin n → Fin p) :
    #(restrictGraph G S).edgeFinset ≤
      #(restrictGraph G (S \ B₁)).edgeFinset +
        ∑ r : Fin p, #(restrictGraph G (B₁ ∪ S.filter (fun x => g x = r))).edgeFinset := by
  have hsub : (restrictGraph G S).edgeFinset ⊆
      (restrictGraph G (S \ B₁)).edgeFinset ∪
        univ.biUnion (fun r : Fin p =>
          (restrictGraph G (B₁ ∪ S.filter (fun x => g x = r))).edgeFinset) := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset] at he
    rcases he with ⟨hadj, hxS, hyS⟩
    rw [mem_union, mem_biUnion]
    by_cases hxB : x ∈ B₁
    · right
      refine ⟨g y, mem_univ _, ?_⟩
      rw [mem_edgeFinset]
      exact ⟨hadj, mem_union_left _ hxB, mem_union_right _ (mem_filter.mpr ⟨hyS, rfl⟩)⟩
    · by_cases hyB : y ∈ B₁
      · right
        refine ⟨g x, mem_univ _, ?_⟩
        rw [mem_edgeFinset]
        exact ⟨hadj, mem_union_right _ (mem_filter.mpr ⟨hxS, rfl⟩), mem_union_left _ hyB⟩
      · left
        rw [mem_edgeFinset]
        exact ⟨hadj, mem_sdiff.mpr ⟨hxS, hxB⟩, mem_sdiff.mpr ⟨hyS, hyB⟩⟩
  calc #(restrictGraph G S).edgeFinset
    _ ≤ #((restrictGraph G (S \ B₁)).edgeFinset ∪
          univ.biUnion (fun r : Fin p =>
            (restrictGraph G (B₁ ∪ S.filter (fun x => g x = r))).edgeFinset)) :=
        card_le_card hsub
    _ ≤ #(restrictGraph G (S \ B₁)).edgeFinset +
          #(univ.biUnion (fun r : Fin p =>
            (restrictGraph G (B₁ ∪ S.filter (fun x => g x = r))).edgeFinset)) :=
        card_union_le _ _
    _ ≤ #(restrictGraph G (S \ B₁)).edgeFinset +
          ∑ r : Fin p, #(restrictGraph G (B₁ ∪ S.filter (fun x => g x = r))).edgeFinset :=
        Nat.add_le_add_left card_biUnion_le _

/-- Pruning vertices of degree `≤ E / (4 * m)` from `S'` while preserving at least `E / 4` edges. -/
lemma exists_pruned_finset_aux {n m E : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm_pos : 0 < m) (hE_pos : 0 < E) :
    ∀ (k : ℕ) (S'' : Finset (Fin n)), #S'' = k → k ≤ m →
      m * E + E * k ≤ 4 * m * #(restrictGraph G S'').edgeFinset →
      ∃ S_reg : Finset (Fin n), S_reg ⊆ S'' ∧ 0 < #S_reg ∧
        ∀ u ∈ S_reg, E / (4 * m) + 1 ≤ (restrictGraph G S_reg).degree u := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S'' hk_card hk_le_m hinv
    have hE_pos_edges : m * E ≤ 4 * m * #(restrictGraph G S'').edgeFinset := by omega
    have hS''_pos : 0 < #S'' := by
      by_contra! h0
      have heq0 : #S'' = 0 := by omega
      have h2 := two_mul_card_restrictGraph_edgeFinset_le_sq G S''
      rw [heq0] at h2
      have : #(restrictGraph G S'').edgeFinset = 0 := by omega
      rw [this] at hE_pos_edges
      nlinarith
    by_cases hall : ∀ u ∈ S'', E / (4 * m) + 1 ≤ (restrictGraph G S'').degree u
    · exact ⟨S'', Subset.rfl, hS''_pos, hall⟩
    · push Not at hall
      rcases hall with ⟨v, hv_mem, hv_deg⟩
      have hv_deg_le : 4 * m * (restrictGraph G S'').degree v ≤ E := by
        have h1 : (restrictGraph G S'').degree v ≤ E / (4 * m) := by omega
        have h2 : 4 * m * (E / (4 * m)) ≤ E := Nat.mul_div_le E (4 * m)
        nlinarith
      have herase_eq := card_restrictGraph_edgeFinset_erase_add_degree G S'' v
      have hk_pos : 0 < k := hk_card ▸ hS''_pos
      have herase_card : #(S''.erase v) = k - 1 := by
        rw [card_erase_of_mem hv_mem, hk_card]
      have herase_inv : m * E + E * (k - 1) ≤ 4 * m * #(restrictGraph G (S''.erase v)).edgeFinset := by
        have hEk : E * k = E * (k - 1) + E := by
          conv_lhs => rw [← Nat.sub_add_cancel hk_pos]
          ring
        nlinarith
      rcases ih (k - 1) (Nat.sub_lt hk_pos Nat.one_pos) (S''.erase v) herase_card (by omega) herase_inv with
        ⟨S_reg, hS_reg_sub, hS_reg_pos, hS_reg_deg⟩
      exact ⟨S_reg, hS_reg_sub.trans (erase_subset v S''), hS_reg_pos, hS_reg_deg⟩

/-- Extraction of a $16p$-almost-regular vertex subset `S_reg` from a graph `G` with
`#G.edgeFinset ≥ C * n ^ (1 + ε)` by strong induction on `#S`. -/
lemma exists_almostRegular_finset_aux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε C : ℝ} (hε₀ : 0 < ε) {p : ℕ} (hp : 4 ≤ p)
    (hp_eps : (4 : ℝ) ≤ ((p : ℝ) / 2) ^ ε) (hC_p : (2 * p : ℝ) ≤ C) :
    ∀ (m : ℕ) (S : Finset (Fin n)), #S = m → 0 < m →
      C * (m : ℝ) ^ (1 + ε) ≤ (#(restrictGraph G S).edgeFinset : ℝ) →
      ∃ (S_reg : Finset (Fin n)) (δ : ℕ),
        0 < #S_reg ∧
        (∀ u ∈ S_reg, δ ≤ (restrictGraph G S_reg).degree u ∧
          (restrictGraph G S_reg).degree u ≤ 16 * p * δ) ∧
        (C / 4) * (#S_reg : ℝ) ^ ε ≤ (δ : ℝ) := by
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < 2 * p := by positivity
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hS_card hm_pos hS_edge
    obtain ⟨E, hE_eq⟩ : ∃ E, #(restrictGraph G S).edgeFinset = E := ⟨_, rfl⟩
    have hE_real : C * (m : ℝ) ^ (1 + ε) ≤ (E : ℝ) := hE_eq ▸ hS_edge
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hE_pos_real : (0 : ℝ) < (E : ℝ) := by
      have : (0 : ℝ) < C * (m : ℝ) ^ (1 + ε) := by positivity
      linarith
    have hE_pos : 0 < E := Nat.cast_pos.mp hE_pos_real
    -- Step 1: Show `4 * p ≤ m`
    have hm_ge_4p : 4 * p ≤ m := by
      have h2E_le : 2 * E ≤ m * m := by
        rw [← hS_card, ← hE_eq]
        exact two_mul_card_restrictGraph_edgeFinset_le_sq G S
      have h2E_real : 2 * (E : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast h2E_le
      have hm_pow_ge : (m : ℝ) ≤ (m : ℝ) ^ (1 + ε) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        calc (m : ℝ)
          _ = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one (m : ℝ)).symm
          _ ≤ (m : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      have h2Cm : 2 * C * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
        calc 2 * C * (m : ℝ)
          _ ≤ 2 * C * (m : ℝ) ^ (1 + ε) := by nlinarith
          _ ≤ 2 * (E : ℝ) := by linarith
          _ ≤ (m : ℝ) * (m : ℝ) := h2E_real
      have h2C_le_m : 2 * C ≤ (m : ℝ) := le_of_mul_le_mul_right h2Cm hm_real_pos
      have h4p_real : ((4 * p : ℕ) : ℝ) ≤ (m : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h4p_real
    -- Step 2: Bound high-degree vertices `B₁`
    obtain ⟨B₁, hB₁_eq⟩ : ∃ B₁, S.filter (fun u => 4 * p * E < m * (restrictGraph G S).degree u) = B₁ :=
      ⟨_, rfl⟩
    have hB₁_sub : B₁ ⊆ S := hB₁_eq ▸ filter_subset _ S
    have hB₁_card : 2 * p * #B₁ ≤ m := by
      have hsum_B₁ : m * ∑ u ∈ B₁, (restrictGraph G S).degree u ≤ 2 * m * E := by
        have hle : ∑ u ∈ B₁, (restrictGraph G S).degree u ≤ 2 * E := by
          rw [← hE_eq, ← sum_restrictGraph_degree_eq_twice_card_edges G S]
          exact sum_le_sum_of_subset hB₁_sub
        nlinarith
      have hsum_lower : #B₁ * (4 * p * E) ≤ ∑ u ∈ B₁, m * (restrictGraph G S).degree u := by
        calc #B₁ * (4 * p * E)
          _ = ∑ _u ∈ B₁, 4 * p * E := by simp
          _ ≤ ∑ u ∈ B₁, m * (restrictGraph G S).degree u := by
              refine sum_le_sum (fun u hu => ?_)
              rw [← hB₁_eq] at hu
              exact le_of_lt (mem_filter.mp hu).2
      rw [← mul_sum] at hsum_lower
      have hmul : (2 * p * #B₁) * (2 * E) ≤ m * (2 * E) := by nlinarith
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    -- Step 3: Case split on whether `S \ B₁` retains at least `E / 2` edges
    by_cases hS'_edges : E ≤ 2 * #(restrictGraph G (S \ B₁)).edgeFinset
    · -- Type 1: Prune low-degree vertices from `S' = S \ B₁`
      obtain ⟨S', hS'_eq⟩ : ∃ S', S \ B₁ = S' := ⟨_, rfl⟩
      have hS'_sub : S' ⊆ S := hS'_eq ▸ sdiff_subset
      have hS'_le_m : #S' ≤ m := hS_card ▸ card_le_card hS'_sub
      have hinv_init : m * E + E * #S' ≤ 4 * m * #(restrictGraph G S').edgeFinset := by
        have h1 : E ≤ 2 * #(restrictGraph G S').edgeFinset := hS'_eq ▸ hS'_edges
        nlinarith
      rcases exists_pruned_finset_aux G hm_pos hE_pos #S' S' rfl hS'_le_m hinv_init with
        ⟨S_reg, hS_reg_sub, hS_reg_pos, hS_reg_deg⟩
      obtain ⟨δ, hδ_eq⟩ : ∃ δ, E / (4 * m) + 1 = δ := ⟨_, rfl⟩
      refine ⟨S_reg, δ, hS_reg_pos, ?_, ?_⟩
      · intro u hu
        refine ⟨hδ_eq ▸ hS_reg_deg u hu, ?_⟩
        have hu_S' : u ∈ S \ B₁ := hS'_eq.symm ▸ hS_reg_sub hu
        have hu_not_B₁ : u ∉ B₁ := (mem_sdiff.mp hu_S').2
        have hu_S : u ∈ S := (mem_sdiff.mp hu_S').1
        have hdeg_S : m * (restrictGraph G S).degree u ≤ 4 * p * E := by
          by_contra! hgt
          apply hu_not_B₁
          rw [← hB₁_eq]
          exact mem_filter.mpr ⟨hu_S, hgt⟩
        have hdeg_mono : (restrictGraph G S_reg).degree u ≤ (restrictGraph G S).degree u :=
          SimpleGraph.degree_le_of_le (restrictGraph_mono G (hS_reg_sub.trans hS'_sub))
        have hE_lt_4mδ : E < 4 * m * δ := by
          rw [← hδ_eq, Nat.mul_add, Nat.mul_one]
          have := Nat.div_add_mod E (4 * m)
          have := Nat.mod_lt E (by omega : 0 < 4 * m)
          omega
        have hmul_le : m * (restrictGraph G S_reg).degree u ≤ m * (16 * p * δ) := by nlinarith
        exact Nat.le_of_mul_le_mul_left hmul_le hm_pos
      · have hS_reg_le_m : (#S_reg : ℝ) ≤ (m : ℝ) := by
          have : #S_reg ≤ m := by
            have := card_le_card (hS_reg_sub.trans hS'_sub)
            omega
          exact_mod_cast this
        have hpow_le : (#S_reg : ℝ) ^ ε ≤ (m : ℝ) ^ ε :=
          Real.rpow_le_rpow (by positivity) hS_reg_le_m (le_of_lt hε₀)
        have hE_lt_4mδ : (E : ℝ) ≤ 4 * (m : ℝ) * (δ : ℝ) := by
          have : E ≤ 4 * m * δ := by
            rw [← hδ_eq, Nat.mul_add, Nat.mul_one]
            have := Nat.div_add_mod E (4 * m)
            have := Nat.mod_lt E (by omega : 0 < 4 * m)
            omega
          exact_mod_cast this
        have hCm_pow : C * (m : ℝ) * (m : ℝ) ^ ε ≤ 4 * (m : ℝ) * (δ : ℝ) := by
          calc C * (m : ℝ) * (m : ℝ) ^ ε
            _ = C * ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ ε) := by rw [Real.rpow_one]; ring
            _ = C * (m : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hm_real_pos]
            _ ≤ (E : ℝ) := hE_real
            _ ≤ 4 * (m : ℝ) * (δ : ℝ) := hE_lt_4mδ
        have hC_m_eps : (C / 4) * (m : ℝ) ^ ε ≤ (δ : ℝ) := by
          have : (m : ℝ) * ((C / 4) * (m : ℝ) ^ ε) ≤ (m : ℝ) * (δ : ℝ) := by linarith
          exact le_of_mul_le_mul_left this hm_real_pos
        calc (C / 4) * (#S_reg : ℝ) ^ ε
          _ ≤ (C / 4) * (m : ℝ) ^ ε := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ (δ : ℝ) := hC_m_eps
    · -- Type 2: Recurse on `B₁ ∪ I_r` of size `< m`
      push Not at hS'_edges
      rcases exists_balanced_partition S (by omega : 0 < p) with ⟨g, hg⟩
      have hcov := card_restrictGraph_edgeFinset_le_add_biUnion G S B₁ g
      rw [hE_eq] at hcov
      have hsum_gt : E < 2 * ∑ r : Fin p,
          #(restrictGraph G (B₁ ∪ S.filter (fun x => g x = r))).edgeFinset := by
        omega
      have hsum_p : (∑ _r : Fin p, E) ≤
          ∑ r : Fin p, 2 * p * #(restrictGraph G (B₁ ∪ S.filter (fun x => g x = r))).edgeFinset := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
        nlinarith
      have hp_univ : (univ : Finset (Fin p)).Nonempty :=
        ⟨⟨0, by omega⟩, mem_univ _⟩
      rcases Finset.exists_le_of_sum_le hp_univ hsum_p with ⟨r, _, hr_edge⟩
      obtain ⟨S_r, hSr_eq⟩ : ∃ S_r, B₁ ∪ S.filter (fun x => g x = r) = S_r := ⟨_, rfl⟩
      obtain ⟨m_r, hmr_eq⟩ : ∃ m_r, #S_r = m_r := ⟨_, rfl⟩
      obtain ⟨E_r, hEr_eq⟩ : ∃ E_r, #(restrictGraph G S_r).edgeFinset = E_r := ⟨_, rfl⟩
      have hE_le_Er : E ≤ 2 * p * E_r := by
        rw [← hEr_eq, ← hSr_eq]
        exact hr_edge
      have hEr_pos : 0 < E_r := by nlinarith
      have hmr_pos : 0 < m_r := by
        by_contra! hm0
        have hm_eq0 : m_r = 0 := by omega
        have h2 := two_mul_card_restrictGraph_edgeFinset_le_sq G S_r
        rw [hmr_eq, hEr_eq, hm_eq0] at h2
        omega
      have hmr_bound : p * m_r ≤ 2 * m := by
        have h1 : m_r ≤ #B₁ + #(S.filter (fun x => g x = r)) := by
          rw [← hmr_eq, ← hSr_eq]
          exact card_union_le _ _
        have h2 := hg r
        rw [hS_card] at h2
        have hdiv1 : p * (m / p) ≤ m := Nat.mul_div_le m p
        nlinarith
      have hmr_lt_m : m_r < m := by nlinarith
      have hp2_pos : (0 : ℝ) < (p : ℝ) / 2 := by
        have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      have hmr_real_le : ((p : ℝ) / 2) * (m_r : ℝ) ≤ (m : ℝ) := by
        have hcast : ((p * m_r : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hmr_bound
        push_cast at hcast
        linarith
      have hmr_pow : (((p : ℝ) / 2) ^ (1 + ε)) * (m_r : ℝ) ^ (1 + ε) ≤ (m : ℝ) ^ (1 + ε) := by
        rw [← Real.mul_rpow (le_of_lt hp2_pos) (Nat.cast_nonneg m_r)]
        exact Real.rpow_le_rpow (by positivity) hmr_real_le (by positivity)
      have hp2_pow_ge : 2 * (p : ℝ) ≤ ((p : ℝ) / 2) ^ (1 + ε) := by
        rw [Real.rpow_add hp2_pos, Real.rpow_one]
        nlinarith
      have hmr_pow_bound : 2 * (p : ℝ) * (m_r : ℝ) ^ (1 + ε) ≤ (m : ℝ) ^ (1 + ε) := by
        have : 0 ≤ (m_r : ℝ) ^ (1 + ε) := by positivity
        nlinarith
      have hEr_real_bound : C * (m_r : ℝ) ^ (1 + ε) ≤ (E_r : ℝ) := by
        have hEr_cast : (E : ℝ) ≤ 2 * (p : ℝ) * (E_r : ℝ) := by exact_mod_cast hE_le_Er
        have : 2 * (p : ℝ) * (C * (m_r : ℝ) ^ (1 + ε)) ≤ 2 * (p : ℝ) * (E_r : ℝ) := by
          calc 2 * (p : ℝ) * (C * (m_r : ℝ) ^ (1 + ε))
            _ = C * (2 * (p : ℝ) * (m_r : ℝ) ^ (1 + ε)) := by ring
            _ ≤ C * (m : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hmr_pow_bound (le_of_lt hC_pos)
            _ ≤ (E : ℝ) := hE_real
            _ ≤ 2 * (p : ℝ) * (E_r : ℝ) := hEr_cast
        have hp_pos_real : (0 : ℝ) < 2 * (p : ℝ) := by positivity
        exact le_of_mul_le_mul_left this hp_pos_real
      exact ih m_r hmr_lt_m S_r hmr_eq hmr_pos (hEr_eq.symm ▸ hEr_real_bound)

/-- Extraction of a $16p$-almost-regular vertex subset `S_reg` from a graph `G` with
`#G.edgeFinset ≥ C * n ^ (1 + ε)`. -/
lemma exists_almostRegular_finset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε C : ℝ} (hε₀ : 0 < ε) {p : ℕ} (hp : 4 ≤ p)
    (hp_eps : (4 : ℝ) ≤ ((p : ℝ) / 2) ^ ε) (hC_p : (2 * p : ℝ) ≤ C) (hn : 0 < n)
    (hedge : C * (n : ℝ) ^ (1 + ε) ≤ (#G.edgeFinset : ℝ)) :
    ∃ (S_reg : Finset (Fin n)) (δ : ℕ),
      0 < #S_reg ∧
      (∀ u ∈ S_reg, δ ≤ (restrictGraph G S_reg).degree u ∧
        (restrictGraph G S_reg).degree u ≤ 16 * p * δ) ∧
      (C / 4) * (#S_reg : ℝ) ^ ε ≤ (δ : ℝ) := by
  refine exists_almostRegular_finset_aux G hε₀ hp hp_eps hC_p n univ (by simp) hn ?_
  rwa [restrictGraph_univ_edgeFinset]

lemma exists_almostRegular_param {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ p : ℕ, 4 ≤ p ∧ (4 : ℝ) ≤ ((p : ℝ) / 2) ^ ε := by
  rcases exists_nat_ge (2 * (4 : ℝ) ^ (1 / ε)) with ⟨p₀, hp₀⟩
  let p := max 4 p₀
  refine ⟨p, le_max_left 4 p₀, ?_⟩
  have hp_ge : 2 * (4 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
    have : (p₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_max_right 4 p₀
    linarith
  have hp2_ge : (4 : ℝ) ^ (1 / ε) ≤ (p : ℝ) / 2 := by linarith
  have hε_ne : ε ≠ 0 := ne_of_gt hε₀
  calc (4 : ℝ)
    _ = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
    _ = (4 : ℝ) ^ ((1 / ε) * ε) := by rw [one_div_mul_cancel hε_ne]
    _ = ((4 : ℝ) ^ (1 / ε)) ^ ε := Real.rpow_mul (by norm_num) (1 / ε) ε
    _ ≤ ((p : ℝ) / 2) ^ ε := Real.rpow_le_rpow (by positivity) hp2_ge (le_of_lt hε₀)

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- Reduction of `F.HasExponentUpperBound t (1 + ε)` to finding a color-preserving copy of
`F.blowup t` in any $K$-almost-regular 2-colored bipartite graph on `Fin m` with
minimum degree `δ ≥ C₀ * m ^ ε`. -/
theorem hasExponentUpperBound_of_almostRegular {t : ℕ} {ε : ℝ} (hε₀ : 0 < ε)
    (hreg : ∀ K : ℕ, 1 ≤ K → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (m : ℕ) (δ : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (c : Fin m → Bool),
        0 < m →
        (∀ u v, G.Adj u v → c u ≠ c v) →
        (∀ v : Fin m, δ ≤ G.degree v ∧ G.degree v ≤ K * δ) →
        C₀ * (m : ℝ) ^ ε ≤ (δ : ℝ) →
        F.HasColorCopy t G c) :
    F.HasExponentUpperBound t (1 + ε) := by
  rcases exists_almostRegular_param hε₀ with ⟨p, hp, hp_eps⟩
  rcases hreg (16 * p) (by omega) with ⟨C₀, hC₀_pos, hC₀⟩
  let C := max (2 * (p : ℝ)) (4 * C₀)
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < 4 * C₀ := by positivity
    exact lt_of_lt_of_le this (le_max_right _ _)
  refine ⟨C, hC_pos, fun n G _ c hvalid hnot_copy => ?_⟩
  by_contra! hedge
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have hedge0 : (#G.edgeFinset : ℝ) = 0 := by
      have : #G.edgeFinset = 0 := by simp [Finset.eq_empty_of_isEmpty]
      exact_mod_cast this
    have hnonneg : (0 : ℝ) ≤ C * ((0 : ℕ) : ℝ) ^ (1 + ε) := by positivity
    linarith
  have hC_p : (2 * p : ℝ) ≤ C := le_max_left _ _
  rcases exists_almostRegular_finset G hε₀ hp hp_eps hC_p hn_pos (le_of_lt hedge) with
    ⟨S_reg, δ, hS_reg_pos, hdeg_bounds, hδ_ge⟩
  let m := #S_reg
  let G_reg := inducedFinGraph G S_reg
  let c_reg : Fin m → Bool := fun i => c (inducedFinEmbed S_reg i)
  have hvalid_reg : ∀ u v : Fin m, G_reg.Adj u v → c_reg u ≠ c_reg v := by
    intro u v hadj
    exact hvalid _ _ hadj
  have hdeg_reg : ∀ v : Fin m, δ ≤ G_reg.degree v ∧ G_reg.degree v ≤ 16 * p * δ := by
    intro v
    rw [inducedFinGraph_degree_eq G S_reg v]
    have hv_mem : inducedFinEmbed S_reg v ∈ S_reg := by
      let e : Fin #S_reg ≃ S_reg := (Fintype.equivFinOfCardEq (Fintype.card_coe S_reg)).symm
      exact (e v).property
    exact hdeg_bounds (inducedFinEmbed S_reg v) hv_mem
  have hC₀_le : C₀ * (m : ℝ) ^ ε ≤ (δ : ℝ) := by
    have h4C₀ : 4 * C₀ ≤ C := le_max_right _ _
    have hC₀_div : C₀ ≤ C / 4 := by linarith
    calc C₀ * (m : ℝ) ^ ε
      _ ≤ (C / 4) * (m : ℝ) ^ ε := mul_le_mul_of_nonneg_right hC₀_div (by positivity)
      _ ≤ (δ : ℝ) := hδ_ge
  have hcopy_reg : F.HasColorCopy t G_reg c_reg :=
    hC₀ m δ G_reg c_reg hS_reg_pos hvalid_reg hdeg_reg hC₀_le
  have hcopy_G : F.HasColorCopy t G c :=
    F.hasColorCopy_map (inducedFinEmbed S_reg) (fun _ _ h => h) (fun _ => rfl) hcopy_reg
  exact hnot_copy hcopy_G

end RootedBipartiteGraph

/- ### Section 4: Kang–Kim–Liu Densification Upper Bound -/

/-- The neighborhood intersection subset `(N_G(w₁) \ {w₂}) ∪ (N_G(w₂) \ {w₁})`. -/
def densifyNbd {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (w₁ w₂ : Fin m) :
    Finset (Fin m) :=
  (G.neighborFinset w₁).erase w₂ ∪ (G.neighborFinset w₂).erase w₁

lemma not_mem_densifyNbd_left {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (w₁ w₂ : Fin m) : w₁ ∉ densifyNbd G w₁ w₂ := by
  simp [densifyNbd]

lemma not_mem_densifyNbd_right {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (w₁ w₂ : Fin m) : w₂ ∉ densifyNbd G w₁ w₂ := by
  simp [densifyNbd]

lemma card_densifyNbd_le {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (w₁ w₂ : Fin m) : #(densifyNbd G w₁ w₂) ≤ G.degree w₁ + G.degree w₂ := by
  calc #(densifyNbd G w₁ w₂)
    _ ≤ #((G.neighborFinset w₁).erase w₂) + #((G.neighborFinset w₂).erase w₁) :=
        card_union_le _ _
    _ ≤ #(G.neighborFinset w₁) + #(G.neighborFinset w₂) :=
        Nat.add_le_add (card_erase_le) (card_erase_le)
    _ = G.degree w₁ + G.degree w₂ := by
        rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

lemma adj_left_of_mem_densifyNbd {m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : Fin m → Bool} (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    {w₁ w₂ u : Fin m} (hw₂ : c w₂ = false) (hu_mem : u ∈ densifyNbd G w₁ w₂)
    (hu_col : c u = false) : G.Adj w₁ u := by
  rcases mem_union.mp hu_mem with h1 | h2
  · exact (G.mem_neighborFinset w₁ u).mp (mem_erase.mp h1).2
  · exfalso
    have hadj : G.Adj w₂ u := (G.mem_neighborFinset w₂ u).mp (mem_erase.mp h2).2
    exact hvalid w₂ u hadj (hw₂.trans hu_col.symm)

lemma adj_right_of_mem_densifyNbd {m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : Fin m → Bool} (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    {w₁ w₂ u : Fin m} (hw₁ : c w₁ = true) (hu_mem : u ∈ densifyNbd G w₁ w₂)
    (hu_col : c u = true) : G.Adj w₂ u := by
  rcases mem_union.mp hu_mem with h1 | h2
  · exfalso
    have hadj : G.Adj w₁ u := (G.mem_neighborFinset w₁ u).mp (mem_erase.mp h1).2
    exact hvalid w₁ u hadj (hw₁.trans hu_col.symm)
  · exact (G.mem_neighborFinset w₂ u).mp (mem_erase.mp h2).2

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- Extending a color-preserving copy of `F.blowup t` in `inducedFinGraph G (densifyNbd G w₁ w₂)`
by mapping root `r` to `w₁` (color `true`) and root `r + 1` to `w₂` (color `false`) yields a
color-preserving copy of `(F.densify).blowup t` in `G`. -/
lemma hasColorCopy_densify_of_densifyNbd {t m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : Fin m → Bool} (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    {w₁ w₂ : Fin m} (hw₁ : c w₁ = true) (hw₂ : c w₂ = false)
    (hcopy : F.HasColorCopy t (inducedFinGraph G (densifyNbd G w₁ w₂))
      (fun i => c (inducedFinEmbed (densifyNbd G w₁ w₂) i))) :
    (F.densify).HasColorCopy t G c := by
  rcases hcopy with ⟨φ₀, hφ₀_adj, hφ₀_col⟩
  let U := densifyNbd G w₁ w₂
  let ψ : Fin r ⊕ (Fin t × Fin a) → Fin m := fun x => inducedFinEmbed U (φ₀ x)
  have hψ_inj : Function.Injective ψ := (inducedFinEmbed U).injective.comp φ₀.injective
  have hψ_mem : ∀ x, ψ x ∈ U := by
    intro x
    let e : Fin #U ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    exact (e (φ₀ x)).property
  have hψ_col : ∀ x, c (ψ x) = F.blowupColor t x := hφ₀_col
  have hw_ne : w₁ ≠ w₂ := by
    intro heq
    rw [heq, hw₂] at hw₁
    exact Bool.false_ne_true hw₁
  let φ_fun : Fin (r + 2) ⊕ (Fin t × Fin a) → Fin m
    | Sum.inl i =>
      if h : i.val < r then ψ (Sum.inl ⟨i.val, h⟩)
      else if i.val = r then w₁
      else w₂
    | Sum.inr ku => ψ (Sum.inr ku)
  have hφ_inj : Function.Injective φ_fun := by
    have hnot1 : ∀ x, ψ x ≠ w₁ := by
      intro x heq
      have hmem : ψ x ∈ densifyNbd G w₁ w₂ := hψ_mem x
      rw [heq] at hmem
      exact not_mem_densifyNbd_left G w₁ w₂ hmem
    have hnot2 : ∀ x, ψ x ≠ w₂ := by
      intro x heq
      have hmem : ψ x ∈ densifyNbd G w₁ w₂ := hψ_mem x
      rw [heq] at hmem
      exact not_mem_densifyNbd_right G w₁ w₂ hmem
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        dsimp [φ_fun] at hxy
        by_cases hi1 : i.val < r <;> by_cases hj1 : j.val < r
        · rw [dif_pos hi1, dif_pos hj1] at hxy
          have hsub := Sum.inl.inj (hψ_inj hxy)
          exact congrArg Sum.inl (Fin.ext (Fin.mk.inj hsub))
        · rw [dif_pos hi1, dif_neg hj1] at hxy
          split_ifs at hxy
          · exact False.elim (hnot1 _ hxy)
          · exact False.elim (hnot2 _ hxy)
        · rw [dif_neg hi1, dif_pos hj1] at hxy
          split_ifs at hxy
          · exact False.elim (hnot1 _ hxy.symm)
          · exact False.elim (hnot2 _ hxy.symm)
        · rw [dif_neg hi1, dif_neg hj1] at hxy
          by_cases hi2 : i.val = r <;> by_cases hj2 : j.val = r
          · exact congrArg Sum.inl (Fin.ext (hi2.trans hj2.symm))
          · rw [if_pos hi2, if_neg hj2] at hxy
            exact False.elim (hw_ne hxy)
          · rw [if_neg hi2, if_pos hj2] at hxy
            exact False.elim (hw_ne hxy.symm)
          · apply congrArg Sum.inl
            apply Fin.ext
            have := i.isLt
            have := j.isLt
            omega
      | inr kv =>
        dsimp [φ_fun] at hxy
        split_ifs at hxy with hi1 hi2
        · exact nomatch (hψ_inj hxy)
        · exact False.elim (hnot1 _ hxy.symm)
        · exact False.elim (hnot2 _ hxy.symm)
    | inr ku =>
      cases y with
      | inl j =>
        dsimp [φ_fun] at hxy
        split_ifs at hxy with hj1 hj2
        · exact nomatch (hψ_inj hxy)
        · exact False.elim (hnot1 _ hxy)
        · exact False.elim (hnot2 _ hxy)
      | inr kv =>
        dsimp [φ_fun] at hxy
        exact congrArg Sum.inr (Sum.inr.inj (hψ_inj hxy))
  refine ⟨⟨φ_fun, hφ_inj⟩, ?_, ?_⟩
  · -- Adjacency preservation
    have hroot_nonroot : ∀ (i : Fin (r + 2)) (ku : Fin t × Fin a),
        ((F.densify).blowup t).Adj (Sum.inl i) (Sum.inr ku) →
        G.Adj (φ_fun (Sum.inl i)) (φ_fun (Sum.inr ku)) := by
      intro i ku hadj
      change F.densifyRootAdj i ku.2 at hadj
      dsimp [densifyRootAdj] at hadj
      dsimp [φ_fun]
      split_ifs with hi1 hi2
      · rw [dif_pos hi1] at hadj
        exact hφ₀_adj (Sum.inl ⟨i.val, hi1⟩) (Sum.inr ku) hadj
      · rw [dif_neg hi1, if_pos hi2] at hadj
        have hcol_ku : c (ψ (Sum.inr ku)) = false := by
          rw [hψ_col (Sum.inr ku)]
          exact hadj
        exact adj_left_of_mem_densifyNbd hvalid hw₂ (hψ_mem (Sum.inr ku)) hcol_ku
      · rw [dif_neg hi1, if_neg hi2] at hadj
        have hcol_ku : c (ψ (Sum.inr ku)) = true := by
          rw [hψ_col (Sum.inr ku)]
          exact hadj
        exact adj_right_of_mem_densifyNbd hvalid hw₁ (hψ_mem (Sum.inr ku)) hcol_ku
    intro x y hadj
    cases x with
    | inl i =>
      cases y with
      | inl j => exact False.elim hadj
      | inr kv => exact hroot_nonroot i kv hadj
    | inr ku =>
      cases y with
      | inl j =>
        exact G.symm.symm _ _ (hroot_nonroot j ku ((F.densify.blowup t).symm.symm _ _ hadj))
      | inr kv =>
        exact hφ₀_adj (Sum.inr ku) (Sum.inr kv) hadj
  · -- Color preservation
    intro x
    cases x with
    | inl i =>
      change c (φ_fun (Sum.inl i)) = F.densifyColor (Sum.inl i)
      dsimp [φ_fun, densifyColor]
      split_ifs with hi1 hi2
      · exact hψ_col (Sum.inl ⟨i.val, hi1⟩)
      · exact hw₁
      · exact hw₂
    | inr ku =>
      change c (ψ (Sum.inr ku)) = F.color (Sum.inr ku.2)
      exact hψ_col (Sum.inr ku)

end RootedBipartiteGraph

lemma two_mul_card_edgeFinset_eq_sum_adj {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    2 * #H.edgeFinset = ∑ u : Fin m, ∑ v : Fin m, (if H.Adj u v then 1 else 0) := by
  rw [← H.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl (fun u _ => ?_)
  rw [← card_neighborFinset_eq_degree]
  have hfilt : H.neighborFinset u = univ.filter (fun v => H.Adj u v) := by
    ext v
    simp [mem_neighborFinset]
  rw [hfilt, card_filter]

lemma card_densify_pairs_ge {m δ : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : Fin m → Bool} (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdeg : ∀ v, δ ≤ G.degree v) {u v : Fin m} (hadj : G.Adj u v) :
    (δ - 1) * (δ - 1) ≤
      #((univ : Finset (Fin m × Fin m)).filter (fun w =>
        (c w.1 = true ∧ c w.2 = false) ∧
          (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v)) := by
  have hcard_u : δ - 1 ≤ #((G.neighborFinset u).erase v) := by
    rw [card_erase_of_mem ((G.mem_neighborFinset u v).mpr hadj), card_neighborFinset_eq_degree]
    have := hdeg u
    omega
  have hcard_v : δ - 1 ≤ #((G.neighborFinset v).erase u) := by
    rw [card_erase_of_mem ((G.mem_neighborFinset v u).mpr (G.symm.symm _ _ hadj)),
      card_neighborFinset_eq_degree]
    have := hdeg v
    omega
  have hcol_ne := hvalid u v hadj
  cases hcu : c u
  · -- `c u = false`, `c v = true`
    have hcv : c v = true := by
      cases h : c v <;> simp_all
    have hsub : ((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u) ⊆
        (univ : Finset (Fin m × Fin m)).filter (fun w =>
          (c w.1 = true ∧ c w.2 = false) ∧
            (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v) := by
      rintro ⟨w₁, w₂⟩ hw
      rw [mem_product, mem_erase, mem_erase, mem_neighborFinset, mem_neighborFinset] at hw
      rcases hw with ⟨⟨hw₁_ne_v, hadj_uw₁⟩, ⟨hw₂_ne_u, hadj_vw₂⟩⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ⟨?_, ?_⟩, hadj, ?_, ?_⟩
      · have := hvalid u w₁ hadj_uw₁
        cases h : c w₁ <;> simp_all
      · have := hvalid v w₂ hadj_vw₂
        cases h : c w₂ <;> simp_all
      · apply mem_union_left
        exact mem_erase.mpr ⟨hw₂_ne_u.symm, (G.mem_neighborFinset w₁ u).mpr (G.symm.symm _ _ hadj_uw₁)⟩
      · apply mem_union_right
        exact mem_erase.mpr ⟨hw₁_ne_v.symm, (G.mem_neighborFinset w₂ v).mpr (G.symm.symm _ _ hadj_vw₂)⟩
    calc (δ - 1) * (δ - 1)
      _ ≤ #((G.neighborFinset u).erase v) * #((G.neighborFinset v).erase u) :=
          Nat.mul_le_mul hcard_u hcard_v
      _ = #(((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)) :=
          (card_product _ _).symm
      _ ≤ _ := card_le_card hsub
  · -- `c u = true`, `c v = false`
    have hcv : c v = false := by
      cases h : c v <;> simp_all
    have hsub : ((G.neighborFinset v).erase u) ×ˢ ((G.neighborFinset u).erase v) ⊆
        (univ : Finset (Fin m × Fin m)).filter (fun w =>
          (c w.1 = true ∧ c w.2 = false) ∧
            (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v) := by
      rintro ⟨w₁, w₂⟩ hw
      rw [mem_product, mem_erase, mem_erase, mem_neighborFinset, mem_neighborFinset] at hw
      rcases hw with ⟨⟨hw₁_ne_u, hadj_vw₁⟩, ⟨hw₂_ne_v, hadj_uw₂⟩⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ⟨?_, ?_⟩, hadj, ?_, ?_⟩
      · have := hvalid v w₁ hadj_vw₁
        cases h : c w₁ <;> simp_all
      · have := hvalid u w₂ hadj_uw₂
        cases h : c w₂ <;> simp_all
      · apply mem_union_right
        exact mem_erase.mpr ⟨hw₁_ne_u.symm, (G.mem_neighborFinset w₂ u).mpr (G.symm.symm _ _ hadj_uw₂)⟩
      · apply mem_union_left
        exact mem_erase.mpr ⟨hw₂_ne_v.symm, (G.mem_neighborFinset w₁ v).mpr (G.symm.symm _ _ hadj_vw₁)⟩
    calc (δ - 1) * (δ - 1)
      _ ≤ #((G.neighborFinset v).erase u) * #((G.neighborFinset u).erase v) :=
          Nat.mul_le_mul hcard_v hcard_u
      _ = #(((G.neighborFinset v).erase u) ×ˢ ((G.neighborFinset u).erase v)) :=
          (card_product _ _).symm
      _ ≤ _ := card_le_card hsub

/-- Averaging `e(G[densifyNbd G w₁ w₂])` over `(w₁, w₂)` with `c w₁ = true ∧ c w₂ = false`
yields a pair with `δ * (δ - 1)² ≤ 2 * m * e(G[densifyNbd G w₁ w₂])`. -/
lemma exists_densifyNbd_large_edges {m δ : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (c : Fin m → Bool) (hm_pos : 0 < m) (hδ_pos : 0 < δ)
    (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdeg : ∀ v, δ ≤ G.degree v) :
    ∃ w₁ w₂ : Fin m, c w₁ = true ∧ c w₂ = false ∧
      δ * (δ - 1) * (δ - 1) ≤ 2 * m * #(restrictGraph G (densifyNbd G w₁ w₂)).edgeFinset := by
  let W := (univ : Finset (Fin m × Fin m)).filter (fun w => c w.1 = true ∧ c w.2 = false)
  have hW_nonempty : W.Nonempty := by
    let u₀ : Fin m := ⟨0, hm_pos⟩
    have hdeg_pos : 0 < #(G.neighborFinset u₀) := by
      rw [card_neighborFinset_eq_degree]
      have := hdeg u₀
      omega
    rcases card_pos.mp hdeg_pos with ⟨v₀, hv₀⟩
    have hadj : G.Adj u₀ v₀ := (G.mem_neighborFinset u₀ v₀).mp hv₀
    have hne := hvalid u₀ v₀ hadj
    cases hcu : c u₀
    · have hcv : c v₀ = true := by cases h : c v₀ <;> simp_all
      exact ⟨(v₀, u₀), mem_filter.mpr ⟨mem_univ _, hcv, hcu⟩⟩
    · have hcv : c v₀ = false := by cases h : c v₀ <;> simp_all
      exact ⟨(u₀, v₀), mem_filter.mpr ⟨mem_univ _, hcu, hcv⟩⟩
  have hsum_lower : m * δ * (δ - 1) * (δ - 1) ≤
      ∑ w ∈ W, 2 * #(restrictGraph G (densifyNbd G w.1 w.2)).edgeFinset := by
    have hswap : (∑ w ∈ W, 2 * #(restrictGraph G (densifyNbd G w.1 w.2)).edgeFinset) =
        ∑ u : Fin m, ∑ v : Fin m,
          #(W.filter (fun w => (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v)) := by
      calc (∑ w ∈ W, 2 * #(restrictGraph G (densifyNbd G w.1 w.2)).edgeFinset)
        _ = ∑ w ∈ W, ∑ u : Fin m, ∑ v : Fin m,
              (if (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v then 1 else 0) := by
            refine sum_congr rfl (fun w _ => ?_)
            exact two_mul_card_edgeFinset_eq_sum_adj (restrictGraph G (densifyNbd G w.1 w.2))
        _ = ∑ u : Fin m, ∑ w ∈ W, ∑ v : Fin m,
              (if (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v then 1 else 0) := sum_comm
        _ = ∑ u : Fin m, ∑ v : Fin m, ∑ w ∈ W,
              (if (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v then 1 else 0) := by
            refine sum_congr rfl (fun u _ => sum_comm)
        _ = ∑ u : Fin m, ∑ v : Fin m,
              #(W.filter (fun w => (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v)) := by
            refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
            rw [card_filter]
    rw [hswap]
    have hinner : ∀ u : Fin m, δ * (δ - 1) * (δ - 1) ≤
        ∑ v : Fin m, #(W.filter (fun w => (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v)) := by
      intro u
      calc δ * (δ - 1) * (δ - 1)
        _ ≤ G.degree u * ((δ - 1) * (δ - 1)) := by
            have := hdeg u
            nlinarith
        _ = #(G.neighborFinset u) * ((δ - 1) * (δ - 1)) := by
            rw [card_neighborFinset_eq_degree]
        _ = ∑ _v ∈ G.neighborFinset u, (δ - 1) * (δ - 1) := by simp
        _ ≤ ∑ v ∈ G.neighborFinset u,
              #(W.filter (fun w => (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v)) := by
            refine sum_le_sum (fun v hv => ?_)
            have hfilter_eq : W.filter (fun w => (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v) =
                (univ : Finset (Fin m × Fin m)).filter (fun w =>
                  (c w.1 = true ∧ c w.2 = false) ∧
                    (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v) := by
              ext w
              simp [W, filter_filter]
            rw [hfilter_eq]
            exact card_densify_pairs_ge hvalid hdeg ((G.mem_neighborFinset u v).mp hv)
        _ ≤ ∑ v : Fin m,
              #(W.filter (fun w => (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v)) :=
            sum_le_sum_of_subset (subset_univ _)
    calc m * δ * (δ - 1) * (δ - 1)
      _ = ∑ _u : Fin m, δ * (δ - 1) * (δ - 1) := by simp [mul_assoc]
      _ ≤ ∑ u : Fin m, ∑ v : Fin m,
            #(W.filter (fun w => (restrictGraph G (densifyNbd G w.1 w.2)).Adj u v)) :=
          sum_le_sum (fun u _ => hinner u)
  have hW_card : #W ≤ m * m := by
    calc #W
      _ ≤ #(univ : Finset (Fin m × Fin m)) := card_le_card (subset_univ _)
      _ = m * m := by simp
  have hsum_W : (∑ _w ∈ W, m * δ * (δ - 1) * (δ - 1)) ≤
      ∑ w ∈ W, (m * m) * (2 * #(restrictGraph G (densifyNbd G w.1 w.2)).edgeFinset) := by
    rw [sum_const, smul_eq_mul, ← mul_sum]
    calc #W * (m * δ * (δ - 1) * (δ - 1))
      _ ≤ (m * m) * (m * δ * (δ - 1) * (δ - 1)) := Nat.mul_le_mul_right _ hW_card
      _ ≤ (m * m) * ∑ w ∈ W, 2 * #(restrictGraph G (densifyNbd G w.1 w.2)).edgeFinset :=
          Nat.mul_le_mul_left _ hsum_lower
  rcases Finset.exists_le_of_sum_le hW_nonempty hsum_W with ⟨⟨w₁, w₂⟩, hw_mem, hw_ineq⟩
  rcases (mem_filter.mp hw_mem).2 with ⟨hw₁, hw₂⟩
  refine ⟨w₁, w₂, hw₁, hw₂, ?_⟩
  have hmul : m * (δ * (δ - 1) * (δ - 1)) ≤
      m * (2 * m * #(restrictGraph G (densifyNbd G w₁ w₂)).edgeFinset) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hm_pos

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- Kang–Kim–Liu Lemma 4.3: If `F` has upper bound exponent `α₀ ∈ [0, 2)`, then `F.densify` has
upper bound exponent `1 + 1 / (3 - α₀)`. -/
theorem hasExponentUpperBound_densify {t : ℕ} {α₀ : ℝ} (hα₀_nonneg : 0 ≤ α₀) (hα₀_lt : α₀ < 2)
    (hF : F.HasExponentUpperBound t α₀) :
    (F.densify).HasExponentUpperBound t (1 + 1 / (3 - α₀)) := by
  have h3α : 1 < 3 - α₀ := by linarith
  have h3α_pos : 0 < 3 - α₀ := by linarith
  have hε_pos : 0 < 1 / (3 - α₀) := by positivity
  refine (F.densify).hasExponentUpperBound_of_almostRegular hε_pos (fun K hK => ?_)
  rcases hF with ⟨C, hC_pos, hC⟩
  let B : ℝ := 8 * C * ((2 * (K : ℝ)) ^ α₀)
  have hB_pos : 0 < B := by
    dsimp [B]
    have : 0 < 2 * (K : ℝ) := by positivity
    positivity
  let C₀ : ℝ := max 2 (B ^ (1 / (3 - α₀))) + 1
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    positivity
  refine ⟨C₀, hC₀_pos, fun m δ G _ c hm_pos hvalid hdeg hδ_ge => ?_⟩
  by_contra hnot_copy
  have hm_pow_ge_one : (1 : ℝ) ≤ (m : ℝ) ^ (1 / (3 - α₀)) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    calc (1 : ℝ)
      _ = (m : ℝ) ^ (0 : ℝ) := (Real.rpow_zero (m : ℝ)).symm
      _ ≤ (m : ℝ) ^ (1 / (3 - α₀)) := Real.rpow_le_rpow_of_exponent_le hm1 (le_of_lt hε_pos)
  have hδ_gt_2 : (2 : ℝ) < (δ : ℝ) := by
    have hC₀_gt_2 : 2 < C₀ := by
      dsimp [C₀]
      have : (2 : ℝ) ≤ max 2 (B ^ (1 / (3 - α₀))) := le_max_left _ _
      linarith
    calc (2 : ℝ)
      _ < C₀ * 1 := by linarith
      _ ≤ C₀ * (m : ℝ) ^ (1 / (3 - α₀)) := mul_le_mul_of_nonneg_left hm_pow_ge_one (le_of_lt hC₀_pos)
      _ ≤ (δ : ℝ) := hδ_ge
  have hδ_ge_2 : 2 ≤ δ := by
    have : 2 < δ := by exact_mod_cast hδ_gt_2
    omega
  rcases exists_densifyNbd_large_edges G c hm_pos (by omega) hvalid (fun v => (hdeg v).1) with
    ⟨w₁, w₂, hw₁, hw₂, hlarge⟩
  let U := densifyNbd G w₁ w₂
  have hnot_copy_U : ¬ F.HasColorCopy t (inducedFinGraph G U) (fun i => c (inducedFinEmbed U i)) := by
    intro hcopy_U
    exact hnot_copy (F.hasColorCopy_densify_of_densifyNbd hvalid hw₁ hw₂ hcopy_U)
  have hvalid_U : ∀ i j : Fin #U, (inducedFinGraph G U).Adj i j →
      c (inducedFinEmbed U i) ≠ c (inducedFinEmbed U j) :=
    fun i j hadj => hvalid _ _ hadj
  have hU_edges_le : (#(restrictGraph G U).edgeFinset : ℝ) ≤ C * (#U : ℝ) ^ α₀ := by
    rw [← card_inducedFinGraph_edgeFinset_eq G U]
    exact hC #U (inducedFinGraph G U) (fun i => c (inducedFinEmbed U i)) hvalid_U hnot_copy_U
  have hU_card_le : (#U : ℝ) ≤ 2 * (K : ℝ) * (δ : ℝ) := by
    have hnat : #U ≤ 2 * K * δ := by
      have h1 : #U ≤ G.degree w₁ + G.degree w₂ := card_densifyNbd_le G w₁ w₂
      have h2 := (hdeg w₁).2
      have h3 := (hdeg w₂).2
      nlinarith
    exact_mod_cast hnat
  have hU_edges_bound : (#(restrictGraph G U).edgeFinset : ℝ) ≤
      C * ((2 * (K : ℝ)) ^ α₀) * (δ : ℝ) ^ α₀ := by
    calc (#(restrictGraph G U).edgeFinset : ℝ)
      _ ≤ C * (#U : ℝ) ^ α₀ := hU_edges_le
      _ ≤ C * ((2 * (K : ℝ) * (δ : ℝ)) ^ α₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos)
          exact Real.rpow_le_rpow (by positivity) hU_card_le hα₀_nonneg
      _ = C * ((2 * (K : ℝ)) ^ α₀) * (δ : ℝ) ^ α₀ := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
  have hδ_3_le : (δ : ℝ) ^ (3 - α₀) * (δ : ℝ) ^ α₀ ≤ B * (m : ℝ) * (δ : ℝ) ^ α₀ := by
    have hadd : (δ : ℝ) ^ (3 - α₀) * (δ : ℝ) ^ α₀ = (δ : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    have hnat : δ * δ * δ ≤ 8 * m * #(restrictGraph G U).edgeFinset := by
      have h2 : δ ≤ 2 * (δ - 1) := by omega
      have hcube : δ * δ * δ ≤ 4 * (δ * (δ - 1) * (δ - 1)) := by
        calc δ * δ * δ
          _ = δ * (δ * δ) := by ring
          _ ≤ δ * ((2 * (δ - 1)) * (2 * (δ - 1))) :=
              Nat.mul_le_mul_left δ (Nat.mul_le_mul h2 h2)
          _ = 4 * (δ * (δ - 1) * (δ - 1)) := by ring
      nlinarith
    have hreal : (δ : ℝ) * (δ : ℝ) * (δ : ℝ) ≤
        8 * (m : ℝ) * (#(restrictGraph G U).edgeFinset : ℝ) := by exact_mod_cast hnat
    have hpow3 : (δ : ℝ) ^ (3 : ℝ) = (δ : ℝ) * (δ : ℝ) * (δ : ℝ) := by
      norm_num [ show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast ]
      ring
    rw [hadd, hpow3]
    calc (δ : ℝ) * (δ : ℝ) * (δ : ℝ)
      _ ≤ 8 * (m : ℝ) * (#(restrictGraph G U).edgeFinset : ℝ) := hreal
      _ ≤ 8 * (m : ℝ) * (C * ((2 * (K : ℝ)) ^ α₀) * (δ : ℝ) ^ α₀) := by nlinarith
      _ = B * (m : ℝ) * (δ : ℝ) ^ α₀ := by dsimp [B]; ring
  have hδ_pow_pos : (0 : ℝ) < (δ : ℝ) ^ α₀ := by positivity
  have hδ_3α_le : (δ : ℝ) ^ (3 - α₀) ≤ B * (m : ℝ) :=
    le_of_mul_le_mul_right hδ_3_le hδ_pow_pos
  have hδ_le_Bm : (δ : ℝ) ≤ (B ^ (1 / (3 - α₀))) * (m : ℝ) ^ (1 / (3 - α₀)) := by
    have hrpow := Real.rpow_le_rpow (by positivity) hδ_3α_le (le_of_lt hε_pos)
    have hlhs : ((δ : ℝ) ^ (3 - α₀)) ^ (1 / (3 - α₀)) = (δ : ℝ) := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt h3α_pos), Real.rpow_one]
    have hrhs : (B * (m : ℝ)) ^ (1 / (3 - α₀)) =
        (B ^ (1 / (3 - α₀))) * (m : ℝ) ^ (1 / (3 - α₀)) :=
      Real.mul_rpow (le_of_lt hB_pos) (by positivity)
    linarith
  have hC₀_gt : B ^ (1 / (3 - α₀)) < C₀ := by
    dsimp [C₀]
    have : B ^ (1 / (3 - α₀)) ≤ max 2 (B ^ (1 / (3 - α₀))) := le_max_right _ _
    linarith
  have hlt_δ : (B ^ (1 / (3 - α₀))) * (m : ℝ) ^ (1 / (3 - α₀)) < (δ : ℝ) := by
    calc (B ^ (1 / (3 - α₀))) * (m : ℝ) ^ (1 / (3 - α₀))
      _ < C₀ * (m : ℝ) ^ (1 / (3 - α₀)) :=
          mul_lt_mul_of_pos_right hC₀_gt (by positivity)
      _ ≤ (δ : ℝ) := hδ_ge
  linarith

/-- Iterated densification upper bound: if `F` has upper bound exponent `2 - a / b` with
`0 < a ≤ b`, then `F.densifyIter d` has upper bound exponent `2 - a / (b + d * a)`. -/
theorem hasExponentUpperBound_densifyIter {t b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hF : F.HasExponentUpperBound t ((2 : ℝ) - (a : ℝ) / (b : ℝ))) (d : ℕ) :
    (F.densifyIter d).HasExponentUpperBound t
      ((2 : ℝ) - (a : ℝ) / ((b : ℝ) + (d : ℝ) * (a : ℝ))) := by
  induction d with
  | zero =>
    change F.HasExponentUpperBound t ((2 : ℝ) - (a : ℝ) / ((b : ℝ) + ((0 : ℕ) : ℝ) * (a : ℝ)))
    simpa using hF
  | succ d ih =>
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb_ge_a : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hbd_pos : (0 : ℝ) < (b : ℝ) + (d : ℝ) * (a : ℝ) := by linarith [show (0 : ℝ) ≤ (d : ℝ) * (a : ℝ) by positivity]
    have hbd_ge_a : (a : ℝ) ≤ (b : ℝ) + (d : ℝ) * (a : ℝ) := by
      have : (0 : ℝ) ≤ (d : ℝ) * (a : ℝ) := by positivity
      linarith
    have hα_nonneg : 0 ≤ (2 : ℝ) - (a : ℝ) / ((b : ℝ) + (d : ℝ) * (a : ℝ)) := by
      have : (a : ℝ) / ((b : ℝ) + (d : ℝ) * (a : ℝ)) ≤ 1 :=
        (div_le_one hbd_pos).mpr hbd_ge_a
      linarith
    have hα_lt : (2 : ℝ) - (a : ℝ) / ((b : ℝ) + (d : ℝ) * (a : ℝ)) < 2 := by
      have : 0 < (a : ℝ) / ((b : ℝ) + (d : ℝ) * (a : ℝ)) := div_pos ha_pos hbd_pos
      linarith
    have hstep := (F.densifyIter d).hasExponentUpperBound_densify hα_nonneg hα_lt ih
    have hexp_eq : 1 + 1 / (3 - ((2 : ℝ) - (a : ℝ) / ((b : ℝ) + (d : ℝ) * (a : ℝ)))) =
        (2 : ℝ) - (a : ℝ) / ((b : ℝ) + ((d + 1 : ℕ) : ℝ) * (a : ℝ)) := by
      let X : ℝ := (b : ℝ) + (d : ℝ) * (a : ℝ)
      have hX_ne : X ≠ 0 := ne_of_gt hbd_pos
      have hXa_ne : X + (a : ℝ) ≠ 0 := ne_of_gt (by linarith)
      have h32 : 3 - ((2 : ℝ) - (a : ℝ) / X) = (X + (a : ℝ)) / X := by
        field_simp [hX_ne]
        ring
      change 1 + 1 / (3 - ((2 : ℝ) - (a : ℝ) / X)) =
        (2 : ℝ) - (a : ℝ) / ((b : ℝ) + ((d + 1 : ℕ) : ℝ) * (a : ℝ))
      rw [h32, one_div_div]
      push_cast
      have hXa_eq : (b : ℝ) + ((d : ℝ) + 1) * (a : ℝ) = X + (a : ℝ) := by dsimp [X]; ring
      rw [hXa_eq]
      field_simp [hXa_ne]
      ring
    rwa [hexp_eq] at hstep

end RootedBipartiteGraph

/- ### Section 5: Base Star Rooted Graph (`starRooted`, $\rho = 2$) -/

/-- The rooted star graph $K_{1, 2}$ with `2` roots (leaves, color `false`) and `1` non-root
(center, color `true`), having `2` edges. -/
def starRooted : RootedBipartiteGraph 2 1 where
  G := {
    Adj x y :=
      match x, y with
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | _, _ => False
    symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
    loopless := ⟨fun x h => by cases x <;> exact h⟩
  }
  decAdj x y := by cases x <;> cases y <;> dsimp <;> infer_instance
  color
    | Sum.inl _ => false
    | Sum.inr _ => true
  valid_color {x y} hadj := by cases x <;> cases y <;> simp_all
  root_indep _ _ h := h

lemma card_starRooted_edgeFinset : #starRooted.G.edgeFinset = 2 := by
  decide

lemma isBalanced_starRooted : starRooted.IsBalanced := by
  intro S
  have hsub : S ⊆ univ := subset_univ S
  have hcard : #S ≤ 1 := by
    calc #S
      _ ≤ #(univ : Finset (Fin 1)) := card_le_card hsub
      _ = 1 := by simp
  interval_cases h : #S
  · simp
  · have hS_univ : S = univ := eq_of_subset_of_card_le hsub (by simp [h])
    subst hS_univ
    rw [starRooted.card_incidentEdges_univ]

/-- In any 2-colored bipartite graph `(G, c)` on `Fin m` with no color-preserving copy of
`starRooted.blowup t`, any two distinct vertices `x₀, x₁` with `c x₀ = false` have `< t`
common neighbors. -/
lemma card_common_neighbors_lt_of_not_starRooted_copy {t m : ℕ}
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {c : Fin m → Bool}
    (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    (hnot_copy : ¬ starRooted.HasColorCopy t G c)
    {x₀ x₁ : Fin m} (hne : x₀ ≠ x₁) (hx₀ : c x₀ = false) (hx₁ : c x₁ = false) :
    #(G.neighborFinset x₀ ∩ G.neighborFinset x₁) < t := by
  by_contra! hge
  let CN := G.neighborFinset x₀ ∩ G.neighborFinset x₁
  have hcard : Fintype.card CN = #CN := Fintype.card_coe CN
  let e : Fin #CN ≃ CN := (Fintype.equivFinOfCardEq hcard).symm
  let y_emb : Fin t → Fin m := fun k => (e ⟨k.val, lt_of_lt_of_le k.isLt hge⟩).val
  have hy_inj : Function.Injective y_emb := by
    intro k₁ k₂ hk
    have hsub : e ⟨k₁.val, lt_of_lt_of_le k₁.isLt hge⟩ =
        e ⟨k₂.val, lt_of_lt_of_le k₂.isLt hge⟩ := Subtype.ext hk
    have hfin := e.injective hsub
    exact Fin.ext (Fin.mk.inj hfin)
  have hy_mem : ∀ k : Fin t, y_emb k ∈ CN := fun k =>
    (e ⟨k.val, lt_of_lt_of_le k.isLt hge⟩).property
  have hy_adj₀ : ∀ k : Fin t, G.Adj x₀ (y_emb k) := fun k =>
    (G.mem_neighborFinset x₀ (y_emb k)).mp (mem_inter.mp (hy_mem k)).1
  have hy_adj₁ : ∀ k : Fin t, G.Adj x₁ (y_emb k) := fun k =>
    (G.mem_neighborFinset x₁ (y_emb k)).mp (mem_inter.mp (hy_mem k)).2
  have hy_col : ∀ k : Fin t, c (y_emb k) = true := by
    intro k
    have := hvalid x₀ (y_emb k) (hy_adj₀ k)
    cases h : c (y_emb k) <;> simp_all
  let φ_fun : Fin 2 ⊕ (Fin t × Fin 1) → Fin m
    | Sum.inl i => if i.val = 0 then x₀ else x₁
    | Sum.inr ku => y_emb ku.1
  have hφ_inj : Function.Injective φ_fun := by
    have hcol_ne : ∀ (i : Fin 2) (ku : Fin t × Fin 1), φ_fun (Sum.inl i) ≠ φ_fun (Sum.inr ku) := by
      intro i ku heq
      have hc1 : c (φ_fun (Sum.inl i)) = false := by
        dsimp [φ_fun]; split_ifs <;> assumption
      have hc2 : c (φ_fun (Sum.inr ku)) = true := hy_col ku.1
      rw [heq, hc2] at hc1
      exact Bool.false_ne_true hc1.symm
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        dsimp [φ_fun] at hab
        fin_cases i <;> fin_cases j <;> simp at hab ⊢
        · exact False.elim (hne hab)
        · exact False.elim (hne hab.symm)
      | inr kv => exact False.elim (hcol_ne i kv hab)
    | inr ku =>
      cases b with
      | inl j => exact False.elim (hcol_ne j ku hab.symm)
      | inr kv =>
        have hk : ku.1 = kv.1 := hy_inj hab
        have hu : ku.2 = kv.2 := Subsingleton.elim _ _
        exact congrArg Sum.inr (Prod.ext hk hu)
  apply hnot_copy
  refine ⟨⟨φ_fun, hφ_inj⟩, ?_, ?_⟩
  · intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact False.elim hab
      | inr kv =>
        dsimp [φ_fun]
        split_ifs
        · exact hy_adj₀ kv.1
        · exact hy_adj₁ kv.1
    | inr ku =>
      cases b with
      | inl j =>
        dsimp [φ_fun]
        split_ifs
        · exact G.symm.symm _ _ (hy_adj₀ ku.1)
        · exact G.symm.symm _ _ (hy_adj₁ ku.1)
      | inr kv => exact False.elim hab.2
  · intro a
    cases a with
    | inl i =>
      change c (if i.val = 0 then x₀ else x₁) = false
      split_ifs <;> assumption
    | inr ku =>
      change c (y_emb ku.1) = true
      exact hy_col ku.1

/-- `starRooted` has upper bound exponent `3 / 2`. -/
theorem hasExponentUpperBound_starRooted {t : ℕ} (ht : 0 < t) :
    starRooted.HasExponentUpperBound t (3 / 2 : ℝ) := by
  have h12 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by ring
  rw [h12]
  refine starRooted.hasExponentUpperBound_of_almostRegular (by norm_num) (fun K _ => ?_)
  let C₀ : ℝ := 2 * (t : ℝ) + 2
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    positivity
  refine ⟨C₀, hC₀_pos, fun m δ G _ c hm_pos hvalid hdeg hδ_ge => ?_⟩
  by_contra hnot_copy
  have hm_pow_ge_one : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    calc (1 : ℝ)
      _ = (m : ℝ) ^ (0 : ℝ) := (Real.rpow_zero (m : ℝ)).symm
      _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have hδ_gt_2 : (2 : ℝ) < (δ : ℝ) := by
    have hC₀_gt_2 : 2 < C₀ := by
      dsimp [C₀]
      have : (0 : ℝ) < 2 * (t : ℝ) := by positivity
      linarith
    calc (2 : ℝ)
      _ < C₀ * 1 := by linarith
      _ ≤ C₀ * (m : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hm_pow_ge_one (le_of_lt hC₀_pos)
      _ ≤ (δ : ℝ) := hδ_ge
  have hδ_ge_2 : 2 ≤ δ := by
    have : 2 < δ := by exact_mod_cast hδ_gt_2
    omega
  -- Count triples `(x₀, y, x₁)` with `c y = true` and `x₀ ≠ x₁ ∈ N_G(y)`
  let Y := (univ : Finset (Fin m)).filter (fun y => c y = true)
  have hsum_Y_deg : m * δ ≤ 2 * ∑ y ∈ Y, G.degree y := by
    have hpart : (∑ y ∈ Y, G.degree y) +
        (∑ x ∈ (univ : Finset (Fin m)).filter (fun x => c x = false), G.degree x) =
        ∑ v : Fin m, G.degree v := by
      have hfilter_not : (univ : Finset (Fin m)).filter (fun x => ¬ c x = true) =
          (univ : Finset (Fin m)).filter (fun x => c x = false) := by
        ext x; cases c x <;> simp
      rw [← hfilter_not]
      exact Finset.sum_filter_add_sum_filter_not univ (fun v => c v = true) (fun v => G.degree v)
    have heq_sides : (∑ y ∈ Y, G.degree y) =
        ∑ x ∈ (univ : Finset (Fin m)).filter (fun x => c x = false), G.degree x := by
      have h1 : ∑ y ∈ Y, G.degree y =
          ∑ y : Fin m, ∑ x : Fin m, (if c y = true ∧ G.Adj y x then 1 else 0) := by
        rw [sum_filter]
        refine sum_congr rfl (fun y _ => ?_)
        by_cases hcy : c y = true
        · rw [if_pos hcy, ← card_neighborFinset_eq_degree]
          have hnbd : G.neighborFinset y = univ.filter (fun x => G.Adj y x) := by
            ext x; simp [mem_neighborFinset]
          rw [hnbd, card_filter]
          refine sum_congr rfl (fun x _ => ?_)
          simp [hcy]
        · simp [hcy]
      have h2 : (∑ x ∈ (univ : Finset (Fin m)).filter (fun x => c x = false), G.degree x) =
          ∑ x : Fin m, ∑ y : Fin m, (if c x = false ∧ G.Adj x y then 1 else 0) := by
        rw [sum_filter]
        refine sum_congr rfl (fun x _ => ?_)
        by_cases hcx : c x = false
        · rw [if_pos hcx, ← card_neighborFinset_eq_degree]
          have hnbd : G.neighborFinset x = univ.filter (fun y => G.Adj x y) := by
            ext y; simp [mem_neighborFinset]
          rw [hnbd, card_filter]
          refine sum_congr rfl (fun y _ => ?_)
          simp [hcx]
        · simp [hcx]
      rw [h1, h2, sum_comm]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
      have hiff : (c y = true ∧ G.Adj y x) ↔ (c x = false ∧ G.Adj x y) := by
        constructor
        · rintro ⟨hcy, hadj⟩
          have hne := hvalid y x hadj
          refine ⟨?_, G.symm.symm _ _ hadj⟩
          cases h : c x <;> simp_all
        · rintro ⟨hcx, hadj⟩
          have hne := hvalid x y hadj
          refine ⟨?_, G.symm.symm _ _ hadj⟩
          cases h : c y <;> simp_all
      by_cases h : c y = true ∧ G.Adj y x
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    have hsum_all : m * δ ≤ ∑ v : Fin m, G.degree v := by
      calc m * δ
        _ = ∑ _v : Fin m, δ := by simp
        _ ≤ ∑ v : Fin m, G.degree v := sum_le_sum (fun v _ => (hdeg v).1)
    omega
  -- Double count pairs `(x₀, x₁)` with `x₀ ≠ x₁` and common neighbor `y ∈ Y`
  let Pairs := (univ : Finset (Fin m × Fin m)).filter (fun p =>
    p.1 ≠ p.2 ∧ c p.1 = false ∧ c p.2 = false)
  have hlower_triples : m * δ * (δ - 1) ≤
      2 * ∑ p ∈ Pairs, #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) := by
    have hswap : (∑ p ∈ Pairs, #(G.neighborFinset p.1 ∩ G.neighborFinset p.2)) =
        ∑ y ∈ Y, #(Pairs.filter (fun p => y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2)) := by
      have hsub_Y : ∀ p ∈ Pairs, G.neighborFinset p.1 ∩ G.neighborFinset p.2 ⊆ Y := by
        intro p hp y hy
        rw [mem_filter] at hp ⊢
        refine ⟨mem_univ _, ?_⟩
        have hadj : G.Adj p.1 y := (G.mem_neighborFinset p.1 y).mp (mem_inter.mp hy).1
        have hne := hvalid p.1 y hadj
        have hp1 : c p.1 = false := hp.2.2.1
        cases h : c y <;> simp_all
      calc (∑ p ∈ Pairs, #(G.neighborFinset p.1 ∩ G.neighborFinset p.2))
        _ = ∑ p ∈ Pairs, ∑ y ∈ Y,
              (if y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0) := by
            refine sum_congr rfl (fun p hp => ?_)
            have hfilter : (G.neighborFinset p.1 ∩ G.neighborFinset p.2) =
                Y.filter (fun y => y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2) := by
              ext y
              simp only [mem_filter]
              exact ⟨fun hy => ⟨hsub_Y p hp hy, hy⟩, fun h => h.2⟩
            conv_lhs => rw [hfilter]
            rw [card_filter]
        _ = ∑ y ∈ Y, ∑ p ∈ Pairs,
              (if y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0) := sum_comm
        _ = ∑ y ∈ Y,
              #(Pairs.filter (fun p => y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2)) := by
            refine sum_congr rfl (fun y _ => ?_)
            rw [card_filter]
    rw [hswap]
    have hy_bound : ∀ y ∈ Y, G.degree y * (δ - 1) ≤
        #(Pairs.filter (fun p => y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2)) := by
      intro y hy
      have hcy : c y = true := (mem_filter.mp hy).2
      let fib : Fin m → Finset (Fin m × Fin m) := fun z =>
        ((G.neighborFinset y).erase z).map
          ⟨fun x₁ => (z, x₁), fun _ _ h => (Prod.ext_iff.mp h).2⟩
      have hbiUnion : (G.neighborFinset y).biUnion fib ⊆
          Pairs.filter (fun p => y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2) := by
        intro p hp
        rw [mem_biUnion] at hp
        rcases hp with ⟨x₀, hx₀_nbd, hx₁_map⟩
        dsimp [fib] at hx₁_map
        rw [mem_map] at hx₁_map
        rcases hx₁_map with ⟨x₁, hx₁_erase, rfl⟩
        rw [mem_erase] at hx₁_erase
        have hadj₀ : G.Adj y x₀ := (G.mem_neighborFinset y x₀).mp hx₀_nbd
        have hadj₁ : G.Adj y x₁ := (G.mem_neighborFinset y x₁).mp hx₁_erase.2
        have hcx₀ : c x₀ = false := by
          have := hvalid y x₀ hadj₀
          cases h : c x₀ <;> simp_all
        have hcx₁ : c x₁ = false := by
          have := hvalid y x₁ hadj₁
          cases h : c x₁ <;> simp_all
        rw [mem_filter]
        refine ⟨mem_filter.mpr ⟨mem_univ _, hx₁_erase.1.symm, hcx₀, hcx₁⟩, ?_⟩
        exact mem_inter.mpr ⟨(G.mem_neighborFinset x₀ y).mpr (G.symm.symm _ _ hadj₀),
          (G.mem_neighborFinset x₁ y).mpr (G.symm.symm _ _ hadj₁)⟩
      have hdisj : Set.PairwiseDisjoint (G.neighborFinset y : Set (Fin m)) fib := by
        intro x₀ _ x₀' _ hne
        change Disjoint (fib x₀) (fib x₀')
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        dsimp [fib] at hp₁ hp₂
        rw [mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩
        rcases hp₂ with ⟨_, _, heq⟩
        exact hne (Prod.ext_iff.mp heq).1.symm
      calc G.degree y * (δ - 1)
        _ = #(G.neighborFinset y) * (δ - 1) := by rw [card_neighborFinset_eq_degree]
        _ = ∑ _x₀ ∈ G.neighborFinset y, (δ - 1) := by simp
        _ ≤ ∑ x₀ ∈ G.neighborFinset y, #(fib x₀) := by
            refine sum_le_sum (fun x₀ hx₀ => ?_)
            dsimp [fib]
            rw [card_map, card_erase_of_mem hx₀, card_neighborFinset_eq_degree]
            have := (hdeg y).1
            omega
        _ = #((G.neighborFinset y).biUnion fib) := (card_biUnion hdisj).symm
        _ ≤ _ := card_le_card hbiUnion
    calc m * δ * (δ - 1)
      _ ≤ (2 * ∑ y ∈ Y, G.degree y) * (δ - 1) := Nat.mul_le_mul_right _ hsum_Y_deg
      _ = 2 * ∑ y ∈ Y, G.degree y * (δ - 1) := by rw [mul_assoc, sum_mul]
      _ ≤ 2 * ∑ y ∈ Y, #(Pairs.filter (fun p => y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2)) :=
          Nat.mul_le_mul_left 2 (sum_le_sum hy_bound)
  have hupper_triples :
      ∑ p ∈ Pairs, #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) ≤ m * m * t := by
    calc ∑ p ∈ Pairs, #(G.neighborFinset p.1 ∩ G.neighborFinset p.2)
      _ ≤ ∑ _p ∈ Pairs, t := by
          refine sum_le_sum (fun p hp => ?_)
          rcases (mem_filter.mp hp).2 with ⟨hne, hp1, hp2⟩
          exact le_of_lt (card_common_neighbors_lt_of_not_starRooted_copy
            hvalid hnot_copy hne hp1 hp2)
      _ = #Pairs * t := by simp
      _ ≤ #(univ : Finset (Fin m × Fin m)) * t :=
          Nat.mul_le_mul_right t (card_le_card (subset_univ _))
      _ = m * m * t := by simp
  have hnat_ineq : m * (δ * δ) ≤ m * (4 * m * t) := by
    have h1 : δ * δ ≤ 2 * (δ * (δ - 1)) := by
      have : δ ≤ 2 * (δ - 1) := by omega
      calc δ * δ
        _ ≤ δ * (2 * (δ - 1)) := Nat.mul_le_mul_left δ this
        _ = 2 * (δ * (δ - 1)) := by ring
    nlinarith
  have hδ_sq_le : δ * δ ≤ 4 * t * m := by
    have := Nat.le_of_mul_le_mul_left hnat_ineq hm_pos
    linarith
  have hδ_sq_real : (δ : ℝ) ^ (2 : ℝ) ≤ ((2 * (t : ℝ)) ^ 2) * (m : ℝ) := by
    have hcast : (δ : ℝ) * (δ : ℝ) ≤ 4 * (t : ℝ) * (m : ℝ) := by exact_mod_cast hδ_sq_le
    have hpow2 : (δ : ℝ) ^ (2 : ℝ) = (δ : ℝ) * (δ : ℝ) := by
      norm_num [ show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast ]
      ring
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h4t : 4 * (t : ℝ) * (m : ℝ) ≤ ((2 * (t : ℝ)) ^ 2) * (m : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    rw [hpow2]
    exact hcast.trans h4t
  have hδ_le_2tm : (δ : ℝ) ≤ (2 * (t : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hrpow := Real.rpow_le_rpow (by positivity) hδ_sq_real (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : ((δ : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = (δ : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs : (((2 * (t : ℝ)) ^ 2) * (m : ℝ)) ^ (1 / 2 : ℝ) =
        (2 * (t : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have : (2 * (t : ℝ)) ^ 2 = (2 * (t : ℝ)) ^ (2 : ℝ) := by
        norm_num [ show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast ]
      rw [this, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hlt_C₀ : (2 * (t : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ) < C₀ * (m : ℝ) ^ (1 / 2 : ℝ) := by
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    dsimp [C₀]
    linarith
  linarith

/-- Iterated densification of `starRooted` gives upper bound exponent `2 - 1 / (2 + d)`. -/
theorem hasExponentUpperBound_starRooted_densifyIter {t : ℕ} (ht : 0 < t) (d : ℕ) :
    (starRooted.densifyIter d).HasExponentUpperBound t
      ((2 : ℝ) - ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + (d : ℝ) * ((1 : ℕ) : ℝ))) := by
  have hbase : starRooted.HasExponentUpperBound t ((2 : ℝ) - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) := by
    have : (2 : ℝ) - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
    rw [this]
    exact hasExponentUpperBound_starRooted ht
  exact starRooted.hasExponentUpperBound_densifyIter Nat.one_pos (by omega : 1 ≤ 2) hbase d

end Erdos571







