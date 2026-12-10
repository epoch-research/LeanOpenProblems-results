import FormalConjecturesUtil

/-!
# Intrinsic finite edge-bipartization and its induced-subgraph envelope

All vertex types may lie in arbitrary universes. The invariant uses only
`Finite`, and hence does not depend on a chosen enumeration of the vertices.
-/

open SimpleGraph

namespace E74

universe u v

variable {V : Type u} {W : Type v}

/-- The spanning graph of monochromatic edges of a binary cut. -/
def monoGraph (G : SimpleGraph V) (c : V → Fin 2) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

@[simp] theorem monoGraph_adj (G : SimpleGraph V) (c : V → Fin 2) (x y : V) :
    (monoGraph G c).Adj x y ↔ G.Adj x y ∧ c x = c y := Iff.rfl

/-- The unordered edges left monochromatic by the binary cut `c`. -/
noncomputable def badEdges [Finite V] (G : SimpleGraph V) (c : V → Fin 2) :
    Finset (Sym2 V) := (monoGraph G c).edgeSet.toFinite.toFinset

@[simp] theorem coe_badEdges [Finite V] (G : SimpleGraph V) (c : V → Fin 2) :
    (↑(badEdges G c) : Set (Sym2 V)) = (monoGraph G c).edgeSet := by
  simp [badEdges]

@[simp] theorem mem_badEdges [Finite V] (G : SimpleGraph V) (c : V → Fin 2)
    (x y : V) : s(x, y) ∈ badEdges G c ↔ G.Adj x y ∧ c x = c y := by
  simp [badEdges, SimpleGraph.mem_edgeSet, monoGraph]

theorem badEdges_subset_edgeSet [Finite V] (G : SimpleGraph V) (c : V → Fin 2) :
    (↑(badEdges G c) : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | h x y => exact (mem_badEdges G c x y).mp he |>.1

/-- Intrinsic edge-bipartization number: the least number of bad edges of a cut. -/
noncomputable def tau [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (fun c : V → Fin 2 => (badEdges G c).card))

/-- A minimizing binary cut always exists, including on the empty vertex type. -/
theorem exists_cut [Finite V] (G : SimpleGraph V) :
    ∃ c : V → Fin 2, (badEdges G c).card = tau G :=
  Nat.sInf_mem (s := Set.range (fun c : V → Fin 2 => (badEdges G c).card))
    ⟨(badEdges G (fun _ => 0)).card, ⟨fun _ => 0, rfl⟩⟩

theorem tau_le_of_cut [Finite V] (G : SimpleGraph V) (c : V → Fin 2) :
    tau G ≤ (badEdges G c).card :=
  Nat.sInf_le ⟨c, rfl⟩

/-- `tau` is a natural-number minimum, not an infimum of an empty set. -/
theorem tau_nat [Finite V] (G : SimpleGraph V) :
    IsLeast (Set.range (fun c : V → Fin 2 => (badEdges G c).card)) (tau G) := by
  refine ⟨exists_cut G, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact tau_le_of_cut G c

/-- Deleting all bad edges makes the original cut a proper coloring. -/
theorem delete_badEdges_colorable [Finite V] (G : SimpleGraph V) (c : V → Fin 2) :
    (G.deleteEdges (↑(badEdges G c) : Set (Sym2 V))).Colorable 2 := by
  refine ⟨Coloring.mk c ?_⟩
  intro x y h hxy
  obtain ⟨hG, hE⟩ := SimpleGraph.deleteEdges_adj.mp h
  exact hE ((mem_badEdges G c x y).mpr ⟨hG, hxy⟩)

/-- Any proper coloring after edge deletion has all its original bad edges among
those deleted. No hypothesis that all deleted pairs were edges is needed here. -/
theorem badEdges_subset_of_coloring_deleteEdges [Finite V] (G : SimpleGraph V)
    (E : Set (Sym2 V)) (c : (G.deleteEdges E).Coloring (Fin 2)) :
    (↑(badEdges G c) : Set (Sym2 V)) ⊆ E := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨hG, hc⟩ := (mem_badEdges G c x y).mp he
    by_contra hE
    exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hG, hE⟩) hc

/-- The cut definition agrees exactly with deletion of at most `k` actual edges. -/
theorem tau_le_iff_deleteEdges [Finite V] (G : SimpleGraph V) (k : ℕ) :
    tau G ≤ k ↔ ∃ E : Finset (Sym2 V),
      (↑E : Set (Sym2 V)) ⊆ G.edgeSet ∧ E.card ≤ k ∧
        (G.deleteEdges (↑E : Set (Sym2 V))).Colorable 2 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_cut G
    exact ⟨badEdges G c, badEdges_subset_edgeSet G c, hc ▸ h,
      delete_badEdges_colorable G c⟩
  · rintro ⟨E, _, hE, ⟨c⟩⟩
    exact (tau_le_of_cut G c).trans ((Finset.card_le_card
      (badEdges_subset_of_coloring_deleteEdges G E c)).trans hE)

/-- There is a deletion set of exactly `tau G` actual edges. -/
theorem exists_optimal_deletion [Finite V] (G : SimpleGraph V) :
    ∃ E : Finset (Sym2 V), (↑E : Set (Sym2 V)) ⊆ G.edgeSet ∧
      E.card = tau G ∧ (G.deleteEdges (↑E : Set (Sym2 V))).Colorable 2 := by
  obtain ⟨c, hc⟩ := exists_cut G
  exact ⟨badEdges G c, badEdges_subset_edgeSet G c, hc, delete_badEdges_colorable G c⟩

@[simp] theorem tau_zero_iff [Finite V] (G : SimpleGraph V) :
    tau G = 0 ↔ G.Colorable 2 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_cut G
    have hempty : badEdges G c = ∅ := Finset.card_eq_zero.mp (hc.trans h)
    refine ⟨Coloring.mk c ?_⟩
    intro x y hxy heq
    have := (mem_badEdges G c x y).mpr ⟨hxy, heq⟩
    simp [hempty] at this
  · rintro ⟨c⟩
    have hempty : badEdges G c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      induction e using Sym2.ind with
      | h x y =>
        obtain ⟨hxy, heq⟩ := (mem_badEdges G c x y).mp he
        exact c.valid hxy heq
    exact Nat.eq_zero_of_le_zero (by simpa [hempty] using tau_le_of_cut G c)

theorem positive_of_not_colorable3 [Finite V] (G : SimpleGraph V)
    (hG : ¬ G.Colorable 3) : 0 < tau G := by
  apply Nat.pos_of_ne_zero
  intro hzero
  exact hG (Colorable.mono (by omega) ((tau_zero_iff G).mp hzero))

/-- Pulling back a cut along an injective graph homomorphism cannot increase
its number of bad edges. -/
theorem badEdges_card_le_of_injective_hom [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) (c : W → Fin 2) :
    (badEdges G (c ∘ f)).card ≤ (badEdges H c).card := by
  apply Finset.card_le_card_of_injOn (Sym2.map f)
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hxy, hc⟩ := (mem_badEdges G (c ∘ f) x y).mp he
      exact (mem_badEdges H c (f x) (f y)).mpr ⟨f.map_adj hxy, hc⟩
  · exact (Sym2.map.injective hf).injOn

theorem tau_mono_of_injective_hom [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) : tau G ≤ tau H := by
  obtain ⟨c, hc⟩ := exists_cut H
  exact (tau_le_of_cut G (c ∘ f)).trans
    ((badEdges_card_le_of_injective_hom f hf c).trans_eq hc)

theorem tau_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) : tau G ≤ tau H :=
  tau_mono_of_injective_hom (SimpleGraph.Hom.ofLE h) Function.injective_id

theorem tau_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : tau G = tau H :=
  le_antisymm (tau_mono_of_injective_hom e.toHom e.injective)
    (tau_mono_of_injective_hom e.symm.toHom e.symm.injective)

theorem tau_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    tau (G.induce S) ≤ tau G :=
  tau_mono_of_injective_hom (SimpleGraph.Hom.comap Subtype.val G) Subtype.val_injective

theorem tau_induce_mono [Finite V] (G : SimpleGraph V) {S T : Set V} (h : S ⊆ T) :
    tau (G.induce S) ≤ tau (G.induce T) :=
  tau_mono_of_injective_hom (G.induceHomOfLE h).toHom (G.induceHomOfLE h).injective

/-- Values on induced vertex sets of size at most `n`. -/
def profileValues [Finite V] (G : SimpleGraph V) (n : ℕ) : Set ℕ :=
  {t | ∃ S : Finset V, S.card ≤ n ∧ tau (G.induce (↑S : Set V)) = t}

/-- The finite induced-subgraph envelope, using sizes *at most* `n`. -/
noncomputable def profile [Finite V] (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup (profileValues G n)

theorem profileValues_nonempty [Finite V] (G : SimpleGraph V) (n : ℕ) :
    (profileValues G n).Nonempty :=
  ⟨tau (G.induce (↑(∅ : Finset V) : Set V)), ∅, by simp, rfl⟩

theorem profileValues_bddAbove [Finite V] (G : SimpleGraph V) (n : ℕ) :
    BddAbove (profileValues G n) := by
  refine ⟨tau G, ?_⟩
  rintro t ⟨S, _, rfl⟩
  exact tau_induce_le G S

theorem tau_induce_le_profile_of_card_le [Finite V] (G : SimpleGraph V)
    (S : Finset V) {n : ℕ} (hS : S.card ≤ n) :
    tau (G.induce (↑S : Set V)) ≤ profile G n :=
  le_csSup (profileValues_bddAbove G n) ⟨S, hS, rfl⟩

theorem tau_induce_le_profile [Finite V] (G : SimpleGraph V) (S : Finset V) :
    tau (G.induce (↑S : Set V)) ≤ profile G S.card :=
  tau_induce_le_profile_of_card_le G S le_rfl

theorem profile_le_iff [Finite V] (G : SimpleGraph V) (n k : ℕ) :
    profile G n ≤ k ↔ ∀ S : Finset V, S.card ≤ n → tau (G.induce (↑S : Set V)) ≤ k := by
  constructor
  · intro h S hS
    exact (tau_induce_le_profile_of_card_le G S hS).trans h
  · intro h
    apply csSup_le'
    rintro t ⟨S, hS, rfl⟩
    exact h S hS

theorem profile_mono [Finite V] (G : SimpleGraph V) : Monotone (profile G) := by
  intro n m hnm
  apply (profile_le_iff G n (profile G m)).mpr
  intro S hS
  exact tau_induce_le_profile_of_card_le G S (hS.trans hnm)

theorem profile_le_tau [Finite V] (G : SimpleGraph V) (n : ℕ) :
    profile G n ≤ tau G :=
  (profile_le_iff G n (tau G)).mpr fun S _ => tau_induce_le G S

/-- Every envelope value is witnessed by an induced subgraph. -/
theorem exists_profile_set [Finite V] (G : SimpleGraph V) (n : ℕ) :
    ∃ S : Finset V, S.card ≤ n ∧ tau (G.induce (↑S : Set V)) = profile G n :=
  Nat.sSup_mem (profileValues_nonempty G n) (profileValues_bddAbove G n)

@[simp] theorem profile_at_card [Fintype V] (G : SimpleGraph V) :
    profile G (Fintype.card V) = tau G := by
  classical
  refine le_antisymm (profile_le_tau G _) ?_
  have h := tau_induce_le_profile G (Finset.univ : Finset V)
  have hS : (↑(Finset.univ : Finset V) : Set V) = Set.univ := by ext; simp
  rw [hS] at h
  simpa only [Finset.card_univ, tau_iso (G.induceUnivIso)] using h

theorem profile_attained [Finite V] (G : SimpleGraph V) :
    ∃ n, profile G n = tau G := by
  let _ := Fintype.ofFinite V
  exact ⟨Fintype.card V, profile_at_card G⟩

theorem profile_eq_tau_of_card_le [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hn : Fintype.card V ≤ n) : profile G n = tau G := by
  apply le_antisymm (profile_le_tau G n)
  simpa only [profile_at_card] using profile_mono G hn

/-- Injective graph homomorphisms compare the entire envelope pointwise. -/
theorem profile_mono_of_injective_hom [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) (n : ℕ) : profile G n ≤ profile H n := by
  classical
  apply (profile_le_iff G n (profile H n)).mpr
  intro S hS
  have hmap : Set.MapsTo f (↑S : Set V) (↑(S.image f) : Set W) :=
    fun _ hx => Finset.mem_image_of_mem f hx
  exact (tau_mono_of_injective_hom (SimpleGraph.induceHom f hmap)
    (SimpleGraph.induceHom_injective f hmap hf.injOn)).trans
    (tau_induce_le_profile_of_card_le H (S.image f) (Finset.card_image_le.trans hS))

theorem profile_mono_graph [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (n : ℕ) :
    profile G n ≤ profile H n :=
  profile_mono_of_injective_hom (SimpleGraph.Hom.ofLE h) Function.injective_id n

theorem profile_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) : profile G n = profile H n :=
  le_antisymm (profile_mono_of_injective_hom e.toHom e.injective n)
    (profile_mono_of_injective_hom e.symm.toHom e.symm.injective n)

/-- The set of endpoints of bad edges, with duplicates removed. -/
noncomputable def badVertices [Finite V] (G : SimpleGraph V) (c : V → Fin 2) :
    Finset V := by
  classical
  exact (badEdges G c).biUnion Sym2.toFinset

@[simp] theorem mem_badVertices [Finite V] (G : SimpleGraph V) (c : V → Fin 2) (x : V) :
    x ∈ badVertices G c ↔ ∃ e ∈ badEdges G c, x ∈ e := by
  classical
  simp [badVertices]

theorem badVertices_card_le [Finite V] (G : SimpleGraph V) (c : V → Fin 2) :
    (badVertices G c).card ≤ 2 * (badEdges G c).card := by
  classical
  calc
    (badVertices G c).card ≤ ∑ e ∈ badEdges G c, e.toFinset.card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ badEdges G c, 2 := by
      apply Finset.sum_le_sum
      intro e _
      rw [Sym2.card_toFinset]
      split <;> omega
    _ = 2 * (badEdges G c).card := by simp [Nat.mul_comm]

/-- Both endpoints of every monochromatic edge lie in `badVertices`. -/
theorem bad_edge_endpoints [Finite V] (G : SimpleGraph V) (c : V → Fin 2)
    {x y : V} (hxy : G.Adj x y) (hc : c x = c y) :
    x ∈ badVertices G c ∧ y ∈ badVertices G c := by
  have he := (mem_badEdges G c x y).mpr ⟨hxy, hc⟩
  exact ⟨(mem_badVertices G c x).mpr ⟨s(x, y), he, by simp⟩,
    (mem_badVertices G c y).mpr ⟨s(x, y), he, by simp⟩⟩

theorem adj_color_ne_of_not_mem_badVertices [Finite V] (G : SimpleGraph V)
    (c : V → Fin 2) {x y : V} (hxy : G.Adj x y) (hx : x ∉ badVertices G c) :
    c x ≠ c y :=
  fun hc => hx (bad_edge_endpoints G c hxy hc).1

/-- Agreement on the endpoint set preserves all the original bad edges. -/
theorem badEdges_subset_of_eqOn_badVertices [Finite V] (G : SimpleGraph V)
    (c d : V → Fin 2) (h : Set.EqOn c d (↑(badVertices G c) : Set V)) :
    badEdges G c ⊆ badEdges G d := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨hxy, hc⟩ := (mem_badEdges G c x y).mp he
    obtain ⟨hx, hy⟩ := bad_edge_endpoints G c hxy hc
    apply (mem_badEdges G d x y).mpr
    exact ⟨hxy, (h hx).symm.trans (hc.trans (h hy))⟩

theorem exists_cut_with_small_badVertices [Finite V] (G : SimpleGraph V) :
    ∃ c : V → Fin 2, (badEdges G c).card = tau G ∧
      (badVertices G c).card ≤ 2 * tau G := by
  obtain ⟨c, hc⟩ := exists_cut G
  exact ⟨c, hc, by simpa only [hc] using badVertices_card_le G c⟩

end E74
