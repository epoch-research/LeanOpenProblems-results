import Submission.MakeCopiesChain

/-! # Allocation of distinct copy edges to the jumps of simple cluster chains -/

namespace Erdos184Aux.CopyConstruction

open Finset SimpleGraph

/-- Choose injectively in each fiber. If the pools belonging to different keys
are disjoint, forgetting the key still leaves an injective choice. -/
private theorem allocate_by_key {ι κ ε : Type*} [Fintype ι] [DecidableEq κ]
    (key : ι → κ) (pool : κ → Finset ε)
    (unique : ∀ {p q e}, e ∈ pool p → e ∈ pool q → p = q)
    (room : ∀ p, Fintype.card {i // key i = p} ≤ (pool p).card) :
    ∃ f : ι → ε, Function.Injective f ∧ ∀ i, f i ∈ pool (key i) := by
  classical
  choose emb hem using fun p ↦ Function.Embedding.exists_of_card_le_finset (room p)
  have hmem (p) (x : {i // key i = p}) : emb p x ∈ pool p := hem p ⟨x, rfl⟩
  let g (r : Σ p, {i // key i = p}) : ε := emb r.1 r.2
  have hg : Function.Injective g := by
    rintro ⟨p, x⟩ ⟨q, y⟩ he
    change emb p x = emb q y at he
    have hpq := unique (hmem p x) (he.symm ▸ hmem q y)
    subst q
    exact congrArg (Sigma.mk p) ((emb p).injective he)
  let package (i : ι) : Σ p, {j // key j = p} := ⟨key i, ⟨i, rfl⟩⟩
  have hi : Function.Injective package := fun _ _ h ↦ congrArg (fun r ↦ r.2.val) h
  exact ⟨g ∘ package, hg.comp hi, fun i ↦ hmem _ ⟨i, rfl⟩⟩

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The orientation of an unordered cut edge from the first shore to the second. -/
theorem orient_cut {A B : Finset V} {e : Sym2 V} (he : e ∈ cutEdgeFinset G A B) :
    ∃ x y, x ∈ A ∧ y ∈ B ∧ G.Adj x y ∧ s(x, y) = e := by
  obtain ⟨⟨x, y⟩, hxy, heq⟩ := mem_image.mp he
  obtain ⟨hx, hy, hadj⟩ := G.mk_mem_interedges_iff.mp hxy
  exact ⟨x, y, hx, hy, hadj, heq⟩

/-- The unordered pair of disjoint parts crossed by a given edge is unique. -/
private theorem cut_key_unique {κ : Type*} {C : κ → Finset V}
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) {a b c d : κ} {e : Sym2 V}
    (h₁ : e ∈ cutEdgeFinset G (C a) (C b)) (h₂ : e ∈ cutEdgeFinset G (C c) (C d)) :
    s(a, b) = s(c, d) := by
  have hu {i j : κ} {z : V} (hi : z ∈ C i) (hj : z ∈ C j) : i = j := by
    by_contra h
    exact disjoint_left.mp (hd h) hi hj
  obtain ⟨x, y, hx, hy, _, rfl⟩ := orient_cut h₁
  obtain ⟨u, v, hu', hv', _, he⟩ := orient_cut h₂
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨hu hx hu', hu hy hv'⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨hu hx hv', hu hy hu'⟩)

variable [Fintype V] {S U : Finset V} {q : ℕ}

/-- Allocate one different outside-`A` reservoir edge to every jump. A fiber can
be counted either by the original path indices (full reservoir) or by original
intra-`A` edges of the cut (nonfull reservoir). -/
theorem exists_jump_edges (D : Ready G S U q)
    (P : InteriorPaths G D.A (coarseSmallEdges G q D.C D.F D.A)) (hk : P.k ≤ 2 * U.card)
    (n : Fin P.k → ℕ) (c : ∀ i, Fin (n i + 1) → Fin D.t) (hc : ∀ i, Function.Injective (c i))
    (hw : ∀ i (j : Fin (n i)), ∃ e ∈ (P.path i).edgeSet,
      e ∈ cutEdgeFinset G (D.C (c i j.castSucc)) (D.C (c i j.succ)) ∩ D.A.sym2) :
    ∃ f : (Σ i, Fin (n i)) → Sym2 V, Function.Injective f ∧ ∀ i (j : Fin (n i)),
      f ⟨i, j⟩ ∈ D.F (c i j.castSucc) (c i j.succ) ∩ (D.Aᶜ).sym2 := by
  classical
  let J := Σ i, Fin (n i)
  let left (r : J) := c r.1 r.2.castSucc
  let right (r : J) := c r.1 r.2.succ
  let key (r : J) := s(left r, right r)
  let cut : Sym2 (Fin D.t) → Finset (Sym2 V) := Sym2.lift
    ⟨fun a b ↦ cutEdgeFinset G (D.C a) (D.C b), fun _ _ ↦ cutEdgeFinset_comm ..⟩
  let res : Sym2 (Fin D.t) → Finset (Sym2 V) := Sym2.lift ⟨D.F, D.caps.symm⟩
  let pool (p) := res p ∩ (D.Aᶜ).sym2
  have hsub (p) : pool p ⊆ cut p := by
    induction p using Sym2.ind with | h a b => exact inter_subset_left.trans (D.caps.sub_cut a b)
  have huniq {p p' e} (h : e ∈ pool p) (h' : e ∈ pool p') : p = p' := by
    induction p using Sym2.ind with | h a b =>
      induction p' using Sym2.ind with | h c d =>
        exact cut_key_unique D.part_disj (hsub _ h) (hsub _ h')
  have hne (r : J) : left r ≠ right r := fun h ↦
    (Nat.lt_succ_self r.2.val).ne (congrArg Fin.val (hc r.1 h))
  have row_ext {r s : J} (hi : r.1 = s.1) (he : key r = key s) : r = s := by
    rcases r with ⟨i, j⟩
    rcases s with ⟨i', j'⟩
    change i = i' at hi
    subst i'
    exact congrArg (Sigma.mk i) (jump_injective (hc i) he)
  have hw' (r : J) : ∃ e ∈ (P.path r.1).edgeSet, e ∈ cut (key r) ∩ D.A.sym2 := hw r.1 r.2
  choose wit wit_path wit_cut using hw'
  have room (p) : Fintype.card {r : J // key r = p} ≤ (pool p).card := by
    by_cases used : ∃ r, key r = p
    · obtain ⟨r, rfl⟩ := used
      let X := {s : J // key s = key r}
      -- A request for a small pair would witness a forbidden edge of its own path.
      have rich : q ^ 80 ≤ (D.F (left r) (right r)).card := by
        by_contra! small
        have hbad : wit r ∈ coarseSmallEdges G q D.C D.F D.A := mem_biUnion.mpr
          ⟨(left r, right r), mem_filter.mpr ⟨mem_univ _, hne r, small⟩, wit_cut r⟩
        exact Set.disjoint_left.mp (P.avoid r.1) (wit_path r) hbad
      obtain ⟨hout, hin⟩ := D.caps.rich D.thin (left r) (right r) rich
      change Fintype.card X ≤ (D.F (left r) (right r) ∩ (D.Aᶜ).sym2).card
      by_cases uncapped : (D.F (left r) (right r)).card < 10 * U.card
      · -- Every witness belongs to the reservoir, by maximality at its two unsaturated ends.
        let inside := D.F (left r) (right r) ∩ D.A.sym2
        have hinside (x : X) : wit x.val ∈ inside := by
          have h := wit_cut x.val
          rw [x.prop] at h
          exact mem_inter.mpr ⟨D.caps.covers D.avoid (hne r) uncapped h, (mem_inter.mp h).2⟩
        let f (x : X) : inside := ⟨wit x.val, hinside x⟩
        have hf : Function.Injective f := by
          intro x y h
          have eqw : wit x.val = wit y.val := congrArg Subtype.val h
          have eqi : x.val.1 = y.val.1 := by
            by_contra hh
            exact Set.disjoint_left.mp (P.disjoint hh) (wit_path x.val) (eqw.symm ▸ wit_path y.val)
          exact Subtype.ext (row_ext eqi (x.prop.trans y.prop.symm))
        have hcnt : Fintype.card X ≤ inside.card := by
          simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
        dsimp only [inside] at hcnt
        omega
      · -- In a full reservoir the outside half suffices even without counting witness edges.
        have hf : Function.Injective (fun x : X ↦ x.val.1) := fun x y h ↦
          Subtype.ext (row_ext h (x.prop.trans y.prop.symm))
        have hcnt : Fintype.card X ≤ P.k := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hf
        omega
    · have : IsEmpty {r : J // key r = p} := ⟨fun x ↦ used ⟨x.val, x.prop⟩⟩
      simp only [Fintype.card_eq_zero, Nat.zero_le]
  obtain ⟨f, hf, hmem⟩ := allocate_by_key key pool huniq room
  exact ⟨f, hf, fun i j ↦ hmem ⟨i, j⟩⟩

end Erdos184Aux.CopyConstruction
