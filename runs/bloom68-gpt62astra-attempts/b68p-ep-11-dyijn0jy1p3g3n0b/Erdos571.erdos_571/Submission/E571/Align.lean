import Submission.E571.FamilyUpper
import Submission.E571.Trees

/-!
# Aligning a labelled root fan

`RootedGraph.repin` keeps the old roots, makes a set `S` of private labels into
additional roots, and deletes exactly the edges internal to the enlarged roots.
Its edges correspond under `RootedGraph.repinEdges` to the original unordered
edges incident to the remaining private labels.

For `a` private labels and `t > 0`, `FamilyUpper.HasRootFan.exists_repin_power`
extracts a clean `t`-power of *some* proper repinning from a fan with at least
`((t - 1) * a * a) ^ a + 1` distinct labelled copies. `Align.exists_repin_copy`
tracks which input copy is used on every petal. This gives a reduction to
simultaneous freeness of the repinned family, not to freeness of a singleton.
-/

set_option autoImplicit false

namespace Erdos571.Trees.RootedGraph

open Finset SimpleGraph

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Forget the new root/private partition, without changing any vertex label. -/
def repinVertex (R : Type*) (S : Finset P) : (R ⊕ S) ⊕ ↥(univ \ S) ≃ R ⊕ P :=
  let rest : ↥(univ \ S) ≃ {p : P // p ∉ S} :=
    Equiv.subtypeEquivRight fun p => by simp
  (Equiv.sumAssoc ..).trans ((Equiv.refl R).sumCongr
    (((Equiv.refl S).sumCongr rest).trans (Equiv.sumCompl (· ∈ S))))

variable {R : Type*}

@[simp] theorem repinVertex_old (S : Finset P) (r : R) :
    repinVertex R S (.inl (.inl r)) = .inl r := rfl

@[simp] theorem repinVertex_pin (S : Finset P) (p : S) :
    repinVertex R S (.inl (.inr p)) = .inr p.val := rfl

@[simp] theorem repinVertex_private (S : Finset P) (p : ↥(univ \ S)) :
    repinVertex R S (.inr p) = .inr p.val := rfl

variable (T : RootedGraph R P)

/-- Pin `S` at its original roles. Keep an original edge iff at least one of its
endpoints is still private; in particular the enlarged roots are independent. -/
def repin (S : Finset P) : RootedGraph (R ⊕ S) ↥(univ \ S) where
  graph := {
    Adj := fun x y => T.graph.Adj (repinVertex R S x) (repinVertex R S y) ∧
      (x.isRight ∨ y.isRight)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => T.graph.irrefl h.1⟩ }
  roots_independent := fun _ _ h => by simpa using h.2

theorem repin_adj (S : Finset P) (x y : (R ⊕ S) ⊕ ↥(univ \ S)) :
    (T.repin S).graph.Adj x y ↔ T.graph.Adj (repinVertex R S x) (repinVertex R S y) ∧
      (x.isRight ∨ y.isRight) := Iff.rfl

/-- An injective homomorphism, not in general an induced embedding. -/
def repinCopy (S : Finset P) : (T.repin S).graph.Copy T.graph :=
  ⟨⟨repinVertex R S, fun h => h.1⟩, (repinVertex R S).injective⟩

/-- Exactly the original unordered edges incident to a remaining private label. -/
noncomputable def repinEdges (S : Finset P) : (T.repin S).graph.edgeSet ≃ T.Incident (univ \ S) := by
  let f (d : (T.repin S).graph.edgeSet) : T.Incident (univ \ S) :=
    ⟨(T.repinCopy S).mapEdgeSet d, by
      obtain ⟨p, hp⟩ := (T.repin S).exists_private_mem d
      exact ⟨p.val, p.prop, Sym2.mem_map.mpr ⟨.inr p, hp, rfl⟩⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => (T.repinCopy S).mapEdgeSet.injective
    (congrArg Subtype.val h), ?_⟩
  rintro ⟨⟨d, hd⟩, p, hp, hm⟩
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hm
  let w := (repinVertex R S).symm v
  have hw : repinVertex R S w = v := (repinVertex R S).apply_symm_apply _
  have hadj : (T.repin S).graph.Adj (.inr ⟨p, hp⟩) w :=
    ⟨by rw [repinVertex_private, hw]; exact hd, Or.inl rfl⟩
  refine ⟨⟨s(Sum.inr ⟨p, hp⟩, w), hadj⟩, Subtype.ext (Subtype.ext ?_)⟩
  change s(.inr p, repinVertex R S w) = s(.inr p, v)
  rw [hw]

@[simp] theorem repinEdges_val (S : Finset P) (d : (T.repin S).graph.edgeSet) :
    (T.repinEdges S d).val.val = d.val.map (repinVertex R S) := rfl

@[simp] theorem repin_card_edges (S : Finset P) :
    Nat.card (T.repin S).graph.edgeSet = Nat.card (T.Incident (univ \ S)) :=
  Nat.card_congr (T.repinEdges S)

/-- For the power, label each edge by its petal and its original incident edge. -/
noncomputable def repinPowerEdges (S : Finset P) (t : ℕ) :
    Fin t × T.Incident (univ \ S) ≃ ((T.repin S).power t).edgeSet :=
  ((Equiv.refl _).prodCongr (T.repinEdges S).symm).trans ((T.repin S).powerEdges t)

/-- Number of edge constraints in a clean power of the repinning. -/
theorem repin_power_card_edges (S : Finset P) (t : ℕ) :
    Nat.card ((T.repin S).power t).edgeSet = t * Nat.card (T.Incident (univ \ S)) := by
  rw [power_card_edges, repin_card_edges]

/-- The original balance inequality applies directly to the repinned edge count. -/
theorem repin_density_ge [Finite R] (hT : T.Balanced) (S : Finset P) :
    (univ \ S).card * Nat.card T.graph.edgeSet ≤ Nat.card (T.repin S).graph.edgeSet * Nat.card P := by
  rw [repin_card_edges]
  exact hT _

end Erdos571.Trees.RootedGraph

namespace Erdos571.Align

open Finset Function

/-- On `S` the rows agree role by role. Off `S` no entry of one row equals
*any* entry of another row (the roles being compared need not be equal). -/
def AlignedRows {I P V : Type*} [Fintype P] [DecidableEq P] (S : Finset P)
    (f : I → P → V) : Prop :=
  (∀ i j (p : S), f i p = f j p) ∧
    Pairwise fun i j => ∀ p q : ↥(univ \ S), f i p ≠ f j q

/-- A uniform number of distinct rows that suffices for `t` aligned petals. -/
def fanThreshold (a t : ℕ) : ℕ := ((t - 1) * a * a) ^ a + 1

private def Apart {I P V : Type*} (f : I → P → V) (U : Finset P) (i j : I) : Prop :=
  ∀ p q : U, f i p ≠ f j q

/-- A maximum packing on `U` hits every row. Record the hit by a packed row
and two roles, so the bound on possible hits does not involve the host. -/
private theorem packing_hits {I P V : Type*} [Fintype I] (f : I → P → V) (U : Finset P)
    (hU : U.Nonempty) : ∃ C : Finset I, (C : Set I).Pairwise (Apart f U) ∧
      ∀ i, ∃ z : ↥C × ↥U × ↥U, f i z.2.1 = f z.1 z.2.2 := by
  classical
  let packs := univ.filter fun C : Finset I => (C : Set I).Pairwise (Apart f U)
  have hne : packs.Nonempty := ⟨∅, by simp [packs]⟩
  obtain ⟨C, hC, hmax⟩ := packs.exists_max_image card hne
  have hsep := (mem_filter.mp hC).2
  refine ⟨C, hsep, fun i => ?_⟩
  by_contra hmiss
  have hoff (j : C) : Apart f U i j := fun p q h => hmiss ⟨(j, p, q), h⟩
  obtain ⟨p, hp⟩ := hU
  have hi : i ∉ C := fun hi => hoff ⟨i, hi⟩ ⟨p, hp⟩ ⟨p, hp⟩ rfl
  have hins : insert i C ∈ packs := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [coe_insert]
    exact hsep.insert fun j hj _ =>
      ⟨hoff ⟨j, hj⟩, fun q p h => hoff ⟨j, hj⟩ p q h.symm⟩
  have hle := hmax _ hins
  rw [card_insert_of_notMem hi] at hle
  omega

/-- Recursion invariant: rows agree off `U`, and there are strictly more than
`B ^ U.card` distinct rows. For `U = ∅` this would say that a constant family
of distinct rows has size greater than one. Thus the kernel is always proper. -/
private theorem alignFrom {P V : Type*} [Fintype P] [DecidableEq P] (t : ℕ) (U : Finset P)
    {I : Type*} [Fintype I] (f : I → P → V) (hf : Injective f)
    (hfix : ∀ i j p, p ∉ U → f i p = f j p)
    (hsize : ((t - 1) * Fintype.card P * Fintype.card P) ^ U.card < Fintype.card I) :
    ∃ (S : Finset P) (σ : Fin t ↪ I), S ⊂ univ ∧ AlignedRows S (f ∘ σ) := by
  classical
  have hU : U.Nonempty := by
    by_contra! h
    have hle : Fintype.card I ≤ 1 := Fintype.card_le_one_iff.mpr fun i j =>
      hf (funext fun p => hfix i j p (by simp [h]))
    exact hle.not_gt (by simpa [h] using hsize)
  obtain ⟨C, hsep, hit⟩ := packing_hits f U hU
  by_cases htC : t ≤ C.card
  · let pick : Fin t ↪ C := (Embedding.nonempty_of_card_le (by simpa using htC)).some
    let σ := pick.trans (Embedding.subtype _)
    obtain ⟨p, hp⟩ := hU
    refine ⟨univ \ U, σ, (ssubset_iff_of_subset (subset_univ _)).mpr
      ⟨p, mem_univ _, fun h => (mem_sdiff.mp h).2 hp⟩, ?_, ?_⟩
    · exact fun i j p => hfix _ _ _ (mem_sdiff.mp p.prop).2
    · intro i j hij p q
      exact hsep (pick i).prop (pick j).prop (σ.injective.ne hij)
        ⟨p.val, by simpa [mem_sdiff] using p.prop⟩ ⟨q.val, by simpa [mem_sdiff] using q.prop⟩
  -- Too few packed rows. Pigeonhole on (packed row, role here, role there).
  let B := (t - 1) * Fintype.card P * Fintype.card P
  let n := B ^ (U.card - 1)
  have hholes : Fintype.card (↥C × ↥U × ↥U) ≤ B := calc
    _ = C.card * U.card * U.card := by simp [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega : C.card ≤ t - 1) U.card_le_univ) U.card_le_univ
  have hcount : Fintype.card (↥C × ↥U × ↥U) * n < Fintype.card I := calc
    _ ≤ B * n := Nat.mul_le_mul_right _ hholes
    _ = B ^ U.card := by rw [show B * n = B ^ (U.card - 1 + 1) from (pow_succ' ..).symm,
                            Nat.sub_add_cancel (card_pos.mpr hU)]
    _ < _ := hsize
  choose hole hhole using hit
  obtain ⟨z, hz⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card hole hcount
  let A := univ.filter fun i => hole i = z
  let g : A ↪ I := Embedding.subtype _
  have hnext : B ^ (U.erase z.2.1).card < Fintype.card A := by
    simpa only [A, Fintype.card_coe, card_erase_of_mem z.2.1.prop] using hz
  have hpin (i : A) : f i.val z.2.1 = f z.1 z.2.2 := by
    simpa only [(mem_filter.mp i.prop).2] using hhole i.val
  have hfix' (i j : A) (p : P) (hp : p ∉ U.erase z.2.1) : f i.val p = f j.val p := by
    by_cases he : p = z.2.1.val
    · subst p; exact (hpin i).trans (hpin j).symm
    · exact hfix _ _ _ fun hpU => hp (mem_erase.mpr ⟨he, hpU⟩)
  obtain ⟨S, σ, hS, halign⟩ := alignFrom t (U.erase z.2.1) (f ∘ g) (hf.comp g.injective) hfix' hnext
  exact ⟨S, σ.trans g, hS, halign⟩
termination_by U.card
decreasing_by exact card_erase_lt_of_mem z.2.1.prop

/-- Coordinate sunflower for distinct tuples. Row-injectivity is not needed
until one wants the aligned rows to give an injective graph placement. -/
theorem coordinate_sunflower {I P V : Type*} [Fintype P] [DecidableEq P] [Fintype I]
    (f : I → P → V) (hf : Injective f) {t : ℕ}
    (hsize : fanThreshold (Fintype.card P) t ≤ Fintype.card I) :
    ∃ (S : Finset P) (σ : Fin t ↪ I), S ⊂ univ ∧ AlignedRows S (f ∘ σ) :=
  alignFrom t univ f hf (fun _ _ p hp => (hp (mem_univ p)).elim) (by simpa [fanThreshold] using hsize)

open SimpleGraph Trees Trees.RootedGraph FamilyUpper

/-- Glue actual rows of the given fan: on each petal, including its enlarged
root set, the copy is exactly the corresponding original placement. -/
private theorem glue_rows {R P V : Type*} [Fintype P] [DecidableEq P]
    {T : RootedGraph R P} {X : SimpleGraph V} {t : ℕ} (ht : 0 < t) (S : Finset P)
    (F : Fin t → T.graph.Copy X) (hroot : ∀ i j r, F i (.inl r) = F j (.inl r))
    (halign : AlignedRows S (fun i p => F i (.inr p))) :
    ∃ c : ((T.repin S).power t).Copy X, ∀ i x, c (petalVertex i x) = F i (repinVertex R S x) := by
  let first : Fin t := ⟨0, ht⟩
  let root (r : R ⊕ S) := F first (repinVertex R S (.inl r))
  let priv (z : Fin t × ↥(univ \ S)) := F z.1 (.inr z.2.val)
  let φ := Sum.elim root priv
  have hroot' (i : Fin t) (r : R ⊕ S) : root r = F i (repinVertex R S (.inl r)) := by
    cases r with
    | inl r => exact hroot first i r
    | inr p => exact halign.1 first i p
  have hrow (i : Fin t) (x : (R ⊕ S) ⊕ ↥(univ \ S)) :
      φ (petalVertex i x) = F i (repinVertex R S x) := by
    cases x with
    | inl r => exact hroot' i r
    | inr p => rfl
  have hinj : Injective φ := by
    refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
    · exact (F first).injective.comp ((repinVertex R S).injective.comp Sum.inl_injective)
    · rintro ⟨i, p⟩ ⟨j, q⟩ h
      change F i (.inr p.val) = F j (.inr q.val) at h
      have hij : i = j := by_contra fun hn => halign.2 hn p q h
      subst j
      exact Prod.ext rfl (Subtype.ext (Sum.inr.inj ((F i).injective h)))
    · intro r z h
      have hh : repinVertex R S (.inl r) = repinVertex R S (.inr z.2) :=
        (F z.1).injective ((hroot' z.1 r).symm.trans h)
      exact Sum.inl_ne_inr ((repinVertex R S).injective hh)
  refine ⟨⟨⟨φ, ?_⟩, hinj⟩, hrow⟩
  intro x y hxy
  obtain ⟨i, a, b, hab, rfl, rfl⟩ := (T.repin S).power_adj.mp hxy
  rw [hrow, hrow]
  exact (F i).toHom.map_adj hab.1

/-- Witness-preserving version: select petals from the specified fan without
moving any old root, and pin each additional common value at a single role. -/
theorem exists_repin_copy {R P V : Type*} [Fintype P] [DecidableEq P]
    {T : RootedGraph R P} {X : SimpleGraph V} {M t : ℕ} (ht : 0 < t)
    (hM : fanThreshold (Fintype.card P) t ≤ M) (ρ : R → V) (F : Fin M ↪ T.graph.Copy X)
    (hroot : ∀ i r, F i (.inl r) = ρ r) :
    ∃ (S : Finset P) (σ : Fin t ↪ Fin M), S ⊂ univ ∧ ∃ c : ((T.repin S).power t).Copy X,
      ∀ i x, c (petalVertex i x) = F (σ i) (repinVertex R S x) := by
  let f (i : Fin M) (p : P) := F i (.inr p)
  have hf : Injective f := by
    intro i j h
    apply F.injective
    apply Copy.ext
    rintro (r | p)
    · exact (hroot i r).trans (hroot j r).symm
    · exact congrFun h p
  obtain ⟨S, σ, hS, halign⟩ := coordinate_sunflower f hf (t := t) (by simpa using hM)
  exact ⟨S, σ, hS, glue_rows ht S (fun i => F (σ i))
    (fun i j r => (hroot _ r).trans (hroot _ r).symm) halign⟩

end Erdos571.Align

namespace Erdos571.FamilyUpper

open Finset Trees Align

/-- A large labelled fan contains a clean `t`-power after pinning a *proper*
set of private roles. The host and the original root set need not be finite. -/
theorem HasRootFan.exists_repin_power {R P V : Type*} [Fintype P] [DecidableEq P]
    {T : RootedGraph R P} {X : SimpleGraph V} {M t : ℕ} (hfan : HasRootFan T X M)
    (ht : 0 < t) (hM : fanThreshold (Fintype.card P) t ≤ M) :
    ∃ S : Finset P, S ⊂ univ ∧ ((T.repin S).power t).IsContained X := by
  obtain ⟨ρ, F, hroot⟩ := hfan
  obtain ⟨S, _, hS, c, _⟩ := exists_repin_copy ht hM ρ F hroot
  exact ⟨S, hS, ⟨c⟩⟩

/-- `Fin`-indexed specialization with the threshold instantiated and a witness
that at least one original private role is still private. -/
theorem fin_hasRootFan_exists_repin {r a t : ℕ} {V : Type*} {T : RootedGraph (Fin r) (Fin a)}
    {X : SimpleGraph V} (ht : 0 < t) (hfan : HasRootFan T X (fanThreshold a t)) :
    ∃ S : Finset (Fin a), (univ \ S).Nonempty ∧ ((T.repin S).power t).IsContained X := by
  obtain ⟨S, hS, hc⟩ := hfan.exists_repin_power ht (by simp)
  exact ⟨S, sdiff_nonempty.mpr hS.not_ge, hc⟩

/-- The direction needed for simultaneous exclusion. Freeness of the unpinned
power alone is not the hypothesis. -/
theorem not_hasRootFan_of_repin_free {R P V : Type*} [Fintype P] [DecidableEq P]
    {T : RootedGraph R P} {X : SimpleGraph V} {M t : ℕ} (ht : 0 < t)
    (hM : fanThreshold (Fintype.card P) t ≤ M)
    (hfree : ∀ S : Finset P, S ⊂ univ → ((T.repin S).power t).Free X) : ¬HasRootFan T X M := by
  intro hfan
  obtain ⟨S, hS, hc⟩ := hfan.exists_repin_power ht hM
  exact hfree S hS hc

end Erdos571.FamilyUpper
-- Kernel dependency checks for the repinning and extraction interfaces.
