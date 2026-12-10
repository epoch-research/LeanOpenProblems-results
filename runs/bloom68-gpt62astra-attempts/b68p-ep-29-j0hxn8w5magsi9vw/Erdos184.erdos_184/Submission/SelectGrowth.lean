import Submission.SelectSeed

/-! Stage-ordered rich growth, with all cuts returned on the original vertex type. -/

namespace EG184
open Finset EG184Rich

/-- Cut counts commute with relabelling both shores along an embedding. -/
theorem selector_cut_map {I V : Type*} (G : SimpleGraph V) (f : I ↪ V) (X Y : Finset I) :
    cut G (X.map f) (Y.map f) = cut (G.comap f) X Y := by
  classical
  simp only [cut, sum_map, filter_map, card_map, Function.comp_apply]
  rfl

/-- Transport the ambient cut certificate to the actual subtype graph on `D`. -/
theorem CutExpands.induce {V : Type*} {G : SimpleGraph V} {D : Finset V} [Fintype (D : Set V)]
    {u : ℕ} (h : CutExpands G D u) : CutExpands (G.induce (D : Set V)) univ u := by
  classical
  intro X Y hd hu
  let f : (D : Set V) ↪ V := Function.Embedding.subtype _
  have he : (univ : Finset (D : Set V)).map f = D := by ext v; simp [f]
  have hU : X ∪ Y = univ := by ext x; simpa only [mem_union] using Finset.ext_iff.mp hu x
  have hh := h.partition _ _ ((disjoint_map f).mpr hd) (by rw [← map_union, hU, he])
  simpa only [selector_cut_map, card_map, SimpleGraph.induce, f, Function.Embedding.coe_subtype] using hh

open scoped Classical in
private theorem selector_card_subtype {V : Type*} {X D : Finset V} (h : X ⊆ D) :
    (X.subtype (· ∈ D)).card = X.card := by
  simpa only [card_map] using congrArg card (subtype_map_of_mem (p := (· ∈ D)) h)

open scoped Classical in
/-- The rich-order lemma on an ambient *subset* `D`. Strictly smaller ranks
suffice; the tie-breaking order is supplied internally. -/
theorem selector_ranked_cut {V : Type*} (G : SimpleGraph V) {S D : Finset V} (hSD : S ⊆ D)
    (rank : D → ℕ) {d : ℕ} (hd : d ≤ D.card) (hs : CutExpands G S d)
    (hr : ∀ x : D, x.val ∉ S → 2*d ≤
      (univ.filter fun y : D => rank y < rank x ∧ G.Adj x.val y.val).card)
    (X Y : Finset V) (hxy : Disjoint X Y) (hU : X ∪ Y = D) :
    d^2 * min X.card Y.card ≤ D.card * cut G X Y := by
  classical
  let e := Fintype.equivFin D
  let key (x : D) := toLex (rank x, e x)
  have hinj : Function.Injective key := fun x y h =>
    e.injective (congrArg (fun z => (ofLex z).2) h)
  let : LinearOrder D := LinearOrder.lift' key hinj
  let : DecidableEq D := LinearOrder.toDecidableEq
  have hearlier {x y : D} (h : rank y < rank x) : y < x :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  let f : D ↪ V := Function.Embedding.subtype _
  let S' := S.subtype (· ∈ D)
  have hSmap : S'.map f = S := subtype_map_of_mem hSD
  have hs' (T : Finset D) :
      d * min (T ∩ S').card (S' \ T).card ≤ cut (G.comap f) (T ∩ S') (S' \ T) := by
    have hdis : Disjoint (T ∩ S') (S' \ T) := by
      rw [inter_comm]; exact (disjoint_sdiff_inter ..).symm
    have hun : T ∩ S' ∪ (S' \ T) = S' := by rw [union_comm, inter_comm, sdiff_union_inter]
    have hh := hs _ _ ((disjoint_map f).mpr hdis) (by rw [← map_union, hun, hSmap])
    simpa only [selector_cut_map, card_map] using hh
  have hr' (x : D) (hx : x ∉ S') : 2*d ≤
      (univ.filter fun y : D => y < x ∧ (G.comap f).Adj x y).card := by
    apply (hr x (fun h => hx (mem_subtype.mpr h))).trans
    apply card_le_card
    intro y hy
    obtain ⟨hu, hlt, ha⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hu, hearlier hlt, ha⟩
  let X' := X.subtype (· ∈ D)
  let Y' := Y.subtype (· ∈ D)
  have hXD : X ⊆ D := hU ▸ subset_union_left
  have hYD : Y ⊆ D := hU ▸ subset_union_right
  have hcomp : X'ᶜ = Y' := by
    ext x
    have hor : x.val ∈ X ∨ x.val ∈ Y := mem_union.mp (hU.symm ▸ x.property)
    have hex : x.val ∈ X → x.val ∈ Y → False := fun hx hy => disjoint_left.mp hxy hx hy
    simp only [X', Y', mem_compl, mem_subtype]
    tauto
  have hh := rich_order_cut (G.comap f) S' d (by simpa only [Fintype.card_coe] using hd) hs' hr' X'
  rw [hcomp, ← selector_cut_map G f, Fintype.card_coe] at hh
  simpa only [X', Y', selector_card_subtype hXD, selector_card_subtype hYD,
    subtype_map_of_mem hXD, subtype_map_of_mem hYD, f] using hh

section Layers
variable {V : Type*} [Fintype V]

open scoped Classical in
/-- A single simultaneous addition. The old vertices do not need to pass a test. -/
noncomputable def selectorGrow (G : SimpleGraph V) (A : Finset V) (h : ℕ) : Finset V :=
  A ∪ univ.filter fun x => h ≤ (A.filter (G.Adj x)).card

open scoped Classical in
theorem selectorGrow_outer_lt (G : SimpleGraph V) (A : Finset V) (h : ℕ) {x : V}
    (hx : x ∉ selectorGrow G A h) : (A.filter (G.Adj x)).card < h := by
  exact lt_of_not_ge (fun ha => hx (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ha⟩)))

theorem selectorGrow_boundary [DecidableEq V] (G : SimpleGraph V) (A : Finset V) (h : ℕ) :
    cut G A (selectorGrow G A h)ᶜ ≤ Fintype.card V * h := by
  classical
  rw [cut_comm]
  calc
    _ ≤ ∑ _x ∈ (selectorGrow G A h)ᶜ, h := sum_le_sum fun _ hx =>
      (selectorGrow_outer_lt G A h (mem_compl.mp hx)).le
    _ = (selectorGrow G A h)ᶜ.card * h := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)

/-- Layer `0` is the seed. A vertex entering at `i+1` passed threshold `h (i+1)`
against layer `i`, not against other simultaneous additions. -/
noncomputable def selectorLayer (G : SimpleGraph V) (S : Finset V) (h : ℕ → ℕ) : ℕ → Finset V
  | 0 => S
  | i+1 => selectorGrow G (selectorLayer G S h i) (h (i+1))

theorem selectorLayer_mono (G : SimpleGraph V) (S : Finset V) (h : ℕ → ℕ) :
    Monotone (selectorLayer G S h) :=
  monotone_nat_of_le_succ fun _ => by classical exact subset_union_left

open scoped Classical in
/-- Order vertices by their first successful stage, then apply the ranked cut lemma.
The relevant richness is the *minimum* threshold to date, independent of the number of layers. -/
theorem selectorLayer_cut (G : SimpleGraph V) (S : Finset V) (h : ℕ → ℕ) (j d : ℕ)
    (hd : d ≤ (selectorLayer G S h j).card) (hseed : CutExpands G S d)
    (hth : ∀ i, i+1 ≤ j → 2*d ≤ h (i+1)) (X Y : Finset V) (hxy : Disjoint X Y)
    (hU : X ∪ Y = selectorLayer G S h j) :
    d^2 * min X.card Y.card ≤ (selectorLayer G S h j).card * cut G X Y := by
  classical
  let L := selectorLayer G S h
  let D := L j
  have hSD : S ⊆ D := selectorLayer_mono G S h (Nat.zero_le j)
  have hit (x : D) : ∃ i, x.val ∈ L i := ⟨j, x.property⟩
  let rank (x : D) := Nat.find (hit x)
  apply selector_ranked_cut G hSD rank hd hseed _ X Y hxy hU
  intro x hx
  have hmem : x.val ∈ L (rank x) := Nat.find_spec (hit x)
  have hle : rank x ≤ j := Nat.find_min' (hit x) x.property
  cases he : rank x with
  | zero => rw [he] at hmem; exact (hx hmem).elim
  | succ i =>
    have hij : i+1 ≤ j := he ▸ hle
    have hnmem : x.val ∉ L i := Nat.find_min (hit x) (show i < rank x by omega)
    rw [he] at hmem
    obtain hold | hnew := mem_union.mp hmem
    · exact (hnmem hold).elim
    let T := (L i).filter (G.Adj x.val)
    have hcard : h (i+1) ≤ T.card := (mem_filter.mp hnew).2
    have hTD : T ⊆ D := (filter_subset ..).trans (selectorLayer_mono G S h (Nat.le_of_succ_le hij))
    apply (hth i hij).trans (hcard.trans _)
    rw [← selector_card_subtype hTD]
    apply card_le_card
    intro y hy
    obtain ⟨hyL, ha⟩ := mem_filter.mp (mem_subtype.mp hy)
    have hyi : rank y ≤ i := Nat.find_min' (hit y) hyL
    exact mem_filter.mpr ⟨mem_univ _, by omega, ha⟩

end Layers
end EG184
