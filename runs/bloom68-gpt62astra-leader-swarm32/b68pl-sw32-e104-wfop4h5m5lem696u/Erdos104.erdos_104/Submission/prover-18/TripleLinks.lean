import Submission.TripleSeed

/-! # Deterministically allocating matching rows to all sites
Bounded co-degree suffices: first take local maximal matchings, then a
capacitated Hall transversal for the resulting lists of pairs.  No vertex of
the original core is discarded.
-/
namespace Erdos104.Seed.Allocation
open Finset
open Erdos104.Seed
open scoped BigOperators
noncomputable section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A row family without any repeated entry in either ordered endpoint slot. -/
def Matched (M : Finset (α×β)) : Prop := Set.InjOn Prod.fst (M : Set (α×β)) ∧ Set.InjOn Prod.snd (M : Set (α×β))

/-- Selecting a maximal matching loses at most the sum of the two degree caps. -/
theorem local_rows (V : Finset (α×β)) {l r : ℕ} (hl : ∀x, (V.filter (fun t => t.1=x)).card ≤ l)
    (hr : ∀y, (V.filter (fun t => t.2=y)).card ≤ r) :
    ∃ M⊆V, Matched M ∧ V.card ≤ M.card*(l+r) := by
  classical
  let all := V.powerset.filter Matched
  have hne : all.Nonempty := ⟨∅,by simp [all,Matched]⟩
  obtain ⟨M,hm,hmax⟩ := all.exists_max_image Finset.card hne
  obtain ⟨hmV,hmL,hmR⟩ : M⊆V ∧ Matched M := ⟨mem_powerset.mp (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  let neigh (p : α×β) := V.filter (fun t => t.1=p.1) ∪ V.filter (fun t => t.2=p.2)
  have caps (p : α×β) : (neigh p).card ≤ l+r := (card_union_le ..).trans (add_le_add (hl p.1) (hr p.2))
  refine ⟨M,hmV,⟨hmL,hmR⟩,?_⟩
  apply (le_trans (b:=#(M.biUnion neigh))) _ (Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => caps p))
  apply card_le_card; intro x hx
  by_contra hn
  have no (y) (hy : y∈M) : y.1≠x.1 ∧ y.2≠x.2 := by
    constructor
    · intro ee; exact hn <| mem_biUnion.mpr ⟨y,hy,mem_union_left _ (mem_filter.mpr ⟨hx,ee.symm⟩)⟩
    · intro ee; exact hn <| mem_biUnion.mpr ⟨y,hy,mem_union_right _ (mem_filter.mpr ⟨hx,ee.symm⟩)⟩
  have hxM : x∉M := fun hh => (no x hh).1 rfl
  have hin : insert x M∈all := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hmV),?_⟩
    unfold Matched; rw [coe_insert,Set.injOn_insert hxM,Set.injOn_insert hxM]
    exact ⟨⟨hmL,fun ⟨y,hy,ee⟩ => (no y hy).1 ee⟩,⟨hmR,fun ⟨y,hy,ee⟩ => (no y hy).2 ee⟩⟩
  have hh := hmax _ hin; rw [card_insert_of_notMem hxM] at hh; omega

/-- Hall with `L` clones per root: rows occur in at most `J` original lists,
and each list has at least `J*L` elements. -/
theorem allocate [Fintype α] (A : α→Finset β) {L J : ℕ} (hJ : 0<J)
    (hbig : ∀i,J*L≤(A i).card) (hcap : ∀x : β,(univ.filter (fun i => x∈A i)).card≤J) :
    ∃ f : α×Fin L → β, Function.Injective f ∧ ∀q, f q∈A q.1 := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun q : α×Fin L => A q.1)).mp
  intro T
  let P := T.image Prod.fst
  let V := P.biUnion A
  have h0 : T.card≤P.card*L := by
    have H : T ⊆ P×ˢ(univ : Finset (Fin L)) := fun q hq => mem_product.mpr ⟨mem_image_of_mem _ hq,mem_univ _⟩
    simpa using card_le_card H
  have ha (p) (hp : p∈P) : bipartiteAbove (fun p x => x∈A p) V p = A p := by
    ext x; simp only [bipartiteAbove,mem_filter,and_iff_right_iff_imp]; exact fun hx => subset_biUnion_of_mem A hp hx
  have hb (x : β) : (bipartiteBelow (fun p x => x∈A p) P x).card≤J :=
    (card_le_card (filter_subset_filter _ (subset_univ P))).trans (hcap x)
  have hsum : P.card*(J*L) ≤ V.card*J := calc
    _ = ∑ _p∈P, J*L := by simp
    _ ≤ ∑ p∈P, (bipartiteAbove (fun p x => x∈A p) V p).card := sum_le_sum (fun i hi => (hbig i).trans_eq (by rw [ha i hi]))
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _x∈V,J := sum_le_sum (fun x _ => hb x)
    _ = _ := by simp
  have hV : V⊆T.biUnion (fun q => A q.1) := by
    intro b hb; obtain ⟨p,hp,hbp⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨q,hq,hbp⟩
  have hPv : P.card*L ≤ V.card := Nat.le_of_mul_le_mul_right (by simpa [mul_assoc,mul_comm L J] using hsum) hJ
  exact h0.trans (hPv.trans (card_le_card hV))

/-- A single deterministic row array fulfilling all three `Links` axioms.
`V i` consists of the ordered partner pairs witnessed at site `i`.
No requirement that the allocation choose the same mark in other site stars. -/
theorem matching_links [Fintype α] (V : α→Finset (α×α)) {L k J : ℕ} (hk : 0<k) (hJ : 0<J)
    (hbig : ∀i, (J*L)*(k+k) ≤ (V i).card)
    (hl : ∀i x, ((V i).filter (fun p => p.1=x)).card ≤ k)
    (hr : ∀i x, ((V i).filter (fun p => p.2=x)).card ≤ k)
    (hg : ∀x : α×α,(univ.filter (fun i => x∈V i)).card≤J) :
    ∃ h : Links α L, ∀i a, (h.left i a,h.right i a) ∈ V i := by
  classical
  choose A hAV hA hsize using fun i => local_rows (V i) (hl i) (hr i)
  have hbig' (p) : J*L ≤ (A p).card := Nat.le_of_mul_le_mul_right ((hbig p).trans (hsize p)) (by omega)
  have hc' (x : α×α) : (univ.filter (fun i => x∈A i)).card≤J :=
    (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,hAV i (mem_filter.mp hi).2⟩)).trans (hg x)
  obtain ⟨f,hinj,hf⟩ := allocate A hJ hbig' hc'
  let h : Links α L := {
    left p i := (f (p,i)).1
    right p i := (f (p,i)).2
    il p := fun {i j} h => congrArg Prod.snd (hinj ((hA p).1 (hf (p,i)) (hf (p,j)) h))
    ir p := fun {i j} h => congrArg Prod.snd (hinj ((hA p).2 (hf (p,i)) (hf (p,j)) h))
    pair_sep := fun h1 h2 => congrArg Prod.fst (hinj (Prod.ext h1 h2)) }
  exact ⟨h,fun i a => hAV i (hf (i,a))⟩

/-- Marked support test using actual ordered partner pairs, independent of
which injective row indexing is used to sample them. -/
def entry {L : ℕ} (h : Links α L) (p : α) (i : Fin L) := (h.left p i,h.right p i)
def tripleAt {L : ℕ} (h : Links α L) (p : α) (t : Triple.Trip (Fin L)) : Triple.Trip (α×α) :=
  (entry h p t.1, entry h p t.2.1, entry h p t.2.2)

/-- Supply a local test (such as a rational decoder test) with density on
all sufficiently large peer lists. Its admissible witnesses in actual stars
then suffice for the all-site sampling bound, with no global conflict
assumption on the original stars. -/
theorem actual_seeds [Fintype α] (V : α→Finset (α×α)) {L k J t B : ℕ} (hk : 0<k) (hJ : 0<J)
    (hbig : ∀i,(J*L)*(k+k) ≤ (V i).card)
    (hl : ∀i x, ((V i).filter (fun p => p.1=x)).card ≤ k)
    (hr : ∀i x, ((V i).filter (fun p => p.2=x)).card ≤ k)
    (hg : ∀x : α×α, (univ.filter (fun i => x∈V i)).card ≤ J)
    (ht : 0<t) (hB : 0<B) (htL : t^12 ≤ L)
    (pass : α → Triple.Trip (α×α) → Prop) [∀ i,DecidablePred (pass i)]
    (dense : ∀i (w : Fin L ↪ α×α), (∀r,w r∈V i) → L^3≤B*(univ.filter
      (fun t : Triple.Trip (Fin L) => pass i (w t.1,w t.2.1,w t.2.2))).card) :
    ∃ (h : Links α L) (S : Finset α), (∀i r,entry h i r∈V i) ∧
      (let G := fun i => univ.filter (fun t => pass i (tripleAt h i t))
       ∀i,(Triple.layer h G (Triple.layer h G leaf)).valid S i) ∧ (S.card:ℝ) ≤
       ((793^3*B^14*(Nat.log 2 (Fintype.card α)+1)+1:ℕ):ℝ)*(36*(Fintype.card α:ℝ)/(t:ℝ)^7)+36 := by
  obtain ⟨h,hin⟩ := matching_links V hk hJ hbig hl hr hg
  let G := fun i => univ.filter (fun t => pass i (tripleAt h i t))
  have hd (i) : L^3≤B*(G i).card := dense i ⟨entry h i,fun _ _ hh => h.il i (congrArg Prod.fst hh)⟩ (hin i)
  obtain ⟨S,hS,hsz⟩ := Triple.masked_two_layer_seeds ht hB htL h G hd
  exact ⟨h,S,hin,hS,hsz⟩

end
end Erdos104.Seed.Allocation
