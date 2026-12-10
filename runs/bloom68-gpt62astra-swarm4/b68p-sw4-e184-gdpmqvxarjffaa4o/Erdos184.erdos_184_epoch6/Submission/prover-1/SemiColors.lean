import Submission.SemiSchema

/-! Connected-component tags for blocks and bounds on edges between different tags. -/

namespace Erdos184.Semi

open Finset SimpleGraph

variable {V : Type*}

/-- Choose one block per connected component, independently of the starting block. -/
private noncomputable def blockRep {P : Finset (Finset V)} (J : SimpleGraph ↥P) (i : ↥P) : ↥P :=
  Quotient.out (s := J.reachableSetoid) (J.connectedComponentMk i)

open scoped Classical in
/-- A covered vertex is tagged by its block's component representative. Uncovered
vertices receive the empty tag. -/
noncomputable def regionTag (P : Finset (Finset V)) (J : SimpleGraph ↥P) (x : V) : Finset V :=
  if h : ∃ i : ↥P, x ∈ i.val then (blockRep J h.choose).val else ∅

open scoped Classical in
private lemma exists_block {P : Finset (Finset V)} {x : V} (hx : x ∈ P.biUnion id) :
    ∃ i : ↥P, x ∈ i.val := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
  exact ⟨⟨p, hp⟩, hxp⟩

private lemma regionTag_of_mem {P : Finset (Finset V)} (J : SimpleGraph ↥P)
    (hdis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) {i : ↥P} {x : V} (hx : x ∈ i.val) :
    regionTag P J x = (blockRep J i).val := by
  classical
  have h : ∃ j : ↥P, x ∈ j.val := ⟨i, hx⟩
  have heq : h.choose = i := by
    by_contra hne
    exact disjoint_left.mp (hdis _ h.choose.prop _ i.prop (fun e => hne (Subtype.ext e)))
      h.choose_spec hx
  rw [regionTag, dif_pos h, heq]

/-- On a disjoint family, equality of vertex tags detects reachability of their blocks. -/
theorem regionTag_eq_iff {P : Finset (Finset V)} (J : SimpleGraph ↥P)
    (hdis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) {i j : ↥P} {u v : V}
    (hu : u ∈ i.val) (hv : v ∈ j.val) : regionTag P J u = regionTag P J v ↔ J.Reachable i j := by
  rw [regionTag_of_mem J hdis hu, regionTag_of_mem J hdis hv, Subtype.coe_inj]
  exact (Quotient.out_inj (s := J.reachableSetoid)).trans ConnectedComponent.eq

open scoped Classical in
/-- Every tag used on a covered set is itself a block. -/
theorem card_tags_le {P : Finset (Finset V)} (J : SimpleGraph ↥P) {B : Finset V}
    (hB : B ⊆ P.biUnion id) : (B.image (regionTag P J)).card ≤ P.card := by
  apply card_le_card
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  have h := exists_block (hB hx)
  rw [regionTag, dif_pos h]
  exact (blockRep J h.choose).prop

/-- Count a set by covering it with uniformly bounded cells, allowing overlaps. -/
private lemma card_le_of_cover {α ι : Type*} [Fintype ι] {E : Finset α} {k : ℕ}
    (S : ι → Finset α) (hS : ∀ i, (S i).card ≤ k) (cover : ∀ e ∈ E, ∃ i, e ∈ S i) :
    E.card ≤ Fintype.card ι * k := by
  classical
  have h : E ⊆ univ.biUnion S := by
    intro e he
    obtain ⟨i, hi⟩ := cover e he
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  calc E.card ≤ (univ.biUnion S).card := card_le_card h
       _ ≤ (univ : Finset ι).card * k := card_biUnion_le_card_mul _ _ _ (fun i _ => hS i)
       _ = _ := by rw [card_univ]

open scoped Classical in
/-- With endpoint `π e = x` fixed, one block containing `x` suffices: only the
opposing block index varies in the cover. This applies in either orientation. -/
private lemma card_endpoint_fiber {α : Type*} {P : Finset (Finset V)} {E : Finset α} {k : ℕ}
    (π : α → V) (S : ↥P → ↥P → Finset α) (hcovered : ∀ e ∈ E, π e ∈ P.biUnion id)
    (cover : ∀ e ∈ E, ∀ i : ↥P, π e ∈ i.val → ∃ j, e ∈ S i j)
    (hS : ∀ i j x, ((S i j).filter (fun e => π e = x)).card ≤ k) (x : V) :
    (E.filter (fun e => π e = x)).card ≤ P.card * k := by
  by_cases hx : x ∈ P.biUnion id
  · obtain ⟨i, hi⟩ := exists_block hx
    rw [← Fintype.card_coe P]
    apply card_le_of_cover (fun j => (S i j).filter (fun e => π e = x)) (fun j => hS i j x)
    intro e he
    obtain ⟨he, heq⟩ := mem_filter.mp he
    obtain ⟨j, hj⟩ := cover e he i (heq ▸ hi)
    exact ⟨j, mem_filter.mpr ⟨hj, heq⟩⟩
  · have hempty : E.filter (fun e => π e = x) = ∅ :=
      filter_eq_empty_iff.mpr fun e he heq => hx (heq ▸ hcovered e he)
    simp [hempty]

open scoped Classical in
/-- Distinct component tags can only exchange weak crossing edges. The total count
uses two block indices; each endpoint fiber uses only one free block index. -/
theorem weakPair_from_cross {G : SimpleGraph V} {P : Finset (Finset V)} {r : ℕ}
    (K : CrossData G P r) (hnblocks : P.card ≤ r^3)
    (hdis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) {B : Finset V}
    (hB : B ⊆ P.biUnion id) (hdrop : Disjoint B K.drop) : WeakPair G B (regionTag P K.J) r := by
  let T (i j : ↥P) : Finset (V × V) :=
    if K.J.Reachable i j then ∅ else across G (i.val \ K.drop) (j.val \ K.drop)
  have small (i j : ↥P) : (T i j).card ≤ r^1120 ∧ FiberBound (T i j) (r^400) := by
    by_cases h : K.J.Reachable i j
    · simp [T, h, FiberBound]
    · simp only [T, if_neg h]
      exact K.weak i j (by rintro rfl; exact h Reachable.rfl) (fun hij => h hij.reachable)
  constructor
  intro a b hab E
  have ends {e : V × V} (he : e ∈ E) :
      (e.1 ∈ B ∧ regionTag P K.J e.1 = a) ∧ (e.2 ∈ B ∧ regionTag P K.J e.2 = b) ∧
        G.Adj e.1 e.2 := by simpa only [E, mem_across, mem_filter] using he
  have covered {e : V × V} (he : e ∈ E) : e.1 ∈ P.biUnion id ∧ e.2 ∈ P.biUnion id :=
    ⟨hB (ends he).1.1, hB (ends he).2.1.1⟩
  have memT {e : V × V} (he : e ∈ E) {i j : ↥P} (hi : e.1 ∈ i.val) (hj : e.2 ∈ j.val) :
      e ∈ T i j := by
    obtain ⟨⟨hu, ha⟩, ⟨hv, hb⟩, hadj⟩ := ends he
    have hno : ¬ K.J.Reachable i j := by
      intro h
      apply hab
      rw [← ha, ← hb]
      exact (regionTag_eq_iff K.J hdis hi hj).2 h
    simp only [T, if_neg hno]
    exact mem_across.mpr ⟨mem_sdiff.mpr ⟨hi, disjoint_left.mp hdrop hu⟩,
      mem_sdiff.mpr ⟨hj, disjoint_left.mp hdrop hv⟩, hadj⟩
  constructor
  · calc E.card ≤ Fintype.card (↥P × ↥P) * r^1120 := by
           apply card_le_of_cover (fun ij : ↥P × ↥P => T ij.1 ij.2) (fun ij => (small ij.1 ij.2).1)
           intro e he
           obtain ⟨i, hi⟩ := exists_block (covered he).1
           obtain ⟨j, hj⟩ := exists_block (covered he).2
           exact ⟨(i, j), memT he hi hj⟩
         _ = (P.card * P.card) * r^1120 := by simp
         _ ≤ (r^3 * r^3) * r^1120 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hnblocks hnblocks)
         _ = r^1126 := by rw [← pow_add, ← pow_add]
  · have cost : P.card * r^400 ≤ r^403 := calc
      _ ≤ r^3 * r^400 := Nat.mul_le_mul_right _ hnblocks
      _ = r^403 := by rw [← pow_add]
    constructor
    · intro x
      refine (card_endpoint_fiber Prod.fst T (fun _ he => (covered he).1) ?_
        (fun i j => (small i j).2.1) x).trans cost
      intro e he i hi
      obtain ⟨j, hj⟩ := exists_block (covered he).2
      exact ⟨j, memT he hi hj⟩
    · intro x
      refine (card_endpoint_fiber Prod.snd (fun j i => T i j) (fun _ he => (covered he).2) ?_
        (fun j i => (small i j).2.2) x).trans cost
      intro e he j hj
      obtain ⟨i, hi⟩ := exists_block (covered he).1
      exact ⟨i, memT he hi hj⟩

end Erdos184.Semi
