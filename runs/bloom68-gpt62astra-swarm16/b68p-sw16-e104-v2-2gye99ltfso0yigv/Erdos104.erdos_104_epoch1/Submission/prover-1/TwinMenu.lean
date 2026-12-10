import Mathlib
/-! Paired circumcircles. -/
namespace TwinMenu
open Finset
variable {α ι A C E : Type*}
def smallSubsets (U : Finset α) (S : ℕ) : Finset (Finset α) :=
  U.powerset.filter fun T => T.card ≤ S
@[simp] theorem mem_smallSubsets {U T : Finset α} {S : ℕ} :
    T ∈ smallSubsets U S ↔ T ⊆ U ∧ T.card ≤ S := by
  simp [smallSubsets]
theorem card_smallSubsets_le (U : Finset α) (S : ℕ) :
    (smallSubsets U S).card ≤ (1 + U.card) ^ S := by
  classical
  have hcover : smallSubsets U S ⊆ (range (S + 1)).biUnion (fun k => U.powersetCard k) := by
    intro T hT
    obtain ⟨hsub, hsize⟩ := mem_smallSubsets.mp hT
    exact mem_biUnion.mpr ⟨T.card, mem_range.mpr (Nat.lt_succ_of_le hsize),
      mem_powersetCard.mpr ⟨hsub, rfl⟩⟩
  calc
    (smallSubsets U S).card ≤ _ := card_le_card hcover
    _ ≤ ∑ k ∈ range (S + 1), (U.powersetCard k).card := card_biUnion_le
    _ ≤ ∑ k ∈ range (S + 1), U.card ^ k * S.choose k := by
      apply sum_le_sum
      intro k hk
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans
        (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))))
    _ = (1 + U.card) ^ S := by simpa [Nat.add_comm] using (add_pow U.card 1 S).symm
def testerMenu [DecidableEq A] (F : Finset (Finset A)) (S : ℕ) : Finset (Finset (A × A)) :=
  F.biUnion fun W => smallSubsets (W ×ˢ W) S
@[simp] theorem mem_testerMenu [DecidableEq A] {F : Finset (Finset A)} {S : ℕ}
    {T : Finset (A × A)} :
    T ∈ testerMenu F S ↔ ∃ W ∈ F, T ⊆ W ×ˢ W ∧ T.card ≤ S := by
  simp [testerMenu]
theorem card_testerMenu_le [DecidableEq A] (F : Finset (Finset A)) (S : ℕ) :
    (testerMenu F S).card ≤ ∑ W ∈ F, (1 + W.card ^ 2) ^ S := by
  calc
    (testerMenu F S).card ≤ ∑ W ∈ F, (smallSubsets (W ×ˢ W) S).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun W _ => by simpa [pow_two] using card_smallSubsets_le (W ×ˢ W) S
def pinsFor [DecidableEq A] [DecidableEq C] (P : Finset ι) (tester : ι → Finset (A × A))
    (pin : ι → C) (T : Finset (A × A)) : Finset C :=
  (P.filter fun p => tester p = T).image pin
def edgeFiber [DecidableEq A] [DecidableEq C] (G : Finset E) (aLabel : E → A)
    (cLabel : E → C) (a : A) (c : C) : Finset E :=
  G.filter fun e => aLabel e = a ∧ cLabel e = c
def edgeUsers [DecidableEq E] (P : Finset ι) (selected : ι → Finset E) (e : E) : Finset ι :=
  P.filter fun p => e ∈ selected p
structure ChargeBounds [DecidableEq A] [DecidableEq C] [DecidableEq E]
    (P : Finset ι) (G : Finset E) (tester : ι → Finset (A × A)) (pin : ι → C)
    (selected : ι → Finset E) (aLabel : E → A) (cLabel : E → C) (L M J : ℕ) : Prop where
  pins_le : ∀ T ∈ P.image tester, (pinsFor P tester pin T).card ≤ L
  witness : ∀ p ∈ P, ∃ e ∈ G,
    e ∈ selected p ∧ aLabel e ∈ (tester p).image Prod.fst ∧ cLabel e = pin p ∧
      (edgeUsers P selected e).card ≤ J
  codegree_le : ∀ a c, (edgeFiber G aLabel cLabel a c).card ≤ M
private theorem card_biUnion_le_mul {I : Finset ι} [DecidableEq α] {B : ι → Finset α} {n : ℕ}
    (h : ∀ i ∈ I, (B i).card ≤ n) : (I.biUnion B).card ≤ n * I.card := by
  calc
    (I.biUnion B).card ≤ ∑ i ∈ I, (B i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, n := sum_le_sum h
    _ = n * I.card := by simp [Nat.mul_comm]
namespace ChargeBounds
variable [DecidableEq A] [DecidableEq C] [DecidableEq E]
  {P : Finset ι} {G : Finset E} {tester : ι → Finset (A × A)} {pin : ι → C}
  {selected : ι → Finset E} {aLabel : E → A} {cLabel : E → C} {L M J S : ℕ}
  (h : ChargeBounds P G tester pin selected aLabel cLabel L M J)
theorem of_uniform_overlap (hpins : ∀ T ∈ P.image tester, (pinsFor P tester pin T).card ≤ L)
    (hw : ∀ p ∈ P, ∃ e ∈ G,
      e ∈ selected p ∧ aLabel e ∈ (tester p).image Prod.fst ∧ cLabel e = pin p)
    (hcodegree : ∀ a c, (edgeFiber G aLabel cLabel a c).card ≤ M)
    (hoverlap : ∀ e ∈ G, (edgeUsers P selected e).card ≤ J) :
    ChargeBounds P G tester pin selected aLabel cLabel L M J := by
  refine ⟨hpins, ?_, hcodegree⟩
  intro p hp
  obtain ⟨e, heG, heP, ha, hc⟩ := hw p hp
  exact ⟨e, heG, heP, ha, hc, hoverlap e heG⟩
include h
theorem card_testerFiber_le {T : Finset (A × A)} (hT : T ∈ P.image tester) :
    (P.filter fun p => tester p = T).card ≤ J * M * (T.image Prod.fst).card * L := by
  classical
  let Q := P.filter fun p => tester p = T
  let labels := T.image Prod.fst
  let pins := pinsFor P tester pin T
  let pairs := labels ×ˢ pins
  let ground := pairs.biUnion fun ac => edgeFiber G aLabel cLabel ac.1 ac.2
  let candidates := ground.filter fun e => (edgeUsers P selected e).card ≤ J
  have hcand : candidates.card ≤ M * pairs.card :=
    (card_filter_le _ _).trans (card_biUnion_le_mul fun ac _ => h.codegree_le ac.1 ac.2)
  have hcover : Q ⊆ candidates.biUnion (edgeUsers P selected) := by
    intro p hp
    obtain ⟨hpP, hpT⟩ := mem_filter.mp hp
    obtain ⟨e, heG, heP, ha, hc, hload⟩ := h.witness p hpP
    have hpair : (aLabel e, pin p) ∈ pairs :=
      mem_product.mpr ⟨by simpa only [labels, hpT] using ha, mem_image_of_mem pin hp⟩
    have he : e ∈ ground := mem_biUnion.mpr ⟨_, hpair, mem_filter.mpr ⟨heG, rfl, hc⟩⟩
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hload⟩, mem_filter.mpr ⟨hpP, heP⟩⟩
  calc
    Q.card ≤ (candidates.biUnion (edgeUsers P selected)).card := card_le_card hcover
    _ ≤ J * candidates.card := card_biUnion_le_mul fun _ he => (mem_filter.mp he).2
    _ ≤ J * (M * pairs.card) := Nat.mul_le_mul_left _ hcand
    _ ≤ J * M * labels.card * L := by
      rw [show pairs.card = labels.card * pins.card from card_product ..]
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (J * M * labels.card) (h.pins_le T hT)
theorem card_le_tester_count (hsize : ∀ p ∈ P, (tester p).card ≤ S) :
    P.card ≤ J * M * S * L * (P.image tester).card := by
  calc
    P.card = ∑ T ∈ P.image tester, (P.filter fun p => tester p = T).card :=
      card_eq_sum_card_image tester P
    _ ≤ ∑ _T ∈ P.image tester, J * M * S * L := by
      apply sum_le_sum
      intro T hT
      obtain ⟨p, hp, hpT⟩ := mem_image.mp hT
      have hf : (T.image Prod.fst).card ≤ S := card_image_le.trans (hpT ▸ hsize p hp)
      exact (h.card_testerFiber_le hT).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf))
    _ = _ := by simp [Nat.mul_comm]
variable {F : Finset (Finset A)} {wins : ι → Finset A}
theorem packet_bound (hlist : ∀ p ∈ P, wins p ∈ F)
    (hsupport : ∀ p ∈ P, tester p ⊆ wins p ×ˢ wins p) (hsize : ∀ p ∈ P, (tester p).card ≤ S) :
    P.card ≤ J * M * S * L * ∑ W ∈ F, (1 + W.card ^ 2) ^ S := by
  apply (h.card_le_tester_count hsize).trans
  apply Nat.mul_le_mul_left
  apply (card_le_card ?_).trans (card_testerMenu_le F S)
  intro T hT
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
  exact mem_testerMenu.mpr ⟨wins p, hlist p hp, hsupport p hp, hsize p hp⟩
end ChargeBounds
theorem exists_disjoint_mates [DecidableEq C] {D : Finset C} {mate : C → C} {s : ℕ}
    (hinj : Set.InjOn mate (D : Set C)) (hne : ∀ c ∈ D, c ≠ mate c) (hsize : 4 * s ≤ D.card) :
    ∃ U ⊆ D, U.card = s ∧ (∀ c ∈ U, ({c, mate c} : Finset C).card = 2) ∧
      (U : Set C).PairwiseDisjoint (fun c => ({c, mate c} : Finset C)) := by
  induction s generalizing D with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < D.card by omega)
    let B : Finset C := {c, mate c}
    let pre := D.filter fun x => mate x ∈ B
    let R := D \ (B ∪ pre)
    have hB : B.card = 2 := card_pair (hne c hc)
    have hpre : pre.card ≤ B.card := card_le_card_of_injOn mate (fun _ hx => (mem_filter.mp hx).2)
      (fun _ hx _ hy hxy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy)
    have hR : R ⊆ D := sdiff_subset
    have hRsize : 4 * s ≤ R.card := by
      have h₁ : D.card ≤ R.card + (B ∪ pre).card := card_le_card_sdiff_add_card
      have h₂ := card_union_le B pre
      omega
    obtain ⟨U, hU, hcard, _, hdisj⟩ := ih (D := R)
      (fun _ hx _ hy hxy => hinj (hR hx) (hR hy) hxy) (fun x hx => hne x (hR hx)) hRsize
    have avoid (x : C) (hx : x ∈ U) : x ∉ B ∧ mate x ∉ B := by
      obtain ⟨hxD, hxban⟩ := mem_sdiff.mp (hU hx)
      exact ⟨fun h => hxban (mem_union_left _ h),
        fun h => hxban (mem_union_right _ (mem_filter.mpr ⟨hxD, h⟩))⟩
    have hcU : c ∉ U := fun h => (avoid c h).1 (by simp [B])
    have hUD : insert c U ⊆ D := insert_subset hc (hU.trans hR)
    refine ⟨insert c U, hUD, ?_, fun x hx => card_pair (hne x (hUD hx)), ?_⟩
    · simp [hcU, hcard]
    · rw [coe_insert]
      apply hdisj.insert_of_notMem hcU
      intro x hx
      exact disjoint_insert_right.mpr ⟨(avoid x hx).1, disjoint_singleton_right.mpr (avoid x hx).2⟩
end TwinMenu
