import Submission.EGCost
import Submission.EGExtractDefs

/-! # Splitting bounded bags into strong banks

A sparse cut is charged to its smaller side. Its vertices move into a set of
at most half their former size, so the charge fits in the decrease in the
potential `s * Nat.log2 s`. Different input bags need only be edge-disjoint.
-/

namespace Erdos184.BackupExtraction
open EG Finset
universe u
variable {V : Type u}

private theorem log2_mono {x y : ℕ} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h

private theorem charge_smaller {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    x * x.log2 + y * y.log2 + x ≤ (x + y) * (x + y).log2 := by
  have h₁ : x.log2 + 1 ≤ (x + y).log2 := by
    rw [← Nat.log2_two_mul hx.ne']
    exact log2_mono (by omega)
  have h₂ : y.log2 ≤ (x + y).log2 := log2_mono (Nat.le_add_left y x)
  calc
    x * x.log2 + y * y.log2 + x = x * (x.log2 + 1) + y * y.log2 := by ring
    _ ≤ x * (x+y).log2 + y * (x+y).log2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ = (x+y) * (x+y).log2 := (Nat.add_mul ..).symm

private theorem charge_cut {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x * x.log2 + y * y.log2 + min x y ≤ (x+y) * (x+y).log2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact charge_smaller hx h
  · rw [min_eq_right h]
    simpa only [Nat.add_comm y x, Nat.add_comm (y*y.log2) (x*x.log2)] using charge_smaller hy h

private theorem induced_supported [DecidableEq (Sym2 V)] (E : Edges V) (X : Finset V) :
    Supported (E ∩ X.sym2) X := fun _ he => mem_sym2_iff.mp (mem_inter.mp he).2

private theorem disjoint_of_domains {E F : Edges V} {X Y : Finset V}
    (hE : Supported E X) (hF : Supported F Y) (hd : Disjoint X Y) : Disjoint E F := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact Finset.disjoint_left.mp hd (hE _ he _ e.out_fst_mem) (hF _ hf _ e.out_fst_mem)

open Classical in
/-- Cover the unordered edges by the two induced edge sets and the image of the
ordered cut. Only an upper bound on the image cardinality is needed. -/
private theorem card_split {E : Edges V} {S : Finset V} (hs : Supported E S) (X : Finset V) :
    E.card ≤ (E ∩ X.sym2).card + (E ∩ (S \ X).sym2).card + (cut E X (S \ X)).card := by
  let Y := S \ X
  let C := (cut E X Y).image (fun p => s(p.1,p.2))
  have cross {x y : V} (hx : x ∈ X) (hy : y ∈ Y) (he : s(x,y) ∈ E) : s(x,y) ∈ C :=
    mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, he⟩, rfl⟩
  have hsub : E ⊆ (E ∩ X.sym2) ∪ (E ∩ Y.sym2) ∪ C := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have hxS := hs _ he x (Sym2.mem_mk_left _ _)
      have hyS := hs _ he y (Sym2.mem_mk_right _ _)
      by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr ⟨hx,hy⟩⟩))
      · exact mem_union_right _ (cross hx (mem_sdiff.mpr ⟨hyS,hy⟩) he)
      · exact mem_union_right _ (Sym2.eq_swap ▸ cross hy (mem_sdiff.mpr ⟨hxS,hx⟩) (Sym2.eq_swap ▸ he))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr
          ⟨mem_sdiff.mpr ⟨hxS,hx⟩, mem_sdiff.mpr ⟨hyS,hy⟩⟩⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))

private theorem small_edgeless {E : Edges V} {S : Finset V} (hl : Loopless E)
    (hs : Supported E S) (hn : S.card ≤ 1) : E = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e
  induction e using Sym2.ind with
  | h x y =>
    intro he
    have h := card_le_one.mp hn x (hs _ he x (Sym2.mem_mk_left _ _))
      y (hs _ he y (Sym2.mem_mk_right _ _))
    subst y
    exact hl x he

private theorem size_of_strong {E : Edges V} {S : Finset V} {a : ℕ}
    (hn : 1 < S.card) (h : Strong E S a) : a ≤ S.card := by
  classical
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
  have hsub : {v} ⊆ S := singleton_subset_iff.mpr hv
  have hrest : 1 ≤ (S \ {v}).card := by rw [card_sdiff_of_subset hsub, card_singleton]; omega
  calc
    a = a * min ({v} : Finset V).card (S \ {v}).card := by simp [min_eq_left hrest]
    _ ≤ (cut E {v} (S \ {v})).card := h {v} hsub
    _ ≤ (({v} : Finset V) ×ˢ (S \ {v})).card := card_filter_le _ _
    _ = (S \ {v}).card := by simp
    _ ≤ S.card := card_le_card sdiff_subset

private def noBanks (E : Edges V) (S : Finset V) (a M : ℕ) : Cores E S a M where
  banks := []
  domains := by simp
  supports := by simp
  strong := by simp
  sizes := by simp
  disjoint := banksDisjoint_nil
  sub := by simp

/-- Append cores extracted from two edge-disjoint subproblems, enlarging only
ambient domains (not the domain of any particular bank). -/
private def joinCores {E E₁ E₂ : Edges V} {S X Y : Finset V} {a M : ℕ}
    (c₁ : Cores E₁ X a M) (c₂ : Cores E₂ Y a M) (hX : X ⊆ S) (hY : Y ⊆ S)
    (h₁ : E₁ ⊆ E) (h₂ : E₂ ⊆ E) (hd : Disjoint E₁ E₂) : Cores E S a M where
  banks := c₁.banks ++ c₂.banks
  domains := List.forall_mem_append.mpr ⟨fun b hb => (c₁.domains b hb).trans hX,
    fun b hb => (c₂.domains b hb).trans hY⟩
  supports := List.forall_mem_append.mpr ⟨c₁.supports, c₂.supports⟩
  strong := List.forall_mem_append.mpr ⟨c₁.strong, c₂.strong⟩
  sizes := List.forall_mem_append.mpr ⟨c₁.sizes, c₂.sizes⟩
  disjoint := banksDisjoint_append.mpr ⟨c₁.disjoint, c₂.disjoint, hd.mono c₁.sub c₂.sub⟩
  sub := by
    classical
    rw [bankEdges_append]
    exact union_subset (c₁.sub.trans h₁) (c₂.sub.trans h₂)

/-- The split tree for one bag. We account for loss additively so that merging
disjoint retained edge sets requires only their union cardinality. -/
private theorem refineBank (E : Edges V) (S : Finset V) (a M : ℕ)
    (hl : Loopless E) (hs : Supported E S) (hb : S.card ≤ M) :
    ∃ c : Cores E S a M, bankMass c.banks ≤ S.card ∧
      E.card ≤ (bankEdges c.banks).card + a * (S.card * S.card.log2) := by
  classical
  by_cases hn : S.card ≤ 1
  · refine ⟨noBanks E S a M, by simp [noBanks], ?_⟩
    simp [noBanks, small_edgeless hl hs hn]
  by_cases hg : Strong E S a
  · let b : Bank V := ⟨S,E⟩
    have hsize := size_of_strong (lt_of_not_ge hn) hg
    let c : Cores E S a M := {
      banks := [b], domains := by simp [b], supports := by simp [b, hs],
      strong := by simp [b, hg], sizes := by simp [b, hsize, hb],
      disjoint := by simp, sub := by simp [b] }
    exact ⟨c, by simp [c,b], by simp [c,b]⟩
  · simp only [Strong, not_forall, not_le] at hg
    obtain ⟨X,hX,hsparse⟩ := hg
    let Y := S \ X
    change (cut E X Y).card < a * min X.card Y.card at hsparse
    have hsum : X.card + Y.card = S.card := by
      rw [Nat.add_comm]; exact card_sdiff_add_card_eq_card hX
    have hmin : 0 < min X.card Y.card := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hsparse
    have hx := hmin.trans_le (min_le_left ..)
    have hy := hmin.trans_le (min_le_right ..)
    have hltX : X.card < S.card := by omega
    have hltY : Y.card < S.card := by omega
    let F := E ∩ X.sym2
    let G := E ∩ Y.sym2
    have hF : F ⊆ E := inter_subset_left
    have hG : G ⊆ E := inter_subset_left
    have hsF : Supported F X := induced_supported E X
    have hsG : Supported G Y := induced_supported E Y
    have hd := disjoint_of_domains hsF hsG (show Disjoint X Y from disjoint_sdiff)
    obtain ⟨cX,mX,eX⟩ := refineBank F X a M (hl.mono hF) hsF (hltX.le.trans hb)
    obtain ⟨cY,mY,eY⟩ := refineBank G Y a M (hl.mono hG) hsG (hltY.le.trans hb)
    refine ⟨joinCores cX cY hX sdiff_subset hF hG hd, ?_, ?_⟩
    · change bankMass (cX.banks ++ cY.banks) ≤ S.card
      rw [bankMass_append, ← hsum]
      exact Nat.add_le_add mX mY
    · change E.card ≤ (bankEdges (cX.banks ++ cY.banks)).card + _
      rw [bankEdges_append, card_union_of_disjoint (hd.mono cX.sub cY.sub)]
      have hcover : E.card ≤ F.card + G.card + (cut E X Y).card := card_split hs X
      have hcharge := Nat.mul_le_mul_left a (charge_cut hx hy)
      rw [hsum] at hcharge
      simp only [Nat.mul_add] at hcharge
      omega
termination_by S.card
decreasing_by all_goals assumption

private theorem refineList {a M : ℕ} {S : Finset V} (B : List (Bank V))
    (domains : ∀ b ∈ B, b.verts ⊆ S) (supports : ∀ b ∈ B, Supported b.edges b.verts)
    (bounded : ∀ b ∈ B, b.verts.card ≤ M) (hd : BanksDisjoint B) (hl : Loopless (bankEdges B)) :
    ∃ c : Cores (bankEdges B) S a M, bankMass c.banks ≤ bankMass B ∧
      (bankEdges B).card ≤ (bankEdges c.banks).card + a * (bankMass B * M.log2) := by
  classical
  induction B with
  | nil => exact ⟨noBanks _ _ _ _, by simp [noBanks], by simp [noBanks]⟩
  | cons b B ih =>
    obtain ⟨hdis,ht⟩ := banksDisjoint_cons.mp hd
    have h₁ : b.edges ⊆ bankEdges (b :: B) := by rw [bankEdges_cons]; exact subset_union_left
    have h₂ : bankEdges B ⊆ bankEdges (b :: B) := by rw [bankEdges_cons]; exact subset_union_right
    have hb := bounded b List.mem_cons_self
    obtain ⟨c₁,m₁,e₁⟩ := refineBank b.edges b.verts a M (hl.mono h₁) (supports b List.mem_cons_self) hb
    obtain ⟨c₂,m₂,e₂⟩ := ih (fun c hc => domains c (List.mem_cons_of_mem b hc))
      (fun c hc => supports c (List.mem_cons_of_mem b hc))
      (fun c hc => bounded c (List.mem_cons_of_mem b hc)) ht (hl.mono h₂)
    refine ⟨joinCores c₁ c₂ (domains b List.mem_cons_self) Subset.rfl h₁ h₂ hdis, ?_, ?_⟩
    · change bankMass (c₁.banks ++ c₂.banks) ≤ bankMass (b :: B)
      rw [bankMass_append, bankMass_cons]
      exact Nat.add_le_add m₁ m₂
    · change (bankEdges (b :: B)).card ≤ (bankEdges (c₁.banks ++ c₂.banks)).card + _
      rw [bankEdges_cons, card_union_of_disjoint hdis, bankEdges_append,
        card_union_of_disjoint (hdis.mono c₁.sub c₂.sub), bankMass_cons, Nat.add_mul, Nat.mul_add]
      have hlog := Nat.mul_le_mul_left a (Nat.mul_le_mul_left b.verts.card (log2_mono hb))
      omega

open Classical in
/-- The `Hsplit` input to the extraction theorem: refine every input bag to
strong banks without increasing mass, losing at most one logarithmic budget. -/
theorem split_banks {V : Type u} [Fintype V] {E : Edges V} {S : Finset V} {M : ℕ}
    (input : BagData E S M) : Loopless E → ∀ a : ℕ, 1 ≤ a →
    ∃ c : Cores E S a M, bankMass c.banks ≤ bankMass input.bags ∧
      (E \ bankEdges c.banks).card ≤ bankMass input.bags * a * (Nat.log2 M + 1) := by
  intro hl a _
  obtain ⟨c,hm,hc⟩ := refineList (a := a) input.bags input.domains input.supports input.bounded
    input.disjoint (by rw [input.edges_eq]; exact hl)
  let result : Cores E S a M := { c with sub := c.sub.trans input.edges_eq.le }
  refine ⟨result, hm, ?_⟩
  rw [card_sdiff_of_subset result.sub]
  change E.card - (bankEdges c.banks).card ≤ _
  have h := (congrArg Finset.card input.edges_eq).ge.trans hc
  have hbudget : a * (bankMass input.bags * M.log2) ≤ bankMass input.bags * a * (M.log2 + 1) := by
    calc
      _ = bankMass input.bags * a * M.log2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  omega

end Erdos184.BackupExtraction
