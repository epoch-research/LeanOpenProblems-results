import Submission.EGExtractDefs

/-!
# Splitting bags along sparse cuts

The potential of a bag on `s` vertices is `s * a * Nat.log2 s`. At a split, every
vertex on the smaller side drops at least one unit of logarithmic depth. This
pays for all the crossing edges, while summing vertex counts does not increase.
-/

namespace Erdos184.EG

open scoped Classical
variable {V : Type*}

namespace SplitBanks

/-- Edges of the current bag having both endpoints on the specified side. -/
private noncomputable def inside (E : Edges V) (X : Finset V) : Edges V :=
  E.filter fun e ↦ ∀ v ∈ e, v ∈ X

private theorem inside_sub (E : Edges V) (X : Finset V) : inside E X ⊆ E :=
  Finset.filter_subset _ _

private theorem inside_support (E : Edges V) (X : Finset V) : Supported (inside E X) X :=
  fun _ he ↦ (Finset.mem_filter.mp he).2

private theorem inside_disjoint (E : Edges V) (S X : Finset V) :
    Disjoint (inside E X) (inside E (S \ X)) := by
  apply Finset.disjoint_left.mpr
  intro e heX heY
  have hv := Sym2.out_fst_mem e
  exact (Finset.mem_sdiff.mp (inside_support E _ e heY _ hv)).2 (inside_support E _ e heX _ hv)

/-- Map the ordered cut to unordered edges. The two induced edge sets miss only edges
in this image, so surjectivity onto the missing edges suffices. -/
private theorem cross_card {E : Edges V} {S : Finset V} (hs : Supported E S) (X : Finset V) :
    (E \ (inside E X ∪ inside E (S \ X))).card ≤ (cut E X (S \ X)).card := by
  let Y := S \ X
  let f : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  apply le_trans (b := ((cut E X Y).image f).card) _ Finset.card_image_le
  apply Finset.card_le_card
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    obtain ⟨hE, hout⟩ := Finset.mem_sdiff.mp he
    have hxS := hs _ hE x (Sym2.mem_mk_left x y)
    have hyS := hs _ hE y (Sym2.mem_mk_right x y)
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · exact (hout (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hE, Sym2.forall_mem_pair.mpr ⟨hx, hy⟩⟩))).elim
    · refine Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨?_, hE⟩, rfl⟩
      exact Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hyS, hy⟩⟩
    · refine Finset.mem_image.mpr ⟨(y,x), Finset.mem_filter.mpr ⟨?_, ?_⟩, Sym2.eq_swap⟩
      · exact Finset.mem_product.mpr ⟨hy, Finset.mem_sdiff.mpr ⟨hxS, hx⟩⟩
      · exact Sym2.eq_swap (a := x) (b := y) ▸ hE
    · exact (hout (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hE, Sym2.forall_mem_pair.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hx⟩,
          Finset.mem_sdiff.mpr ⟨hyS, hy⟩⟩⟩))).elim

/-- For a nonempty simple graph, a singleton cut witnesses the size restriction. -/
private theorem size_of_strong {E : Edges V} {S : Finset V} {a : ℕ}
    (hl : Loopless E) (hs : Supported E S) (h : Strong E S a) (hne : E.Nonempty) :
    a ≤ S.card := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxS := hs _ he x (Sym2.mem_mk_left x y)
    have hyS := hs _ he y (Sym2.mem_mk_right x y)
    have hxy : y ≠ x := fun heq ↦ hl x (heq ▸ he)
    have hY : 1 ≤ (S \ {x}).card := Finset.card_pos.mpr
      ⟨y, Finset.mem_sdiff.mpr ⟨hyS, by simpa using hxy⟩⟩
    have hcut := h {x} (Finset.singleton_subset_iff.mpr hxS)
    rw [Finset.card_singleton, min_eq_left hY, Nat.mul_one] at hcut
    calc
      a ≤ (cut E {x} (S \ {x})).card := hcut
      _ ≤ (({x} : Finset V) ×ˢ (S \ {x})).card := Finset.card_filter_le _ _
      _ = (S \ {x}).card := by simp
      _ ≤ _ := Finset.card_le_card Finset.sdiff_subset

private theorem log_mono {x y : ℕ} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) h)

/-- The smaller child's potential together with its crossing-edge charge fits in its
share of the parent's potential; the other child's logarithm does not increase. -/
private theorem pay_small {x y : ℕ} (a : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
    x * a * x.log2 + y * a * y.log2 + a * x ≤ (x + y) * a * (x + y).log2 := by
  have hs : x.log2 + 1 ≤ (x + y).log2 := by
    rw [← Nat.log2_two_mul hx.ne']
    exact log_mono (by omega)
  calc
    _ = x * a * (x.log2 + 1) + y * a * y.log2 := by ring
    _ ≤ x * a * (x + y).log2 + y * a * (x + y).log2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ (log_mono (by omega)))
    _ = _ := by ring

private theorem pay_min {x y : ℕ} (a : ℕ) (hx : 0 < x) (hy : 0 < y) :
    x * a * x.log2 + y * a * y.log2 + a * min x y ≤ (x + y) * a * (x + y).log2 := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h] using pay_small a hx h
  · rw [min_eq_right h, Nat.add_comm (x * a * x.log2), Nat.add_comm x y]
    exact pay_small a hy h

private theorem loss_union (A B P Q : Edges V) :
    ((A ∪ B) \ (P ∪ Q)).card ≤ (A \ P).card + (B \ Q).card := by
  apply le_trans (b := ((A \ P) ∪ (B \ Q)).card) _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro e
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

private theorem loss_through (E I P : Edges V) :
    (E \ P).card ≤ (I \ P).card + (E \ I).card := by
  apply le_trans (b := ((I \ P) ∪ (E \ I)).card) _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro e
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

private theorem edges_cons (b : Bank V) (B : List (Bank V)) :
    bankEdges (b :: B) = b.edges ∪ bankEdges B := rfl

private theorem edges_append (A B : List (Bank V)) :
    bankEdges (A ++ B) = bankEdges A ∪ bankEdges B := by
  induction A with
  | nil => simp [bankEdges]
  | cons b A ih => rw [List.cons_append, edges_cons, ih, edges_cons, Finset.union_assoc]

private theorem mem_edges {B : List (Bank V)} {e : Sym2 V} :
    e ∈ bankEdges B ↔ ∃ b ∈ B, e ∈ b.edges := by
  induction B with
  | nil => simp [bankEdges]
  | cons b B ih => simp [edges_cons, ih, List.mem_cons, or_and_right, exists_or]

private theorem edges_sub {B : List (Bank V)} {b : Bank V} (hb : b ∈ B) : b.edges ⊆ bankEdges B :=
  fun _ he ↦ mem_edges.mpr ⟨b, hb, he⟩

private theorem mass_cons (b : Bank V) (B : List (Bank V)) :
    bankMass (b :: B) = b.verts.card + bankMass B := by simp [bankMass]

private theorem mass_append (A B : List (Bank V)) : bankMass (A ++ B) = bankMass A + bankMass B := by
  simp [bankMass]

private theorem loopless_sub {E F : Edges V} (hl : Loopless E) (hsub : F ⊆ E) : Loopless F :=
  fun x hx ↦ hl x (hsub hx)

private def emptyCores (E : Edges V) (S : Finset V) (a M : ℕ) : Cores E S a M where
  banks := []
  domains := by simp
  supports := by simp
  strong := by simp
  sizes := by simp
  disjoint := .nil
  sub := by simp [bankEdges]

private def oneCore {E : Edges V} {S : Finset V} {a M : ℕ} (hs : Supported E S)
    (hstrong : Strong E S a) (hle : a ≤ S.card) (hM : S.card ≤ M) : Cores E S a M where
  banks := [⟨S, E⟩]
  domains := by simp
  supports := by simpa using hs
  strong := by simpa using hstrong
  sizes := by simp [hle, hM]
  disjoint := by simp [BanksDisjoint]
  sub := by simp [bankEdges]

/-- Concatenation is valid as long as the two source graphs are edge-disjoint;
their vertex domains are allowed to overlap. -/
private def combine {E E₁ E₂ : Edges V} {S S₁ S₂ : Finset V} {a M : ℕ}
    (c₁ : Cores E₁ S₁ a M) (c₂ : Cores E₂ S₂ a M)
    (hS₁ : S₁ ⊆ S) (hS₂ : S₂ ⊆ S) (hE₁ : E₁ ⊆ E) (hE₂ : E₂ ⊆ E) (hD : Disjoint E₁ E₂) :
    Cores E S a M where
  banks := c₁.banks ++ c₂.banks
  domains := List.forall_mem_append.mpr ⟨fun b hb ↦ (c₁.domains b hb).trans hS₁,
    fun b hb ↦ (c₂.domains b hb).trans hS₂⟩
  supports := List.forall_mem_append.mpr ⟨c₁.supports, c₂.supports⟩
  strong := List.forall_mem_append.mpr ⟨c₁.strong, c₂.strong⟩
  sizes := List.forall_mem_append.mpr ⟨c₁.sizes, c₂.sizes⟩
  disjoint := List.pairwise_append.mpr ⟨c₁.disjoint, c₂.disjoint, fun _ hb _ hd ↦
    Disjoint.mono ((edges_sub hb).trans c₁.sub) ((edges_sub hd).trans c₂.sub) hD⟩
  sub := by rw [edges_append]; exact Finset.union_subset (c₁.sub.trans hE₁) (c₂.sub.trans hE₂)

private theorem proper {X S : Finset V} (h : X ⊆ S) (hlt : X.card < S.card) : X ⊂ S :=
  Finset.ssubset_iff_subset_ne.mpr ⟨h, fun heq ↦ hlt.ne (congrArg Finset.card heq)⟩

/-- Split a single bag, bounding the lost edges by its own logarithmic potential. -/
private theorem split_one (a M : ℕ) (S : Finset V) :
    ∀ (E : Edges V), Loopless E → Supported E S → S.card ≤ M →
      ∃ c : Cores E S a M, bankMass c.banks ≤ S.card ∧
        (E \ bankEdges c.banks).card ≤ S.card * a * S.card.log2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro E hl hs hM
    by_cases he : E = ∅
    · subst E
      exact ⟨emptyCores _ _ _ _, by simp [emptyCores, bankMass], by simp⟩
    by_cases hstrong : Strong E S a
    · have hlo := size_of_strong hl hs hstrong (Finset.nonempty_iff_ne_empty.mpr he)
      refine ⟨oneCore hs hstrong hlo hM, ?_, ?_⟩ <;> simp [oneCore, bankMass, bankEdges]
    simp only [Strong, not_forall, not_le] at hstrong
    obtain ⟨X, hX, hbad⟩ := hstrong
    let Y := S \ X
    change (cut E X Y).card < a * min X.card Y.card at hbad
    obtain ⟨hx, hy⟩ := lt_min_iff.mp (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hbad))
    have hXY : X.card + Y.card = S.card :=
      (Nat.add_comm ..).trans (Finset.card_sdiff_add_card_eq_card hX)
    have hY : Y ⊆ S := Finset.sdiff_subset
    obtain ⟨cX, mX, lX⟩ := ih X (proper hX (by omega)) (inside E X)
      (loopless_sub hl (inside_sub ..)) (inside_support E X) ((Finset.card_le_card hX).trans hM)
    obtain ⟨cY, mY, lY⟩ := ih Y (proper hY (by omega)) (inside E Y)
      (loopless_sub hl (inside_sub ..)) (inside_support E Y) ((Finset.card_le_card hY).trans hM)
    let c := combine cX cY hX hY (inside_sub ..) (inside_sub ..) (inside_disjoint E S X)
    refine ⟨c, ?_, ?_⟩
    · change bankMass (cX.banks ++ cY.banks) ≤ _
      rw [mass_append, ← hXY]
      exact Nat.add_le_add mX mY
    · change (E \ bankEdges (cX.banks ++ cY.banks)).card ≤ _
      rw [edges_append]
      have hkids := (loss_union (inside E X) (inside E Y) (bankEdges cX.banks) (bankEdges cY.banks)).trans
        (Nat.add_le_add lX lY)
      have hcross := (cross_card hs X).trans hbad.le
      exact (loss_through E (inside E X ∪ inside E Y) _).trans <|
        (Nat.add_le_add hkids hcross).trans (by simpa only [hXY] using pay_min a hx hy)

/-- Independently split edge-disjoint bags. Their masses add even if their vertices overlap. -/
private theorem split_list {S : Finset V} {M a : ℕ} (B : List (Bank V)) :
    (∀ b ∈ B, b.verts ⊆ S) → (∀ b ∈ B, Supported b.edges b.verts) →
    (∀ b ∈ B, b.verts.card ≤ M) → BanksDisjoint B → Loopless (bankEdges B) →
    ∃ c : Cores (bankEdges B) S a M, bankMass c.banks ≤ bankMass B ∧
      (bankEdges B \ bankEdges c.banks).card ≤ bankMass B * a * M.log2 := by
  induction B with
  | nil =>
    intro _ _ _ _ _
    refine ⟨emptyCores _ _ _ _, ?_, ?_⟩ <;> simp [emptyCores, bankEdges, bankMass]
  | cons b B ih =>
    intro hd hs hM hdis hl
    obtain ⟨hdb, hdB⟩ := List.forall_mem_cons.mp hd
    obtain ⟨hsb, hsB⟩ := List.forall_mem_cons.mp hs
    obtain ⟨hMb, hMB⟩ := List.forall_mem_cons.mp hM
    obtain ⟨hbdis, hBdis⟩ := List.pairwise_cons.mp hdis
    have hb : b.edges ⊆ bankEdges (b :: B) := Finset.subset_union_left
    have hB : bankEdges B ⊆ bankEdges (b :: B) := Finset.subset_union_right
    have hdisj : Disjoint b.edges (bankEdges B) := by
      apply Finset.disjoint_left.mpr
      intro e he heB
      obtain ⟨d, hd, hed⟩ := mem_edges.mp heB
      exact Finset.disjoint_left.mp (hbdis d hd) he hed
    obtain ⟨c₁, m₁, l₁⟩ := split_one a M b.verts b.edges (loopless_sub hl hb) hsb hMb
    obtain ⟨c₂, m₂, l₂⟩ := ih hdB hsB hMB hBdis (loopless_sub hl hB)
    let c := combine c₁ c₂ hdb Finset.Subset.rfl hb hB hdisj
    refine ⟨c, ?_, ?_⟩
    · change bankMass (c₁.banks ++ c₂.banks) ≤ _
      rw [mass_append, mass_cons]
      exact Nat.add_le_add m₁ m₂
    · change (bankEdges (b :: B) \ bankEdges (c₁.banks ++ c₂.banks)).card ≤ _
      rw [edges_cons, edges_append, mass_cons, Nat.add_mul, Nat.add_mul]
      exact (loss_union ..).trans (Nat.add_le_add (l₁.trans (Nat.mul_le_mul_left _ (log_mono hMb))) l₂)

end SplitBanks

/-- Sparse-cut decomposition of edge-disjoint bags with a logarithmic bound on
unretained edges. Empty edge sets are discarded, so strong singleton supports do
not introduce an exception to the lower bound on core sizes. -/
theorem split_banks {E : Edges V} {S : Finset V} {M : ℕ}
    (input : BagData E S M) (hloop : Loopless E) (a : ℕ) :
    ∃ c : Cores E S a M, bankMass c.banks ≤ bankMass input.bags ∧
      (E \ bankEdges c.banks).card ≤ bankMass input.bags * a * (Nat.log2 M + 1) := by
  obtain ⟨B, hd, hs, hM, hdis, hE, _⟩ := input
  subst E
  obtain ⟨c, hm, hl⟩ := SplitBanks.split_list (a := a) B hd hs hM hdis hloop
  exact ⟨c, hm, hl.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

end Erdos184.EG
