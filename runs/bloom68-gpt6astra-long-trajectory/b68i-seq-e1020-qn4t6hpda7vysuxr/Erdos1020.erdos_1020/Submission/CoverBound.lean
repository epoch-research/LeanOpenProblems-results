import Submission.SpecialCases

/-!
# The star bound for families with a cover of size at most `k`

This module is independent of `Submission.Spec`. For `r > 0`, `k > 0`, and
`r * k ≤ n`, an `r`-uniform family on `Fin n` with no `k` disjoint edges and a
vertex cover of size at most `k` has at most
`n.choose r - (n - k + 1).choose r` edges.

The averaging space consists of injective arrays of disjoint tails, allowing
unused vertices and empty tails. Permuting labels and tail vertices proves
that every labelled tail of the prescribed size has the same positive incidence
degree. Double counting bounds the singleton-cover layer by the layer avoiding
one fixed cover vertex. Every edge in the higher-cover layer already meets the
cover with that vertex removed. The count of this smaller-core meeting family
is supplied by `Submission.BasicBounds`.
-/

namespace Erdos1020.Bounds

namespace CoverAveraging

open scoped Finset

section TailArrays

variable {ι β : Type*} {s : ℕ}

/-- One row of an injective array of tail vertices. The row can be empty. -/
def tail (p : ι × Fin s ↪ β) (i : ι) : Finset β :=
  Finset.univ.map ((Function.Embedding.sectR i (Fin s)).trans p)

@[simp]
theorem card_tail (p : ι × Fin s ↪ β) (i : ι) : (tail p i).card = s := by
  simp [tail]

@[simp]
theorem mem_tail (p : ι × Fin s ↪ β) (i : ι) (v : β) :
    v ∈ tail p i ↔ ∃ j, p (i, j) = v := by
  simp [tail]

/-- Different rows of an injective array have disjoint tails. -/
theorem tail_disjoint [DecidableEq β] (p : ι × Fin s ↪ β) {i j : ι} (hij : i ≠ j) :
    Disjoint (tail p i) (tail p j) := by
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  obtain ⟨a, ha⟩ := (mem_tail p i v).mp hvi
  obtain ⟨b, hb⟩ := (mem_tail p j v).mp hvj
  exact hij (congrArg Prod.fst (p.injective (ha.trans hb.symm)))

/-- Relabel the rows and permute the tail ground set. -/
theorem tail_congr (p : ι × Fin s ↪ β) (τ : Equiv.Perm ι) (σ : Equiv.Perm β)
    (i : ι) :
    tail ((Equiv.prodCongr τ (Equiv.refl (Fin s))).embeddingCongr σ p) (τ i) =
      (tail p i).map σ.toEmbedding := by
  ext v
  simp [tail, Equiv.embeddingCongr, Function.Embedding.congr, Equiv.eq_symm_apply]

/-- Labelled tails in a configuration. Labels make the rows distinct even when `s = 0`. -/
noncomputable def rows [Fintype ι] (p : ι × Fin s ↪ β) : Finset (ι × Finset β) := by
  classical
  exact Finset.univ.image (fun i => (i, tail p i))

@[simp]
theorem mem_rows [Fintype ι] (p : ι × Fin s ↪ β) (e : ι × Finset β) :
    e ∈ rows p ↔ tail p e.1 = e.2 := by
  classical
  simp [rows, Prod.ext_iff]

@[simp]
theorem card_rows [Fintype ι] (p : ι × Fin s ↪ β) :
    (rows p).card = Fintype.card ι := by
  classical
  rw [rows, Finset.card_image_of_injective _ (by
    intro i j h
    exact congrArg Prod.fst h)]
  exact Finset.card_univ

/-- All labelled tails of the same size have the same incidence degree. -/
theorem degree_eq [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β] (e f : ι × Finset β)
    (hcard : e.2.card = f.2.card) :
    (Finset.univ.filter fun p : ι × Fin s ↪ β => e ∈ rows p).card =
      (Finset.univ.filter fun p : ι × Fin s ↪ β => f ∈ rows p).card := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq e.2 f.2 hcard
  let τ := Equiv.swap e.1 f.1
  let Φ := (Equiv.prodCongr τ (Equiv.refl (Fin s))).embeddingCongr σ
  apply Finset.card_bijective Φ Φ.bijective
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rows]
  have hτ : τ e.1 = f.1 := Equiv.swap_apply_left _ _
  rw [← hτ, tail_congr, ← hσ, Finset.map_inj]

/-- At most all but one row of a configuration can belong to a cross-dependent family. -/
theorem rows_bound [Fintype ι] [DecidableEq ι] [DecidableEq β] (X : Finset (ι × Finset β)) (p : ι × Fin s ↪ β)
    (hmiss : ∃ i, (i, tail p i) ∉ X) :
    (X.filter fun e => e ∈ rows p).card ≤ Fintype.card ι - 1 := by
  classical
  obtain ⟨i, hi⟩ := hmiss
  have hsub : (X.filter fun e => e ∈ rows p) ⊆ (rows p).erase (i, tail p i) := by
    intro e he
    have h := Finset.mem_filter.mp he
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hi h.1, h.2⟩
  simpa using Finset.card_le_card hsub

/-- The complete family with one label removed contains exactly all but one row. -/
theorem rows_avoiding_count [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β] (p : ι × Fin s ↪ β) (v : ι) :
    (((Finset.univ.erase v) ×ˢ ((Finset.univ : Finset β).powersetCard s)).filter
      fun e => e ∈ rows p).card = Fintype.card ι - 1 := by
  classical
  have heq : ((Finset.univ.erase v) ×ˢ
      ((Finset.univ : Finset β).powersetCard s)).filter (fun e => e ∈ rows p) =
      (Finset.univ.erase v).image (fun i => (i, tail p i)) := by
    ext ⟨i, t⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, mem_rows, Finset.mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hv, _⟩, he⟩
      exact ⟨i, hv, rfl, he⟩
    · rintro ⟨j, hj, rfl, he⟩
      exact ⟨⟨hj, he ▸ card_tail p j⟩, he⟩
  rw [heq, Finset.card_image_of_injective _ (by
    intro i j h
    exact congrArg Prod.fst h)]
  simp

/-- Disjoint-tail averaging for cross-dependent labelled uniform families.
No positivity of the tail size is required. -/
theorem labelled_tail_bound [Fintype ι] [Fintype β]
    (X : Finset (ι × Finset β)) (v : ι)
    (hroom : Fintype.card ι * s ≤ Fintype.card β)
    (hu : ∀ e ∈ X, e.2.card = s)
    (hmiss : ∀ p : ι × Fin s ↪ β, ∃ i, (i, tail p i) ∉ X) :
    X.card ≤ (Fintype.card ι - 1) * (Fintype.card β).choose s := by
  classical
  obtain ⟨p₀⟩ : Nonempty (ι × Fin s ↪ β) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hroom)
  let e₀ : ι × Finset β := (v, tail p₀ v)
  let d := (Finset.univ.filter fun p : ι × Fin s ↪ β => e₀ ∈ rows p).card
  have hdpos : 0 < d := by
    apply Finset.card_pos.mpr
    exact ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_rows p₀ e₀).mpr rfl⟩⟩
  have hdegree (e : ι × Finset β) (he : e.2.card = s) :
      (Finset.univ.filter fun p : ι × Fin s ↪ β => e ∈ rows p).card = d :=
    degree_eq e e₀ (he.trans (card_tail p₀ v).symm)
  have hX : X.card * d ≤ Fintype.card (ι × Fin s ↪ β) * (Fintype.card ι - 1) := by
    simpa only [Finset.card_univ] using
      (Finset.card_mul_le_card_mul (s := X) (t := Finset.univ)
        (m := d) (n := Fintype.card ι - 1)
        (fun (e : ι × Finset β) (p : ι × Fin s ↪ β) => e ∈ rows p)
        (fun e he => (hdegree e (hu e he)).ge)
        (fun p _ => rows_bound X p (hmiss p)))
  let B := (Finset.univ.erase v) ×ˢ ((Finset.univ : Finset β).powersetCard s)
  have hB : B.card * d = Fintype.card (ι × Fin s ↪ β) * (Fintype.card ι - 1) := by
    simpa only [Finset.card_univ] using
      (Finset.card_mul_eq_card_mul (s := B) (t := Finset.univ)
        (m := d) (n := Fintype.card ι - 1)
        (fun (e : ι × Finset β) (p : ι × Fin s ↪ β) => e ∈ rows p)
        (fun e he => hdegree e (Finset.mem_powersetCard.mp (Finset.mem_product.mp he).2).2)
        (fun p _ => rows_avoiding_count p v))
  have hle := Nat.le_of_mul_le_mul_right (hX.trans_eq hB.symm) hdpos
  simpa [B] using hle

end TailArrays

section SingletonLayer

variable {α : Type*} [DecidableEq α]

/-- Attach one cover vertex to a tail lying outside the cover. -/
def attachTail (A : Finset α) (e : A × Finset {x : α // x ∉ A}) : Finset α :=
  insert (e.1 : α) (e.2.map (Function.Embedding.subtype _))

@[simp]
theorem mem_attachTail_core (A : Finset α) (e : A × Finset {x : α // x ∉ A}) (a : A) :
    (a : α) ∈ attachTail A e ↔ a = e.1 := by
  rw [attachTail, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact Subtype.ext h
    · exact ((Finset.property_of_mem_map_subtype _ h) a.2).elim
  · intro h
    exact Or.inl (congrArg Subtype.val h)

@[simp]
theorem mem_attachTail_outside (A : Finset α) (e : A × Finset {x : α // x ∉ A})
    (b : {x : α // x ∉ A}) : (b : α) ∈ attachTail A e ↔ b ∈ e.2 := by
  have hne : (b : α) ≠ (e.1 : α) := fun h => b.2 (h ▸ e.1.2)
  simp only [attachTail, Finset.mem_insert, hne, false_or]
  exact Finset.mem_map' (Function.Embedding.subtype _)

@[simp]
theorem card_attachTail (A : Finset α) (e : A × Finset {x : α // x ∉ A}) :
    (attachTail A e).card = e.2.card + 1 := by
  have hnot : (e.1 : α) ∉ e.2.map (Function.Embedding.subtype _) :=
    fun h => (Finset.property_of_mem_map_subtype _ h) e.1.2
  simp [attachTail, hnot]

@[simp]
theorem inter_attachTail (A : Finset α) (e : A × Finset {x : α // x ∉ A}) :
    attachTail A e ∩ A = {(e.1 : α)} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx, hxA⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_singleton.mpr (congrArg Subtype.val
      ((mem_attachTail_core A e ⟨x, hxA⟩).mp hx))
  · intro hx
    have hx := Finset.mem_singleton.mp hx
    subst x
    exact Finset.mem_inter.mpr ⟨(mem_attachTail_core A e e.1).mpr rfl, e.1.2⟩

/-- Both the cover vertex and the tail can be recovered from the attached edge. -/
theorem attachTail_injective (A : Finset α) : Function.Injective (attachTail A) := by
  intro e f h
  apply Prod.ext
  · apply (mem_attachTail_core A f e.1).mp
    rw [← h]
    exact (mem_attachTail_core A e e.1).mpr rfl
  · ext b
    rw [← mem_attachTail_outside A e b, h, mem_attachTail_outside A f b]

/-- Every edge meeting the cover exactly once has a labelled-tail representation. -/
theorem exists_attachTail (A e : Finset α) (he : (e ∩ A).card = 1) :
    ∃ p : A × Finset {x : α // x ∉ A}, attachTail A p = e := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp he
  have hamem : a ∈ e ∩ A := by rw [ha]; simp
  have hae : a ∈ e := (Finset.mem_inter.mp hamem).1
  have haA : a ∈ A := (Finset.mem_inter.mp hamem).2
  refine ⟨(⟨a, haA⟩, e.subtype (fun x => x ∉ A)), ?_⟩
  simp only [attachTail, Finset.subtype_map]
  ext x
  simp only [Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨hx, _⟩)
    · exact hae
    · exact hx
  · intro hx
    by_cases hxA : x ∈ A
    · left
      apply Finset.mem_singleton.mp
      rw [← ha]
      exact Finset.mem_inter.mpr ⟨hx, hxA⟩
    · exact Or.inr ⟨hx, hxA⟩

/-- The singleton-cover layer, represented without duplication as labelled tails. -/
noncomputable def layerPairs [Fintype α] (A : Finset α) (F : Finset (Finset α)) :
    Finset (A × Finset {x : α // x ∉ A}) := by
  classical
  exact Finset.univ.filter fun e => attachTail A e ∈ F

@[simp]
theorem mem_layerPairs [Fintype α] (A : Finset α) (F : Finset (Finset α))
    (e : A × Finset {x : α // x ∉ A}) : e ∈ layerPairs A F ↔ attachTail A e ∈ F := by
  classical
  simp [layerPairs]

theorem image_layerPairs [Fintype α] (A : Finset α) (F : Finset (Finset α)) :
    (layerPairs A F).image (attachTail A) = F.filter (fun e => (e ∩ A).card = 1) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨(mem_layerPairs A F p).mp hp, by simp⟩
  · intro he
    obtain ⟨heF, heA⟩ := Finset.mem_filter.mp he
    obtain ⟨p, rfl⟩ := exists_attachTail A e heA
    exact Finset.mem_image.mpr ⟨p, (mem_layerPairs A F p).mpr heF, rfl⟩

@[simp]
theorem card_layerPairs [Fintype α] (A : Finset α) (F : Finset (Finset α)) :
    (layerPairs A F).card = (F.filter fun e => (e ∩ A).card = 1).card := by
  rw [← image_layerPairs, Finset.card_image_of_injective _ (attachTail_injective A)]

/-- Attach the distinct cover labels to all rows of a disjoint-tail array. -/
noncomputable def coverMatching (A : Finset α) {s : ℕ}
    (p : A × Fin s ↪ {x : α // x ∉ A}) : Finset (Finset α) := by
  classical
  exact Finset.univ.image (fun a => attachTail A (a, tail p a))

@[simp]
theorem mem_coverMatching (A : Finset α) {s : ℕ}
    (p : A × Fin s ↪ {x : α // x ∉ A}) (e : Finset α) :
    e ∈ coverMatching A p ↔ ∃ a, attachTail A (a, tail p a) = e := by
  classical
  simp [coverMatching]

@[simp]
theorem card_coverMatching (A : Finset α) {s : ℕ}
    (p : A × Fin s ↪ {x : α // x ∉ A}) : (coverMatching A p).card = A.card := by
  classical
  rw [coverMatching, Finset.card_image_of_injective _ (by
    intro a b h
    exact congrArg Prod.fst (attachTail_injective A h))]
  simp

theorem coverMatching_pairwiseDisjoint (A : Finset α) {s : ℕ}
    (p : A × Fin s ↪ {x : α // x ∉ A}) :
    (coverMatching A p : Set (Finset α)).PairwiseDisjoint id := by
  intro e he f hf hef
  obtain ⟨a, rfl⟩ := (mem_coverMatching A p e).mp he
  obtain ⟨b, rfl⟩ := (mem_coverMatching A p f).mp hf
  have hab : a ≠ b := by rintro rfl; exact hef rfl
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  by_cases hxA : x ∈ A
  · have ha := (mem_attachTail_core A (a, tail p a) ⟨x, hxA⟩).mp hxa
    have hb := (mem_attachTail_core A (b, tail p b) ⟨x, hxA⟩).mp hxb
    exact hab (ha.symm.trans hb)
  · have ha := (mem_attachTail_outside A (a, tail p a) ⟨x, hxA⟩).mp hxa
    have hb := (mem_attachTail_outside A (b, tail p b) ⟨x, hxA⟩).mp hxb
    exact Finset.disjoint_left.mp (tail_disjoint p hab) ha hb

/-- The singleton-cover layer bound, including the case of zero-length tails. -/
theorem singleton_layer_bound [Fintype α] (A : Finset α) (F : Finset (Finset α))
    (s : ℕ) (v : A) (hroom : A.card * s ≤ Fintype.card α - A.card)
    (hu : (F : Set (Finset α)).Sized (s + 1))
    (hm : ¬ ∃ M : Finset (Finset α), M ⊆ F ∧ M.card = A.card ∧
      (M : Set (Finset α)).PairwiseDisjoint id) :
    (F.filter fun e => (e ∩ A).card = 1).card ≤
      (A.card - 1) * (Fintype.card α - A.card).choose s := by
  classical
  rw [← card_layerPairs]
  have hroom' : Fintype.card A * s ≤ Fintype.card {x : α // x ∉ A} := by
    simpa [Fintype.card_subtype_compl] using hroom
  have hu' : ∀ e ∈ layerPairs A F, e.2.card = s := by
    intro e he
    have h := hu ((mem_layerPairs A F e).mp he)
    rw [card_attachTail] at h
    omega
  have hmiss : ∀ p : A × Fin s ↪ {x : α // x ∉ A},
      ∃ a, (a, tail p a) ∉ layerPairs A F := by
    intro p
    by_contra! h
    apply hm
    refine ⟨coverMatching A p, ?_, card_coverMatching A p, coverMatching_pairwiseDisjoint A p⟩
    intro e he
    obtain ⟨a, rfl⟩ := (mem_coverMatching A p e).mp he
    exact (mem_layerPairs A F _).mp (h a)
  simpa [Fintype.card_subtype_compl] using
    labelled_tail_bound (layerPairs A F) v hroom' hu' hmiss

end SingletonLayer

/-- Replace a covered family by the complete uniform family meeting the cover
with one vertex removed. The singleton layer is bounded by averaging; the other
layer is included in the replacement family. -/
theorem cover_replacement {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (F : Finset (Finset α)) (s : ℕ) (v : A)
    (hroom : A.card * s ≤ Fintype.card α - A.card)
    (hu : (F : Set (Finset α)).Sized (s + 1))
    (hm : ¬ ∃ M : Finset (Finset α), M ⊆ F ∧ M.card = A.card ∧
      (M : Set (Finset α)).PairwiseDisjoint id)
    (hcover : ∀ e ∈ F, (e ∩ A).Nonempty) :
    F.card ≤ (((Finset.univ : Finset α).powersetCard (s + 1)).filter
      fun e => (e ∩ A.erase (v : α)).Nonempty).card := by
  classical
  let G := ((Finset.univ : Finset α).powersetCard (s + 1)).filter
    fun e => (e ∩ A.erase (v : α)).Nonempty
  let B := (Finset.univ.erase v) ×ˢ
    ((Finset.univ : Finset {x : α // x ∉ A}).powersetCard s)
  have hBcard : (B.image (attachTail A)).card =
      (A.card - 1) * (Fintype.card α - A.card).choose s := by
    rw [Finset.card_image_of_injective _ (attachTail_injective A)]
    simp [B, Fintype.card_subtype_compl]
  have hBsub : B.image (attachTail A) ⊆ G.filter (fun e => (e ∩ A).card = 1) := by
    intro e he
    obtain ⟨⟨a, t⟩, hat, rfl⟩ := Finset.mem_image.mp he
    have hav : a ≠ v := Finset.ne_of_mem_erase (Finset.mem_product.mp hat).1
    have ht : t.card = s := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hat).2).2
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [ht]⟩, ?_⟩
    refine ⟨(a : α), Finset.mem_inter.mpr ⟨by simp, Finset.mem_erase.mpr ⟨?_, a.2⟩⟩⟩
    exact fun h => hav (Subtype.ext h)
  have hsingle : (F.filter fun e => (e ∩ A).card = 1).card ≤
      (G.filter fun e => (e ∩ A).card = 1).card := by
    apply (singleton_layer_bound A F s v hroom hu hm).trans
    rw [← hBcard]
    exact Finset.card_le_card hBsub
  have hhigh : F.filter (fun e => (e ∩ A).card ≠ 1) ⊆
      G.filter (fun e => (e ∩ A).card ≠ 1) := by
    intro e he
    obtain ⟨heF, heA⟩ := Finset.mem_filter.mp he
    have hpos : 0 < (e ∩ A).card := Finset.card_pos.mpr (hcover e heF)
    obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne (show 1 < (e ∩ A).card by omega) (v : α)
    have hae := Finset.mem_inter.mp ha
    refine Finset.mem_filter.mpr ⟨?_, heA⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu heF⟩,
      ⟨a, Finset.mem_inter.mpr ⟨hae.1, Finset.mem_erase.mpr ⟨hav, hae.2⟩⟩⟩⟩
  calc
    F.card = (F.filter fun e => (e ∩ A).card = 1).card +
        (F.filter fun e => (e ∩ A).card ≠ 1).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    _ ≤ (G.filter fun e => (e ∩ A).card = 1).card +
        (G.filter fun e => (e ∩ A).card ≠ 1).card :=
      Nat.add_le_add hsingle (Finset.card_le_card hhigh)
    _ = G.card := Finset.card_filter_add_card_filter_not _

end CoverAveraging

/-- The star endpoint for a finite uniform family with a cover of exactly `k`
vertices and no `k` disjoint edges. This includes `r = 1` and `k = 1`. -/
theorem finset_bound_of_cover_card {n r k : ℕ}
    (F : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n) (hA : A.card = k)
    (hu : (F : Set (Finset (Fin n))).Sized r)
    (hm : ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = k ∧
      (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcover : ∀ e ∈ F, (e ∩ A).Nonempty) :
    F.card ≤ n.choose r - (n - k + 1).choose r := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hn' : k * s + k ≤ n := by simpa [Nat.succ_mul, Nat.mul_comm] using hn
  have hkn : k ≤ n := by omega
  have hroom : A.card * s ≤ Fintype.card (Fin n) - A.card := by
    simpa only [Fintype.card_fin, hA] using Nat.le_sub_of_add_le hn'
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  let G := ((Finset.univ : Finset (Fin n)).powersetCard (s + 1)).filter
    fun e => (e ∩ A.erase a).Nonempty
  have hcomp : F.card ≤ G.card := CoverAveraging.cover_replacement A F s ⟨a, ha⟩
    hroom hu (by simpa only [hA] using hm) hcover
  have hG : G = toFinsetFamily (meetingCore n (s + 1) (A.erase a : Set (Fin n))).edgeSet := by
    ext e
    simp only [G, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, mem_toFinsetFamily]
    change (e.card = s + 1 ∧ (e ∩ A.erase a).Nonempty) ↔
      ((e : Set (Fin n)).ncard = s + 1 ∧
        ((e : Set (Fin n)) ∩ (A.erase a : Set (Fin n))).Nonempty)
    simp only [Set.ncard_coe_finset, ← Finset.coe_inter, Finset.coe_nonempty]
  have hsize : n - (A.erase a).card = n - k + 1 := by
    rw [Finset.card_erase_of_mem ha, hA]
    omega
  calc
    F.card ≤ G.card := hcomp
    _ = n.choose (s + 1) - (n - k + 1).choose (s + 1) := by
      rw [hG, card_toFinsetFamily, meetingCore_edge_count, Set.ncard_coe_finset, hsize]

/-- Pad a cover of size at most `k`, and apply the exact-cover averaging bound. -/
theorem finset_bound_of_cover {n r k : ℕ}
    (F : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n) (hA : A.card ≤ k)
    (hu : (F : Set (Finset (Fin n))).Sized r)
    (hm : ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = k ∧
      (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcover : ∀ e ∈ F, (e ∩ A).Nonempty) :
    F.card ≤ n.choose r - (n - k + 1).choose r := by
  have hkr : k ≤ r * k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ r from hr)
  obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq hA
    (show k ≤ Fintype.card (Fin n) by simpa using hkr.trans hn)
  apply finset_bound_of_cover_card F B hr hk hn hB hu hm
  intro e he
  obtain ⟨x, hx⟩ := hcover e he
  have hx' := Finset.mem_inter.mp hx
  exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1, hAB hx'.2⟩⟩

/-- Set-valued version of the cover bound. Only uniformity, the matching
restriction, and a cover of size at most `k` are required. -/
theorem set_family_bound_of_cover (n r k : ℕ) (E : Set (Set (Fin n))) (A : Set (Fin n))
    (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n)
    (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id)
    (hA : A.ncard ≤ k) (hcover : ∀ e ∈ E, (e ∩ A).Nonempty) :
    E.ncard ≤ n.choose r - (n - k + 1).choose r := by
  classical
  rw [← card_toFinsetFamily E]
  refine finset_bound_of_cover (toFinsetFamily E) (Set.toFinite A).toFinset
    hr hk hn ?_ (toFinsetFamily_sized E r hu)
    (fun hm => hno ((matching_toFinsetFamily_iff E k).mp hm)) ?_
  · rwa [← Set.ncard_eq_toFinset_card]
  · intro e he
    obtain ⟨x, hxe, hxA⟩ := hcover (e : Set (Fin n)) ((mem_toFinsetFamily E e).mp he)
    exact ⟨x, Finset.mem_inter.mpr ⟨hxe, (Set.toFinite A).mem_toFinset.mpr hxA⟩⟩

/-- **General vertex-cover star bound.** An `r`-uniform hypergraph on `Fin n`,
with `r > 0`, `k > 0`, `r * k ≤ n`, no `k` pairwise disjoint edges, and a vertex
cover of size at most `k`, has at most `n.choose r - (n - k + 1).choose r` edges.
There is no assumption on `H.vertexSet`, and no exceptional small-rank cases. -/
theorem edge_bound_of_cover (n r k : ℕ) (H : Hypergraph (Fin n)) (A : Set (Fin n))
    (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n)
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hno : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id)
    (hA : A.ncard ≤ k) (hcover : ∀ e ∈ H.edgeSet, (e ∩ A).Nonempty) :
    H.edgeSet.ncard ≤ n.choose r - (n - k + 1).choose r :=
  set_family_bound_of_cover n r k H.edgeSet A hr hk hn hu hno hA hcover

end Erdos1020.Bounds
