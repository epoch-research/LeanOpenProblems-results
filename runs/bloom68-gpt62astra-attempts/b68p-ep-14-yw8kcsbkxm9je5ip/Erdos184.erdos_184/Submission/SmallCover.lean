import Submission.Core
import Submission.SCPaths

/-!
# The small vertex-cover bound for cycle and edge partitions

Group the vertices outside the cover by a chosen triple of their neighbors,
with a separate class for vertices with fewer than three neighbors. In a
triple class the unused spokes to that triple close the paths supplied by
Lovász; only paths with a cover end need to be dismantled.
-/

namespace EG184.SmallCover

/-- The part of `E` represented by pairs from `B × S`, as unordered edges. -/
private def band (E : Edges) (B S : Finset ℕ) : Edges := E ∩ Finset.image₂ Sym2.mk B S

private lemma mem_band {E : Edges} {B S : Finset ℕ} {e : Edge} :
    e ∈ band E B S ↔ e ∈ E ∧ ∃ b ∈ B, ∃ x ∈ S, s(b,x) = e := by
  simp only [band, Finset.mem_inter, Finset.mem_image₂]

private lemma band_supported (E : Edges) (B S : Finset ℕ) : Supported (B ∪ S) (band E B S) := by
  rintro e he v hv
  obtain ⟨_,b,hb,x,hx,rfl⟩ := mem_band.mp he
  exact (Sym2.mem_iff.mp hv).elim (fun h => Finset.mem_union_left _ (h ▸ hb))
    (fun h => Finset.mem_union_right _ (h ▸ hx))

private lemma band_disjoint {E : Edges} {B C S : Finset ℕ} (hBC : Disjoint B C)
    (hBS : Disjoint B S) : Disjoint (band E B S) (band E C S) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨_,b,hb,s,_,rfl⟩ := mem_band.mp he
  obtain ⟨_,c,hc,t,ht,heq⟩ := mem_band.mp hf
  exact (Sym2.eq_iff.mp heq).elim (fun h => Finset.disjoint_left.mp hBC hb (h.1 ▸ hc))
    (fun h => Finset.disjoint_left.mp hBS hb (h.2 ▸ ht))

private lemma band_low {B S : Finset ℕ} {E : Edges}
    (hlow : ∀ b ∈ B, (Rotation.neighbors S E b).card ≤ 2) : cost (band E B S) ≤ 2 * B.card := by
  let star (b : ℕ) := (Rotation.neighbors S E b).image (fun x => s(b,x))
  have hsub : band E B S ⊆ B.biUnion star := by
    intro e he
    obtain ⟨he,b,hb,x,hx,rfl⟩ := mem_band.mp he
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,he⟩)⟩
  calc
    _ ≤ (band E B S).card := cost_le_card _
    _ ≤ (B.biUnion star).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, (star b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum fun b hb => Finset.card_image_le.trans (hlow b hb)
    _ = _ := by simp [Nat.mul_comm]

/-- Split a full triple class into its body and its three reserved spokes per leaf. -/
private lemma band_triple {B S H : Finset ℕ} {E : Edges} (hl : Loopless E)
    (hBS : Disjoint B S) (hHS : H ⊆ S) (h3 : H.card = 3)
    (hfull : ∀ b ∈ B, H ⊆ Rotation.neighbors S E b) :
    cost (band E B S) ≤ 3 * B.card + (2 * S.card + 1) * (2 * S.card) := by
  let F := band E B (S \ H)
  have heq : band E B S = F ∪ Finset.image₂ Sym2.mk B H := by
    ext e; constructor
    · intro he
      obtain ⟨he,b,hb,x,hx,rfl⟩ := mem_band.mp he
      by_cases h : x ∈ H
      · exact Finset.mem_union_right _ (Finset.mem_image₂_of_mem hb h)
      · exact Finset.mem_union_left _ (mem_band.mpr ⟨he,b,hb,x,Finset.mem_sdiff.mpr ⟨hx,h⟩,rfl⟩)
    · intro he
      rcases Finset.mem_union.mp he with hf | hr
      · obtain ⟨he,b,hb,x,hx,rfl⟩ := mem_band.mp hf
        exact mem_band.mpr ⟨he,b,hb,x,(Finset.mem_sdiff.mp hx).1,rfl⟩
      · obtain ⟨b,hb,x,hx,rfl⟩ := Finset.mem_image₂.mp hr
        exact mem_band.mpr ⟨(Finset.mem_filter.mp (hfull b hb hx)).2,b,hb,x,hHS hx,rfl⟩
  have hc : Covers S F := by
    intro e he
    obtain ⟨_,b,_,x,hx,rfl⟩ := mem_band.mp he
    exact ⟨x,(Finset.mem_sdiff.mp hx).1,Sym2.mem_mk_right ..⟩
  rw [heq]
  exact three_hub_bound hBS hHS h3 (band_supported E B (S \ H)) (Loopless.mono hl Finset.inter_subset_left) hc

private lemma cost_biUnion {ι : Type*} (I : Finset ι) (f : ι → Edges)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    cost (I.biUnion f) ≤ ∑ i ∈ I, cost (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have ht := ih fun a ha b hb => hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    exact (cost_union ((Finset.disjoint_biUnion_right ..).mpr (fun j hj =>
      hd i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) (fun he => hi (he ▸ hj))))).trans
        (Nat.add_le_add_left ht _)

/-- The index of a leaf is a chosen neighbor triple, or `∅` if no such triple exists. -/
private noncomputable def triple (T : Finset ℕ) : Finset ℕ :=
  if h : 3 ≤ T.card then (Finset.exists_subset_card_eq h).choose else ∅

private lemma triple_subset (T : Finset ℕ) : triple T ⊆ T := by
  unfold triple; split
  next h => exact (Finset.exists_subset_card_eq h).choose_spec.1
  next => exact Finset.empty_subset _

private lemma triple_card {T : Finset ℕ} (h : 3 ≤ T.card) : (triple T).card = 3 := by
  simpa only [triple, dif_pos h] using (Finset.exists_subset_card_eq h).choose_spec.2

private lemma cost_band_fibers {ι : Type*} [DecidableEq ι] {U S : Finset ℕ} (E : Edges)
    (I : Finset ι) (tag : ℕ → ι) (hUS : Disjoint U S) (hI : ∀ b ∈ U, tag b ∈ I) :
    cost (band E U S) ≤ ∑ i ∈ I, cost (band E (U.filter fun b => tag b = i) S) := by
  let B (i : ι) := U.filter (fun b => tag b = i)
  have heq : band E U S = I.biUnion (fun i => band E (B i) S) := by
    ext e; constructor
    · intro he
      obtain ⟨he,b,hb,x,hx,rfl⟩ := mem_band.mp he
      exact Finset.mem_biUnion.mpr ⟨tag b, hI b hb,
        mem_band.mpr ⟨he,b,Finset.mem_filter.mpr ⟨hb,rfl⟩,x,hx,rfl⟩⟩
    · intro he
      obtain ⟨i,_,he'⟩ := Finset.mem_biUnion.mp he
      obtain ⟨he,b,hb,x,hx,rfl⟩ := mem_band.mp he'
      exact mem_band.mpr ⟨he,b,(Finset.mem_filter.mp hb).1,x,hx,rfl⟩
  rw [heq]
  apply cost_biUnion
  intro i _ j _ hij
  apply band_disjoint _ (hUS.mono_left (Finset.filter_subset ..))
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

/-- Sum over the leaf classes. Only genuine triples pay the quadratic charge;
all classes together pay at most three times the size of the leaf set. -/
private lemma band_bound {U S : Finset ℕ} {E : Edges} (hUS : Disjoint U S) (hl : Loopless E) :
    cost (band E U S) ≤ 3 * U.card + S.card.choose 3 * ((2 * S.card + 1) * (2 * S.card)) := by
  let N := Rotation.neighbors S E
  let tag (b : ℕ) := triple (N b)
  let P := S.powersetCard 3
  let I := insert ∅ P
  let B (H : Finset ℕ) := U.filter (fun b => tag b = H)
  let fee := (2 * S.card + 1) * (2 * S.card)
  have hempty : ∅ ∉ P := by simp [P, Finset.mem_powersetCard]
  have hI (b : ℕ) : tag b ∈ I := by
    by_cases h : 3 ≤ (N b).card
    · exact Finset.mem_insert_of_mem (Finset.mem_powersetCard.mpr
        ⟨(triple_subset (N b)).trans (Finset.filter_subset ..), triple_card h⟩)
    · simp [I, tag, triple, h]
  have hlow : cost (band E (B ∅) S) ≤ 3 * (B ∅).card := by
    apply (band_low (S := S) (E := E) (B := B ∅) ?_).trans (by omega)
    intro b hb
    have ht : tag b = ∅ := (Finset.mem_filter.mp hb).2
    by_contra! h
    have hd : (tag b).card = 3 := triple_card h
    simp [ht] at hd
  have hhigh (H : Finset ℕ) (hH : H ∈ P) : cost (band E (B H) S) ≤ 3 * (B H).card + fee := by
    obtain ⟨hHS,hcard⟩ := Finset.mem_powersetCard.mp hH
    apply band_triple hl (hUS.mono_left (Finset.filter_subset ..)) hHS hcard
    intro b hb
    have ht : tag b = H := (Finset.mem_filter.mp hb).2
    exact ht ▸ triple_subset (N b)
  have hsum : U.card = (B ∅).card + ∑ H ∈ P, (B H).card := calc
    _ = ∑ H ∈ I, (B H).card := Finset.card_eq_sum_card_fiberwise (fun b _ => hI b)
    _ = _ := Finset.sum_insert hempty
  calc
    _ ≤ ∑ H ∈ I, cost (band E (B H) S) := cost_band_fibers E I tag hUS (fun b _ => hI b)
    _ = cost (band E (B ∅) S) + ∑ H ∈ P, cost (band E (B H) S) := Finset.sum_insert hempty
    _ ≤ 3 * (B ∅).card + ∑ H ∈ P, (3 * (B H).card + fee) := Nat.add_le_add hlow (Finset.sum_le_sum hhigh)
    _ = 3 * U.card + P.card * fee := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hsum]; ring
    _ = _ := by rw [show P.card = S.card.choose 3 from Finset.card_powersetCard ..]

/-- The detailed bound, retaining the number of possible triples. -/
theorem cost_le_cover_count {A S : Finset ℕ} {E : Edges} (hSA : S ⊆ A)
    (hs : Supported A E) (hl : Loopless E) (hc : Covers S E) :
    cost E ≤ 3 * (A.card - S.card) + S.card ^ 2 +
      S.card.choose 3 * ((2 * S.card + 1) * (2 * S.card)) := by
  let U := A \ S
  have hUS : Disjoint U S := Finset.disjoint_sdiff.symm
  have heq : E = band E U S ∪ band E S S := by
    ext e; constructor
    · intro he
      obtain ⟨x,hx,hxe⟩ := hc e he
      obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hxe
      by_cases hb : b ∈ S
      · exact Finset.mem_union_right _ (mem_band.mpr ⟨he,x,hx,b,hb,rfl⟩)
      · have hbU : b ∈ U := Finset.mem_sdiff.mpr ⟨hs _ he _ (Sym2.mem_mk_right ..),hb⟩
        exact Finset.mem_union_left _ (mem_band.mpr ⟨he,b,hbU,x,hx,Sym2.eq_swap⟩)
    · intro he; exact (Finset.mem_union.mp he).elim (fun h => (mem_band.mp h).1) (fun h => (mem_band.mp h).1)
  have hint : cost (band E S S) ≤ S.card ^ 2 := by
    rw [pow_two]; exact (cost_le_card _).trans ((Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_image₂_le Sym2.mk S S))
  have hcross := band_bound (E := E) hUS hl
  rw [show U.card = A.card - S.card from Finset.card_sdiff_of_subset hSA] at hcross
  calc
    _ = cost (band E U S ∪ band E S S) := congrArg cost heq
    _ ≤ cost (band E U S) + cost (band E S S) := cost_union (band_disjoint hUS hUS)
    _ ≤ _ := by omega

private lemma cost_le_monomials {A S : Finset ℕ} {E : Edges} (hSA : S ⊆ A)
    (hs : Supported A E) (hl : Loopless E) (hc : Covers S E) :
    cost E ≤ 3 * A.card + S.card ^ 2 + 2 * S.card ^ 4 + 4 * S.card ^ 5 := by
  refine (cost_le_cover_count hSA hs hl hc).trans ?_
  calc
    _ ≤ 3 * A.card + S.card ^ 2 + S.card ^ 3 * ((2 * S.card + 1) * (2 * S.card)) := by
      gcongr
      · exact Nat.sub_le ..
      · exact Nat.choose_le_pow ..
    _ = _ := by ring

/-- A uniform absolute constant (`C = 4`) in the small-cover polynomial bound. -/
theorem cost_le_cover_polynomial {A S : Finset ℕ} {E : Edges} (hSA : S ⊆ A)
    (hs : Supported A E) (hl : Loopless E) (hc : Covers S E) :
    cost E ≤ 4 * (A.card + (S.card + 1) ^ 5) := by
  refine (cost_le_monomials hSA hs hl hc).trans ?_
  ring_nf; omega

/-- Integral form of the linear bound; it also works at the exponent `1/5`. -/
theorem cost_le_linear_of_pow_five_le {A S : Finset ℕ} {E : Edges} (hSA : S ⊆ A)
    (hs : Supported A E) (hl : Loopless E) (hc : Covers S E) (hpow : S.card ^ 5 ≤ A.card) :
    cost E ≤ 10 * A.card := by
  have h := cost_le_monomials hSA hs hl hc
  rcases Nat.eq_zero_or_pos S.card with hz | hpos
  · simp [hz] at h; omega
  · have h2 : S.card ^ 2 ≤ A.card := (Nat.pow_le_pow_right hpos (by decide : 2 ≤ 5)).trans hpow
    have h4 : S.card ^ 4 ≤ A.card := (Nat.pow_le_pow_right hpos (by decide : 4 ≤ 5)).trans hpow
    omega

/-- In particular, a cover of size at most `n^0.19` gives a linear budget,
without a lower cutoff on `n`. -/
theorem cost_le_linear_of_small_cover {A S : Finset ℕ} {E : Edges} (hSA : S ⊆ A)
    (hs : Supported A E) (hl : Loopless E) (hc : Covers S E)
    (hsmall : (S.card : ℝ) ≤ (A.card : ℝ) ^ (0.19 : ℝ)) : cost E ≤ 10 * A.card := by
  apply cost_le_linear_of_pow_five_le hSA hs hl hc
  rcases Nat.eq_zero_or_pos A.card with hz | hpos
  · have := Finset.card_le_card hSA
    have hz' : S.card = 0 := by omega
    simp [hz']
  have hn : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from hpos)
  have hp : (S.card : ℝ) ^ 5 ≤ (A.card : ℝ) := calc
    _ ≤ ((A.card : ℝ) ^ (0.19 : ℝ)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall 5
    _ = (A.card : ℝ) ^ ((0.19 : ℝ) * 5) := by rw [Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    _ ≤ (A.card : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    _ = _ := Real.rpow_one _
  exact_mod_cast hp

end EG184.SmallCover
