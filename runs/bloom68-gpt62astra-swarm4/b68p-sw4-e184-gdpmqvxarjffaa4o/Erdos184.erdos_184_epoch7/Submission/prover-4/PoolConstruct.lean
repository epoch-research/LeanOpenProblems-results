import Submission.PoolDefs
import Submission.CoreStars

/-!
# Balanced pools for a labeled graph

Trim each ordered inter-label family once, in the orientation of the unordered
label pair's `out`. A deleted edge has one owner, hence one target label (the
label opposite its owner). We count center records before projecting them to
vertices: filtering records by target partitions the records, even when a
vertex serves as a center for several different label pairs.
-/

set_option linter.style.openClassical false
open scoped Classical BigOperators

namespace EG.Pools

open Finset Erdos184.Core

universe u v
variable {V : Type u} {K : Type v}

private theorem mk_out (t : Sym2 K) : s(t.out.1, t.out.2) = t := t.out_eq

private theorem out_labels {L : Finset K} {t : Sym2 K} (ht : t ∈ pairTypes L) :
    (t.out.1 ∈ L ∧ t.out.2 ∈ L) ∧ t.out.1 ≠ t.out.2 :=
  (mem_pairTypes_mk _ _ _).mp (by rwa [mk_out])

/-- The canonical oriented raw pool. It is empty for irrelevant label pairs. -/
private noncomputable def raw [Fintype V] (G : SimpleGraph V) (lab : V → K)
    (L : Finset K) (t : Sym2 K) : Finset (V × V) :=
  univ.filter fun p ↦ t ∈ pairTypes L ∧ G.Adj p.1 p.2 ∧ lab p.1 = t.out.1 ∧ lab p.2 = t.out.2

private theorem mem_raw [Fintype V] {G : SimpleGraph V} {lab : V → K} {L : Finset K}
    {t : Sym2 K} {p : V × V} : p ∈ raw G lab L t ↔ t ∈ pairTypes L ∧
      G.Adj p.1 p.2 ∧ lab p.1 = t.out.1 ∧ lab p.2 = t.out.2 := by simp [raw]

/-- Forget the side of a center, but *not* until after grouping by target. -/
private def untag : V ⊕ V → V := Sum.elim id id

private noncomputable def target (t : Sym2 K) : V ⊕ V → K :=
  Sum.elim (fun _ ↦ t.out.2) (fun _ ↦ t.out.1)

/-- It is enough to sum images of separate fibers of a *single* set of records. -/
private noncomputable def groupedCenter (L : Finset K)
    (C : Sym2 K → Finset (V ⊕ V)) (Q : K) : Finset V :=
  (((pairTypes L).sigma C).filter fun i ↦ target i.1 i.2 = Q).image fun i ↦ untag i.2

private theorem mem_groupedCenter {L : Finset K} {C : Sym2 K → Finset (V ⊕ V)}
    {Q : K} {x : V} : x ∈ groupedCenter L C Q ↔
      ∃ t ∈ pairTypes L, ∃ c ∈ C t, target t c = Q ∧ untag c = x := by
  constructor
  · intro h
    obtain ⟨⟨t, c⟩, hi, rfl⟩ := mem_image.mp h
    obtain ⟨hs, ht⟩ := mem_filter.mp hi
    exact ⟨t, (mem_sigma.mp hs).1, c, (mem_sigma.mp hs).2, ht, rfl⟩
  · rintro ⟨t, ht, c, hc, hQ, rfl⟩
    exact mem_image.mpr ⟨⟨t, c⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨ht, hc⟩, hQ⟩, rfl⟩

section Families

variable [Fintype V] {G : SimpleGraph V} {lab : V → K} {L : Finset K}
variable {C : Sym2 K → Finset (V ⊕ V)} {F : Sym2 K → Finset (V × V)}

private noncomputable def groupedStar (G : SimpleGraph V) (lab : V → K) (L : Finset K)
    (C : Sym2 K → Finset (V ⊕ V)) (F : Sym2 K → Finset (V × V)) (Q : K) : Finset (Sym2 V) :=
  (pairTypes L).biUnion fun t ↦
    undir ((raw G lab L t \ F t).filter fun p ↦ target t (starOwner (C t) p) = Q)

private theorem mem_groupedStar {Q : K} {e : Sym2 V} : e ∈ groupedStar G lab L C F Q ↔
    ∃ t p, p ∈ raw G lab L t ∧ p ∉ F t ∧ target t (starOwner (C t) p) = Q ∧ s(p.1,p.2) = e := by
  constructor
  · intro he
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨hs, hQ⟩ := mem_filter.mp hp
    exact ⟨t, p, (mem_sdiff.mp hs).1, (mem_sdiff.mp hs).2, hQ, rfl⟩
  · rintro ⟨t, p, hp, hn, hQ, rfl⟩
    exact mem_biUnion.mpr ⟨t, (mem_raw.mp hp).1, mem_image.mpr
      ⟨p, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp, hn⟩, hQ⟩, rfl⟩⟩

/-- An unordered raw edge remembers its type and its full ordered representative:
its two labels differ, so the opposite ordering cannot have the same type orientation. -/
private theorem raw_unique {t u : Sym2 K} {p q : V × V}
    (hp : p ∈ raw G lab L t) (hq : q ∈ raw G lab L u) (he : s(p.1,p.2) = s(q.1,q.2)) :
    t = u ∧ p = q := by
  obtain ⟨ht, _, hp₁, hp₂⟩ := mem_raw.mp hp
  obtain ⟨_, _, hq₁, hq₂⟩ := mem_raw.mp hq
  have htu : t = u := calc
    t = s(lab p.1,lab p.2) := by rw [hp₁, hp₂, mk_out]
    _ = s(lab q.1,lab q.2) := congrArg (Sym2.map lab) he
    _ = u := by rw [hq₁, hq₂, mk_out]
  subst u
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact ⟨rfl, Prod.ext h₁ h₂⟩
  · exact False.elim ((out_labels ht).2 (hp₁.symm.trans ((congrArg lab h₁).trans hq₂)))

/-- An incident tagged center is real, lies outside its target, and has an
adjacent vertex in the target. This applies even to centers that own no edge. -/
private theorem incident_ends {t : Sym2 K} {p : V × V} {c : V ⊕ V} (hp : p ∈ raw G lab L t)
    (hi : StarIncident c p) : target t c ∈ L ∧ lab (untag c) ∈ L ∧ lab (untag c) ≠ target t c ∧
      ∃ y, lab y = target t c ∧ G.Adj (untag c) y ∧ s(p.1,p.2) = s(untag c,y) := by
  obtain ⟨ht, ha, h₁, h₂⟩ := mem_raw.mp hp
  obtain ⟨⟨hl, hr⟩, hne⟩ := out_labels ht
  rcases hi with rfl | rfl
  · exact ⟨hr, h₁ ▸ hl, h₁ ▸ hne, p.2, h₂, ha, rfl⟩
  · exact ⟨hl, h₂ ▸ hr, h₂ ▸ hne.symm, p.1, h₁, ha.symm, Sym2.eq_swap⟩

/-- Every cross-label edge admits an orientation in the unique corresponding raw pool. -/
private theorem exists_in_raw {x y : V} (ha : G.Adj x y) (hx : lab x ∈ L)
    (hy : lab y ∈ L) (hne : lab x ≠ lab y) :
    ∃ p ∈ raw G lab L s(lab x,lab y), s(p.1,p.2) = s(x,y) := by
  let t := s(lab x,lab y)
  have ht : t ∈ pairTypes L := (mem_pairTypes_mk _ _ _).mpr ⟨⟨hx, hy⟩, hne⟩
  have he : s(lab x,lab y) = s(t.out.1,t.out.2) := (mk_out t).symm
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨(x,y), mem_raw.mpr ⟨ht, ha, h₁, h₂⟩, rfl⟩
  · exact ⟨(y,x), mem_raw.mpr ⟨ht, ha.symm, h₂, h₁⟩, Sym2.eq_swap⟩

private theorem assemble {k Z : ℕ}
    (h : ∀ t, StarTrimming (raw G lab L t) k (C t) (F t))
    (hc : (∑ Q ∈ L, (groupedCenter L C Q).card) ≤ Z) : Nonempty (Data G lab L k Z) := by
  refine ⟨{ ord := F, star := groupedStar G lab L C F, center := groupedCenter L C, count := hc,
            oriented := ?_, bal_fst := ?_, bal_snd := ?_, star_ends := ?_, centers_out := ?_,
            star_disj := ?_, star_not_ord := ?_, cover := ?_ }⟩
  · exact fun t _ hp ↦ mem_raw.mp ((h t).subset hp)
  · intro t x
    simpa only [starDegree_inl] using (h t).balanced (.inl x)
  · intro t x
    simpa only [starDegree_inr] using (h t).balanced (.inr x)
  · intro Q e he
    obtain ⟨t, p, hp, hn, rfl, rfl⟩ := mem_groupedStar.mp he
    have hmem := (h t).owner_mem (mem_sdiff.mpr ⟨hp, hn⟩)
    obtain ⟨hQ, hl, hne, y, hy, ha, hy'⟩ := incident_ends hp (starOwner_incident (C t) p)
    exact ⟨hQ, _, mem_groupedCenter.mpr ⟨t, (mem_raw.mp hp).1, _, hmem, rfl, rfl⟩,
      y, hl, hne, hy, ha, hy'⟩
  · intro Q x hx
    obtain ⟨t, _, c, hct, rfl, rfl⟩ := mem_groupedCenter.mp hx
    obtain ⟨p, hp, hi⟩ := (h t).center_used c hct
    obtain ⟨_, hl, hne, _⟩ := incident_ends hp hi
    exact ⟨hl, hne⟩
  · intro Q R hQR
    refine disjoint_left.mpr fun e hQ hR ↦ ?_
    obtain ⟨t, p, hp, _, hpQ, hep⟩ := mem_groupedStar.mp hQ
    obtain ⟨u, q, hq, _, hqR, heq⟩ := mem_groupedStar.mp hR
    obtain ⟨rfl, rfl⟩ := raw_unique hp hq (hep.trans heq.symm)
    exact hQR (hpQ.symm.trans hqR)
  · intro u Q
    refine disjoint_left.mpr fun e he ho ↦ ?_
    obtain ⟨t, p, hp, hn, _, hep⟩ := mem_groupedStar.mp he
    obtain ⟨q, hq, heq⟩ := mem_image.mp ho
    obtain ⟨rfl, rfl⟩ := raw_unique hp ((h u).subset hq) (hep.trans heq.symm)
    exact hn hq
  · intro x y ha hx hy hne
    obtain ⟨p, hp, he⟩ := exists_in_raw ha hx hy hne
    let t := s(lab x,lab y)
    by_cases hf : p ∈ F t
    · exact Or.inl (mem_image.mpr ⟨p, hf, he⟩)
    · exact Or.inr ⟨_, (incident_ends hp (starOwner_incident (C t) p)).1,
        mem_groupedStar.mpr ⟨t, p, hp, hf, rfl, he⟩⟩

end Families

/-- Each record belongs to at most one target fiber. Projecting each fiber to
vertices can only decrease its cardinality. -/
private theorem count_groupedCenter (L : Finset K) (C : Sym2 K → Finset (V ⊕ V)) :
    (∑ Q ∈ L, (groupedCenter L C Q).card) ≤ ∑ t ∈ pairTypes L, (C t).card := by
  let S := (pairTypes L).sigma C
  let f : (Σ _ : Sym2 K, V ⊕ V) → K := fun i ↦ target i.1 i.2
  calc
    _ ≤ ∑ Q ∈ L, (S.filter fun i ↦ f i = Q).card := sum_le_sum fun _ _ ↦ card_image_le
    _ = (S.filter fun i ↦ f i ∈ L).card := sum_card_fiberwise_eq_card_filter S L f
    _ ≤ S.card := card_filter_le _ _
    _ = _ := card_sigma ..

/-- Every finite labeled graph has balanced ordinary pools and a disjoint
star cover, with the center budget summed by target label. -/
theorem exists_data [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lab : V → K)
    (L : Finset K) (k : ℕ) : Nonempty (Data G lab L k
      ((pairTypes L).card * (4 * k * ((Fintype.card V).log2 + 1)))) := by
  have pick (t : Sym2 K) := exists_star_trimming_of_card_le_sq (raw G lab L t) k
    (n := Fintype.card V) (by simpa only [Fintype.card_prod, pow_two] using card_le_univ (raw G lab L t))
  choose C F h hsize using pick
  apply assemble h
  calc
    _ ≤ ∑ t ∈ pairTypes L, (C t).card := count_groupedCenter L C
    _ ≤ ∑ _t ∈ pairTypes L, 4 * k * ((Fintype.card V).log2 + 1) := sum_le_sum fun t _ ↦ hsize t
    _ = _ := by simp

private theorem types_card_le (L : Finset K) : (pairTypes L).card ≤ L.card ^ 2 := by
  calc
    _ ≤ L.sym2.card := card_filter_le _ _
    _ ≤ (L ×ˢ L).card := by rw [sym2_eq_image]; exact card_image_le
    _ = _ := by rw [card_product, pow_two]

/-- The power-scale form. Neither the label type nor the decision procedure for
adjacency has to be supplied with any additional structure. -/
theorem exists_data_of_scale [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lab : V → K)
    (L : Finset K) {r : ℕ} (hr : 64 ≤ r) (hL : L.card ≤ r ^ 7)
    (hlog : (Fintype.card V).log2 + 1 ≤ r) : Nonempty (Data G lab L (r ^ 400) (r ^ 416)) := by
  obtain ⟨d⟩ := exists_data G lab L (r ^ 400)
  refine ⟨{ d with count := d.count.trans ?_ }⟩
  calc
    _ ≤ (r ^ 7) ^ 2 * (4 * r ^ 400 * r) := Nat.mul_le_mul
      ((types_card_le L).trans (Nat.pow_le_pow_left hL 2)) (Nat.mul_le_mul_left _ hlog)
    _ = r ^ 415 * 4 := by ring
    _ ≤ r ^ 415 * r := Nat.mul_le_mul_left _ (by omega)
    _ = r ^ 416 := by ring

end EG.Pools
