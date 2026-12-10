import Submission.StabDefs713

/-! # Packing the good neighborhood balls into disjoint clusters -/

namespace Erdos713.Stab
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

private lemma packDiffTriangle {α : Type*} (A B C : Finset α) :
    ((A \ C).card : ℝ) ≤ ((A \ B).card : ℝ) + (B \ C).card := by
  classical
  have h : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    obtain ⟨ha, hc⟩ := mem_sdiff.mp hx
    by_cases hb : x ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hb, hc⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hb⟩)
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

private lemma packDistComm (G : SimpleGraph V) (v w : V) : dist G v w = dist G w v :=
  add_comm _ _

/-- Triangle inequality for the symmetric-difference distance on neighborhoods. -/
theorem neighborhood_dist_triangle (G : SimpleGraph V) (u v w : V) :
    dist G u w ≤ dist G u v + dist G v w := by
  unfold dist
  linarith only [packDiffTriangle (N G u) (N G v) (N G w),
    packDiffTriangle (N G w) (N G v) (N G u)]

/-- Neighborhood cardinality is 1-Lipschitz in symmetric-difference distance. -/
theorem abs_d_sub_d_le_dist (G : SimpleGraph V) (v w : V) :
    |d G v - d G w| ≤ dist G v w := by
  have H (x y : V) : d G x - d G y ≤ dist G x y := by
    have h : d G x ≤ ((N G x \ N G y).card : ℝ) + d G y := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := N G x) (t := N G y))
    have h' : (0 : ℝ) ≤ (N G y \ N G x).card := Nat.cast_nonneg _
    unfold dist
    linarith only [h, h']
  have h := H w v
  rw [packDistComm G w v] at h
  exact abs_le.mpr ⟨by linarith only [h], H v w⟩

private lemma packMemBall (G : SimpleGraph V) (v w : V) (s : ℝ) :
    w ∈ ball G v s ↔ dist G v w ≤ s := by simp [ball]

/-- A maximum-cardinality separated subset of `T` covers `T` at the separation radius. -/
private lemma packCenters (G : SimpleGraph V) (T : Finset V) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : Finset V, C ⊆ T ∧ (C : Set V).Pairwise (fun v w => 2*s < dist G v w) ∧
      ∀ v ∈ T, ∃ c ∈ C, v ∈ ball G c (2*s) := by
  classical
  let candidates : Finset (Finset V) := T.powerset.filter fun C : Finset V =>
    (C : Set V).Pairwise (fun v w => 2*s < dist G v w)
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates]⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image candidates card hne
  obtain ⟨hsub, hsep⟩ := mem_filter.mp hC
  have hCT := mem_powerset.mp hsub
  refine ⟨C, hCT, hsep, ?_⟩
  intro v hv
  by_contra hmiss
  have hfar (c : V) (hc : c ∈ C) : 2*s < dist G c v :=
    lt_of_not_ge (fun h => hmiss ⟨c, hc, (packMemBall G c v _).mpr h⟩)
  have hvC : v ∉ C := by
    intro h
    have hz : dist G v v = 0 := by simp [dist]
    linarith only [hfar v h, hz, hs]
  have hins : insert v C ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hCT), ?_⟩
    rw [coe_insert]
    apply hsep.insert
    intro b hb _
    exact ⟨(packDistComm G b v) ▸ hfar b hb, hfar b hb⟩
  have hle := hmax _ hins
  rw [card_insert_of_notMem hvC] at hle
  omega

/-- Extend disjoint inner balls to fibers covering `T`, staying in the outer balls.
The assignment domain includes *all* inner-ball vertices, not just those in `T`. -/
private lemma packFibers {α : Type*} (T C : Finset α) (inner outer : α → Finset α)
    (hdis : (C : Set α).PairwiseDisjoint inner)
    (hnest : ∀ c ∈ C, inner c ⊆ outer c) (hne : ∀ c ∈ C, (inner c).Nonempty)
    (hcov : ∀ v ∈ T, ∃ c ∈ C, v ∈ outer c) :
    ∃ B : Finset (Finset α), (B : Set (Finset α)).PairwiseDisjoint id ∧
      T ⊆ B.biUnion id ∧ ∀ U ∈ B, ∃ c ∈ C, inner c ⊆ U ∧ U ⊆ outer c := by
  classical
  let S := T ∪ C.biUnion inner
  let owns (v c : α) : Prop := c ∈ C ∧ v ∈ outer c ∧ ∀ b ∈ C, v ∈ inner b → c = b
  have owner (v : α) (hvS : v ∈ S) : ∃ c, owns v c := by
    by_cases h : ∃ c ∈ C, v ∈ inner c
    · obtain ⟨c, hc, hv⟩ := h
      refine ⟨c, hc, hnest c hc hv, ?_⟩
      intro b hb hvb
      exact Finset.pairwiseDisjoint_iff.mp hdis hc hb ⟨v, mem_inter.mpr ⟨hv, hvb⟩⟩
    · obtain hv | hv := mem_union.mp hvS
      · obtain ⟨c, hc, hvc⟩ := hcov v hv
        exact ⟨c, hc, hvc, fun b hb hvb => (h ⟨b, hb, hvb⟩).elim⟩
      · exact (h (mem_biUnion.mp hv)).elim
  let f (v : α) := if hv : v ∈ S then (owner v hv).choose else v
  have hf (v : α) (hv : v ∈ S) : owns v (f v) := by
    simpa only [f, dif_pos hv] using (owner v hv).choose_spec
  let fiber (c : α) := S.filter fun v => f v = c
  have hsmall (c : α) (hc : c ∈ C) : inner c ⊆ fiber c := by
    intro v hv
    have hvS : v ∈ S := mem_union_right _ (mem_biUnion.mpr ⟨c, hc, hv⟩)
    exact mem_filter.mpr ⟨hvS, (hf v hvS).2.2 c hc hv⟩
  let B := (C.image fiber).filter Finset.Nonempty
  have hkeep (c : α) (hc : c ∈ C) : fiber c ∈ B :=
    mem_filter.mpr ⟨mem_image_of_mem _ hc, (hne c hc).mono (hsmall c hc)⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · apply Finset.pairwiseDisjoint_iff.mpr
    intro A hA A' hA' hinter
    obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_filter.mp hA).1
    obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_filter.mp hA').1
    obtain ⟨v, hv⟩ := hinter
    obtain ⟨hx, hy⟩ := mem_inter.mp hv
    exact congrArg fiber ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  · intro v hv
    have hvS : v ∈ S := mem_union_left _ hv
    exact mem_biUnion.mpr ⟨fiber (f v), hkeep _ (hf v hvS).1, mem_filter.mpr ⟨hvS, rfl⟩⟩
  · intro U hU
    obtain ⟨c, hc, rfl⟩ := mem_image.mp (mem_filter.mp hU).1
    refine ⟨c, hc, hsmall c hc, ?_⟩
    intro v hv
    obtain ⟨hvS, hfc⟩ := mem_filter.mp hv
    exact hfc ▸ (hf v hvS).2.1

/-- Pack typical centers and their small balls into disjoint blocks of controlled
size and diameter, covering at least the typical set. -/
theorem pack {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V) {ε R D s : ℝ}
    (hε : 0 < ε) (he1 : ε ≤ 1/2) (hr : 1 ≤ R) (hd : 0 < D) (hs : 0 ≤ s)
    (hs' : s ≤ ε*D) (hsize : (1-ε)*nr V ≤ (T.card : ℝ))
    (ht : ∀ v ∈ T, (1-ε)*D ≤ d G v ∧ (1-ε)*R ≤ ((ball G v s).card : ℝ) ∧
      ((ball G v (2*s)).card : ℝ) ≤ (1+ε)*R) :
    ∃ B : Finset (Finset V), (B : Set (Finset V)).PairwiseDisjoint id ∧
      (1-ε)*nr V ≤ ((B.biUnion id).card : ℝ) ∧ ∀ U ∈ B,
        (1-ε)*R ≤ (U.card : ℝ) ∧ (U.card : ℝ) ≤ (1+ε)*R ∧
        (∀ v ∈ U, (1-4*ε)*D ≤ d G v) ∧ (∀ v ∈ U, ∀ w ∈ U, dist G v w ≤ 4*ε*D) := by
  classical
  obtain ⟨C, hCT, hsep, hcov⟩ := packCenters G T hs
  have hdis : (C : Set V).PairwiseDisjoint (fun c => ball G c s) := by
    intro c hc b hb hcb
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have h₁ := (packMemBall G c v s).mp hv
    have h₂ := (packMemBall G b v s).mp hw
    rw [packDistComm G b v] at h₂
    linarith only [h₁, h₂, neighborhood_dist_triangle G c v b, hsep hc hb hcb]
  have hnest (c : V) (_ : c ∈ C) : ball G c s ⊆ ball G c (2*s) := by
    intro v hv
    exact (packMemBall G c v _).mpr (((packMemBall G c v _).mp hv).trans (by linarith only [hs]))
  have hpos : 0 < (1-ε)*R := mul_pos (by linarith only [he1]) (zero_lt_one.trans_le hr)
  have hne (c : V) (hc : c ∈ C) : (ball G c s).Nonempty := by
    apply card_pos.mp
    exact_mod_cast hpos.trans_le (ht c (hCT hc)).2.1
  obtain ⟨B, hB, hTB, hU⟩ := packFibers T C (fun c => ball G c s)
    (fun c => ball G c (2*s)) hdis hnest hne hcov
  refine ⟨B, hB, hsize.trans (Nat.cast_le.mpr (card_le_card hTB)), ?_⟩
  intro U h
  obtain ⟨c, hc, hin, hout⟩ := hU U h
  obtain ⟨hdc, hlo, hhi⟩ := ht c (hCT hc)
  have hdist (v : V) (hv : v ∈ U) : dist G c v ≤ 2*s := (packMemBall G c v _).mp (hout hv)
  refine ⟨hlo.trans (Nat.cast_le.mpr (card_le_card hin)),
    (Nat.cast_le.mpr (card_le_card hout)).trans hhi, ?_, ?_⟩
  · intro v hv
    have hdiff := (le_abs_self (d G c - d G v)).trans (abs_d_sub_d_le_dist G c v)
    linarith only [hdc, hdiff, hdist v hv, hs', mul_nonneg hε.le hd.le]
  · intro v hv w hw
    have htri := neighborhood_dist_triangle G v c w
    rw [packDistComm G v c] at htri
    linarith only [htri, hdist v hv, hdist w hw, hs']

end Erdos713.Stab
