import Submission.RoutesDefs
import Submission.RouteLinksCounting

/-! Routing the gaps of a skeleton through a common-neighbor reservoir. -/
namespace EG
namespace RouteLinksAux

private abbrev GoodMid (E : ES) (M : VS) (a : Edge) (m : ℕ) : Prop :=
  a.1 ≠ a.2 → m ∈ M ∧ ed a.1 m ∈ E ∧ ed m a.2 ∈ E

private theorem of_mem_spokes {a e : Edge} {m : ℕ} (he : e ∈ spokes a m) :
    a.1 ≠ a.2 ∧ ∃ z, Touches z a ∧ e = ed z m := by
  by_cases h : a.1 = a.2
  · simp [spokes, h] at he
  · rw [spokes, if_neg h] at he
    refine ⟨h, ?_⟩
    rcases Finset.mem_insert.mp he with h₁ | h₂
    · exact ⟨a.1, Or.inl rfl, h₁⟩
    · exact ⟨a.2, Or.inr rfl, (Finset.mem_singleton.mp h₂).trans (ed_comm ..)⟩

/-- Sorting the two endpoints cannot swap a `U` vertex with an `M` vertex. -/
private theorem same_spoke {U M : VS} (hd : Disjoint U M) {z w m n : ℕ}
    (hz : z ∈ U) (hn : n ∈ M) (h : ed z m = ed w n) : z = w ∧ m = n := by
  have hcross : z ≠ n := fun hzn => Finset.disjoint_left.mp hd (hzn ▸ hz) hn
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [ed_fst, ed_snd] at h₁ h₂
  omega

/-- Extend a partial routing by one gap. Exclude the image of the old midpoints
only on requests incident to one of the two new endpoints. -/
private theorem fresh_mid {E : ES} {U M : VS} {S : Finset Req} {L : ℕ}
    (hd : Disjoint U M) (d : Req → Edge) (mid : Req → ℕ)
    (hmid : ∀ q ∈ S, GoodMid E M (d q) (mid q))
    (hb : ∀ z ∈ U, (S.filter (fun q => Touches z (d q))).card ≤ L + 8)
    (a : Edge) (hx : a.1 ∈ U) (hy : a.2 ∈ U)
    (hc : a.1 ≠ a.2 → 4 * L + 40 ≤ (nb E M a.1 ∩ nb E M a.2).card) :
    ∃ m, GoodMid E M a m ∧ ∀ q ∈ S, Disjoint (spokes a m) (spokes (d q) (mid q)) := by
  classical
  by_cases hloop : a.1 = a.2
  · exact ⟨0, fun h => (h hloop).elim, fun q _ => by simp [spokes, hloop]⟩
  let used (z : ℕ) := (S.filter (fun q => Touches z (d q))).image mid
  have bound (z) (hz : z ∈ U) : (used z).card ≤ L + 8 := Finset.card_image_le.trans (hb z hz)
  have hlt : (used a.1 ∪ used a.2).card < (nb E M a.1 ∩ nb E M a.2).card := by
    have := Finset.card_union_le (used a.1) (used a.2)
    have := bound _ hx
    have := bound _ hy
    have := hc hloop
    omega
  obtain ⟨m, hm, hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hm₁, hm₂⟩ := Finset.mem_inter.mp hm
  refine ⟨m, fun _ => ⟨(Finset.mem_filter.mp hm₁).1, (Finset.mem_filter.mp hm₁).2, ?_⟩, ?_⟩
  · rw [ed_comm]; exact (Finset.mem_filter.mp hm₂).2
  · intro q hq
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨_, z, hz, hez⟩ := of_mem_spokes he
    obtain ⟨hnl, w, hw, hew⟩ := of_mem_spokes he'
    have hzU : z ∈ U := hz.elim (fun h => h ▸ hx) (fun h => h ▸ hy)
    obtain ⟨hzw, hmn⟩ := same_spoke hd hzU (hmid q hq hnl).1 (hez.symm.trans hew)
    have hu : m ∈ used z := by
      rw [hmn]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, hzw ▸ hw⟩)
    apply hfresh
    rcases hz with rfl | rfl
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ hu

end RouteLinksAux

open RouteLinksAux in
/-- Fill every nonloop gap with two edges through a common neighbor in `M`,
without reusing a spoke anywhere in the family. -/
theorem routeLinks {E F : ES} {T U M A : VS} {P : Finset (List ℕ)} {c : ℕ → ℕ} {L : ℕ}
    (hon : On E T) (hAU : A ⊆ U) (hd : Disjoint U M) (hF : F ⊆ ind E (U \ A))
    (hpa : PathsOn P A) (hdeg : ∀ x ∈ U, (nb F U x).card ≤ L)
    (hc : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → c x = c y → 4 * L + 40 ≤ (nb E M x ∩ nb E M y).card)
    (sk : Skeleton P F c) : Nonempty (Links P sk.B E M) := by
  classical
  let R := requests P sk.B
  let d := leg sk.B
  suffices ∀ S ⊆ R, ∃ f : Req → ℕ, (∀ q ∈ S, GoodMid E M (d q) (f q)) ∧
      (S : Set Req).PairwiseDisjoint (fun q => spokes (d q) (f q)) by
    obtain ⟨mid, hm, hs⟩ := this R (Finset.Subset.refl _)
    exact ⟨⟨mid, hm, hs⟩⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, by simp, by simp⟩
  | @insert r S hr ih =>
    intro hR
    obtain ⟨hrR, hSR⟩ := Finset.insert_subset_iff.mp hR
    obtain ⟨mid, hm, hsep⟩ := ih hSR
    obtain ⟨hx, hy, heq⟩ := request_spec hon hAU hF hpa sk hrR
    have hb (z) (hz : z ∈ U) : (S.filter (fun q => Touches z (d q))).card ≤ L + 8 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hSR)).trans (congestion hon hF hpa hdeg sk z hz)
    obtain ⟨m, hgood, hdis⟩ := fresh_mid hd d mid hm hb (d r) hx hy (fun hn => hc _ hx _ hy hn heq)
    let f := Function.update mid r m
    have hfr : f r = m := Function.update_self ..
    have hfold {q} (hq : q ∈ S) : f q = mid q :=
      Function.update_of_ne (fun (he : q = r) => hr (he ▸ hq)) m mid
    refine ⟨f, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | h
      · rwa [hfr]
      · rw [hfold h]; exact hm q h
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem (s := (S : Set Req)) hr]
      constructor
      · intro i hi j hj hij
        change Disjoint (spokes (d i) (f i)) (spokes (d j) (f j))
        rw [hfold hi, hfold hj]
        exact hsep hi hj hij
      · intro q hq
        rw [hfr, hfold hq]; exact hdis q hq

end EG
