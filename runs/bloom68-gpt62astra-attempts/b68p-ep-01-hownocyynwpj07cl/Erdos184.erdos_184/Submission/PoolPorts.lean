import Submission.PoolEdges

/-! Discard from the edge pool exactly the edges touched by a demand endpoint.
For a pair of distinct labels the orientation in `Supplies.enough` is unique. -/
namespace EG184.PoolProof
open Finset
noncomputable section
open scoped Classical

/-- Pool edges touched by `I`; counting incidences gives an upper bound even
when both endpoints are in `I`. -/
def hit (G : Edges) (I : Finset ℕ) : Edges := I.biUnion (incident G)

def away (G : Edges) (I : Finset ℕ) : Edges := G \ hit G I

lemma mem_hit {G I e} : e ∈ hit G I ↔ e ∈ G ∧ ∃ v ∈ I, v ∈ e := by
  simp only [hit, mem_biUnion, incident, mem_filter]
  constructor
  · rintro ⟨v,hv,he,hve⟩; exact ⟨he,v,hv,hve⟩
  · rintro ⟨he,v,hv,hve⟩; exact ⟨v,hv,he,hve⟩

lemma hit_subset (G I) : hit G I ⊆ G := fun _ he => (mem_hit.mp he).1

lemma mem_away {G I e} : e ∈ away G I ↔ e ∈ G ∧ ∀ v ∈ e, v ∉ I := by
  simp only [away,mem_sdiff,mem_hit]
  constructor
  · rintro ⟨he,hn⟩; exact ⟨he,fun v hv hi => hn ⟨he,v,hi,hv⟩⟩
  · rintro ⟨he,hn⟩; exact ⟨he,fun ⟨_,v,hi,hv⟩ => hn v hv hi⟩

lemma away_subset (G I) : away G I ⊆ G := sdiff_subset

lemma ports_away {F E S f} (hF : F ⊆ allowed E S f) (I) : On (away F I) (S \ I) := by
  intro x y hxy
  obtain ⟨he,hn⟩ := mem_away.mp hxy
  obtain ⟨_,hx,hy,hne⟩ := mem_allowed.mp (hF he)
  exact ⟨mem_sdiff.mpr ⟨hx,hn _ (Sym2.mem_mk_left ..)⟩,
    mem_sdiff.mpr ⟨hy,hn _ (Sym2.mem_mk_right ..)⟩, fun h => hne (congrArg f h)⟩

/-- Pairs counted with prescribed first and second labels, as in the interface. -/
def ordered (G : Edges) (V : Finset ℕ) (f : ℕ → ℕ) (i j : ℕ) : Finset (ℕ × ℕ) :=
  (V ×ˢ V).filter (fun xy => f xy.1 = i ∧ f xy.2 = j ∧ s(xy.1,xy.2) ∈ G)

private lemma mem_ordered {G V f i j x y} : (x,y) ∈ ordered G V f i j ↔
    x ∈ V ∧ y ∈ V ∧ f x = i ∧ f y = j ∧ s(x,y) ∈ G := by
  simp only [ordered,mem_filter,mem_product,and_assoc]

/-- All untouched edges of the fiber appear in the ordered supply. -/
private lemma supply_bound {F E S f} (hF : F ⊆ allowed E S f) (I i j) :
    (away (fiber f F s(i,j)) I).card ≤ (ordered (away F I) (S \ I) f i j).card := by
  apply card_le_card_of_surjOn (fun xy : ℕ × ℕ => s(xy.1,xy.2))
  rintro ⟨x,y⟩ hxy
  obtain ⟨hfib,hn⟩ := mem_away.mp hxy
  obtain ⟨he,hlabels⟩ := mem_filter.mp hfib
  have hP := mem_away.mpr ⟨he,hn⟩
  obtain ⟨hx,hy,_⟩ := ports_away hF I x y hP
  rcases Sym2.eq_iff.mp hlabels with ⟨hi,hj⟩|⟨hj,hi⟩
  · exact ⟨(x,y),mem_ordered.mpr ⟨hx,hy,hi,hj,hP⟩,rfl⟩
  · exact ⟨(y,x),mem_ordered.mpr ⟨hy,hx,hi,hj,Sym2.eq_swap (a := x) (b := y) ▸ hP⟩,Sym2.eq_swap⟩

/-- If all edges demanded by this label pair were retained in `F`, their count
is at most the number of touched edges in the fiber. -/
private lemma demand_bound {E F I f i j} (hne : i ≠ j)
    (hkeep : ∀ x ∈ I, ∀ y ∈ I, f x = i → f y = j → s(x,y) ∈ E → s(x,y) ∈ F) :
    (ordered E I f i j).card ≤ (hit (fiber f F s(i,j)) I).card := by
  apply card_le_card_of_injOn (fun xy : ℕ × ℕ => s(xy.1,xy.2))
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hi,hj,he⟩ := mem_ordered.mp hxy
    exact mem_hit.mpr ⟨mem_filter.mpr ⟨hkeep x hx y hy hi hj he,by simp [hi,hj]⟩,
      x,hx,Sym2.mem_mk_left ..⟩
  · rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · have h₁ := (mem_ordered.mp hxy).2.2.1
      have h₂ := (mem_ordered.mp hzw).2.2.2.1
      exact (hne (h₁.symm.trans h₂)).elim

/-- A full fiber supplies the global cap; in every other fiber maximality
includes all the demand edges. Both conclusions use the same load bound. -/
theorem enough_away {F E S I f b M N} (hF : F ⊆ allowed E S f) (hI : I ⊆ S)
    (hroom : ∀ v ∈ I, inc F v < b)
    (hmax : ∀ e ∈ allowed E S f, (∀ v ∈ e, inc F v < b) →
      (fiber f F (e.map f)).card < M → e ∈ F)
    (hload : ∀ p, 4 * (∑ v ∈ I, inc (fiber f F p) v) ≤ (fiber f F p).card)
    (hcap : 2*N ≤ M) (i j : ℕ) (hne : i ≠ j) :
    min (ordered E I f i j).card N ≤ (ordered (away F I) (S \ I) f i j).card := by
  let Q := fiber f F s(i,j)
  have hsplit : (away Q I).card + (hit Q I).card = Q.card := card_sdiff_add_card_eq_card (hit_subset Q I)
  have ht : (hit Q I).card ≤ ∑ v ∈ I, inc Q v := card_biUnion_le
  have hl : 4 * (∑ v ∈ I, inc Q v) ≤ Q.card := hload s(i,j)
  apply le_trans _ (supply_bound hF I i j)
  change min (ordered E I f i j).card N ≤ (away Q I).card
  by_cases full : M ≤ Q.card
  · exact (min_le_right ..).trans (by omega)
  · have hd : (ordered E I f i j).card ≤ (hit Q I).card := by
      apply demand_bound hne
      intro x hx y hy hi hj he
      apply hmax _ (mem_allowed.mpr ⟨he,hI hx,hI hy,by simpa [hi,hj] using hne⟩)
      · exact Sym2.ball.mpr ⟨hroom x hx,hroom y hy⟩
      · rw [Sym2.map_mk,hi,hj]; exact lt_of_not_ge full
    exact (min_le_left ..).trans (hd.trans (by omega))

end
end EG184.PoolProof
