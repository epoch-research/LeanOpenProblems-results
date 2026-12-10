import Submission.EG.ReservoirBudget
import Submission.EG.ReservoirHits
import Submission.EG.ReservoirDescent

/-! # Disjoint thin sets with all backward and direct hits

Only the `|S|² L |S|` possible backward tests and the `|S|` direct tests
are presented to greedy set cover. No enumeration of cuts, requests, spent
edge sets, or partial paths occurs here.
-/
namespace EG.Reservoir
open Real
noncomputable section

private abbrev Idx := ℕ × ℕ × ℕ × ℕ
private def indices (S : VSet) (L : ℕ) : Finset Idx := S ×ˢ (S ×ˢ (Finset.range L ×ˢ S))
private def prev (E : Edges) (S : VSet) (a : ℝ) (p : Idx) := layer E S p.1 p.2.1 a p.2.2.1
private def backFamily (E : Edges) (S : VSet) (a : ℝ) (L : ℕ) : Finset VSet := by
  classical
  exact ((indices S L).filter fun p => p.2.2.2 ∈ fresh E S (prev E S a p) a).image
    (fun p => nbr E p.2.2.2 (prev E S a p))

private theorem back_spec {E S a L A} : A ∈ backFamily E S a L ↔
    ∃ r ∈ S, ∃ o ∈ S, ∃ j < L, ∃ v ∈ fresh E S (layer E S r o a j) a,
      nbr E v (layer E S r o a j) = A := by
  classical
  constructor
  · intro hA
    obtain ⟨⟨r,o,j,v⟩, hp, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hi,hv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr, ho, hj, _⟩ := (show r ∈ S ∧ o ∈ S ∧ j < L ∧ v ∈ S by simpa [indices] using hi)
    exact ⟨r,hr,o,ho,j,hj,v,hv,rfl⟩
  · rintro ⟨r,hr,o,ho,j,hj,v,hv,rfl⟩
    refine Finset.mem_image.mpr ⟨(r,o,j,v),Finset.mem_filter.mpr ⟨?_,hv⟩,rfl⟩
    have hvS := (Finset.mem_sdiff.mp (mem_fresh.mp hv).1).1
    simpa [indices] using And.intro hr (And.intro ho (And.intro hj hvS))

private theorem back_card {E S a L} (hL : L ≤ S.card) : (backFamily E S a L).card ≤ S.card^4 := by
  classical
  apply (Finset.card_image_le.trans (Finset.card_filter_le ..)).trans
  simp only [indices, Finset.card_product, Finset.card_range]
  calc _ ≤ S.card * (S.card * (S.card * S.card)) := by gcongr
       _ = _ := by ring

private theorem HitBudget.pick {S B : VSet} {m d : ℝ} (p : HitBudget S.card m d) (hn : 0 < S.card)
    {F : Finset VSet} (hnF : F.card ≤ S.card^4) (hs : ∀ A ∈ F, A ⊆ S)
    (hm : ∀ A ∈ F, m ≤ (A.card : ℝ)) (hcost : (B.card : ℝ) + (p.t*p.k : ℕ) ≤ 4*sizeCap S.card) :
    ∃ U ⊆ S \ B, U.card ≤ p.t*p.k ∧ ∀ A ∈ F, d ≤ ((A ∩ U).card : ℝ) := by
  obtain ⟨U,hU,hu,hUhit⟩ := multi_hit (S := S) (B := B) F (Finset.card_pos.mp hn) p.pos p.frac hs
    (t := p.t) (k := p.k) (fun A hA => by linarith only [p.density, hcost, hm A hA])
    (M := (S.card : ℝ)^4) (by positivity) (by exact_mod_cast hnF) p.time
  exact ⟨U,hU,hu,fun A hA => p.rounds.trans (by exact_mod_cast hUhit A hA)⟩

/-- The supply certificate that does not yet name any future pairs. -/
structure Thin (E : Edges) (S U : VSet) (p : Budget S.card) : Prop where
  subset : U ⊆ S
  size : (U.card : ℝ) ≤ sizeCap S.card
  degree : ∀ v ∈ S, neighbors S.card ≤ ((nbr E v U).card : ℝ)
  back : BackHits E S U p.a p.b (p.k+p.k)

/-- Pick one usable color while excluding up to two earlier colors. -/
theorem thin_avoiding {E S B} (p : Budget S.card) (he : Expands E S (expansion S.card))
    (hB : (B.card : ℝ) ≤ 2*sizeCap S.card) : ∃ U ⊆ S \ B, Thin E S U p := by
  have hn : 0 < S.card := lt_of_lt_of_le (by decide : 0 < 2) p.order
  have hcap : 0 ≤ sizeCap S.card := by unfold sizeCap; positivity
  have total := p.thin
  simp only [Nat.cast_add] at total
  have frontCost : 0 ≤ ((p.front.t*p.front.k : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨V,hV,hvCost,hVhit⟩ := p.back.pick (B := B) hn (back_card (E := E) (a := p.a) p.poly)
    (fun A hA => by
      obtain ⟨r,hr,o,_,j,_,v,_,rfl⟩ := back_spec.mp hA
      exact (Finset.filter_subset ..).trans (layer_sub hr j))
    (fun A hA => by obtain ⟨r,_,o,_,j,_,v,hv,rfl⟩ := back_spec.mp hA; exact (mem_fresh.mp hv).2)
    (by linarith only [hB,total,frontCost,hcap])
  let D := B ∪ V
  let F := S.image (fun v => nbr E v S)
  have hcard : F.card ≤ S.card^4 := Finset.card_image_le.trans (by
    simpa using pow_le_pow_right₀ (show 1 ≤ S.card by omega) (show 1 ≤ 4 by decide))
  have hvCost' : (V.card : ℝ) ≤ (p.back.t*p.back.k : ℕ) := by exact_mod_cast hvCost
  have hD : (D.card : ℝ) ≤ B.card + (V.card : ℝ) := by exact_mod_cast Finset.card_union_le B V
  obtain ⟨W,hW,hwCost,hWhit⟩ := p.front.pick (B := D) hn hcard
    (fun A hA => by obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA; exact Finset.filter_subset ..)
    (fun A hA => by obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA; exact min_degree he p.order hv)
    (by linarith only [hD,hB,hvCost',total,hcap])
  let U := V ∪ W
  have hU : U ⊆ S \ B := Finset.union_subset hV (hW.trans (Finset.sdiff_subset_sdiff_right S Finset.subset_union_left))
  have hUS : U ⊆ S := hU.trans Finset.sdiff_subset
  refine ⟨U,hU,hUS,?_,?_,?_⟩
  · have hcost : U.card ≤ p.back.t*p.back.k + p.front.t*p.front.k := (Finset.card_union_le ..).trans (Nat.add_le_add hvCost hwCost)
    exact (Nat.cast_le.mpr hcost).trans p.thin
  · intro v hv
    have hN := hWhit (nbr E v S) (Finset.mem_image_of_mem _ hv)
    apply hN.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    exact fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hw).2,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩
  · intro r hr o ho j hj v hv
    have hA := hVhit _ (back_spec.mpr ⟨r,hr,o,ho,j,hj,v,hv,rfl⟩)
    exact hA.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_left)))

/-- Three simultaneous colors. Only the vertices chosen for earlier colors
are withdrawn; the tests themselves remain those of the original graph. -/
theorem three_thin {E S} (p : Budget S.card) (he : Expands E S (expansion S.card)) :
    ∃ U : Fin 3 → VSet, Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∀ i, Thin E S (U i) p := by
  have hpos : 0 ≤ sizeCap S.card := by unfold sizeCap; positivity
  obtain ⟨V,_,hV⟩ := thin_avoiding (B := ∅) p he (by simp; positivity)
  obtain ⟨W,hWV,hW⟩ := thin_avoiding (B := V) p he (by linarith only [hV.size,hpos])
  have hVWsize : ((V ∪ W).card : ℝ) ≤ V.card + (W.card : ℝ) := by exact_mod_cast Finset.card_union_le V W
  obtain ⟨Z,hZVW,hZ⟩ := thin_avoiding (B := V ∪ W) p he (by linarith only [hVWsize,hV.size,hW.size])
  have dVW : Disjoint V W := Finset.disjoint_sdiff.mono_right hWV
  have dVZ : Disjoint V Z := Finset.disjoint_sdiff.mono Finset.subset_union_left hZVW
  have dWZ : Disjoint W Z := Finset.disjoint_sdiff.mono Finset.subset_union_right hZVW
  refine ⟨![V,W,Z], ?_, ?_⟩
  · intro i j hn; fin_cases i <;> fin_cases j
    all_goals first | exact (hn rfl).elim | exact dVW | exact dVZ | exact dWZ | exact dVW.symm | exact dVZ.symm | exact dWZ.symm
  · intro i; fin_cases i <;> first | exact hV | exact hW | exact hZ

end
end EG.Reservoir
