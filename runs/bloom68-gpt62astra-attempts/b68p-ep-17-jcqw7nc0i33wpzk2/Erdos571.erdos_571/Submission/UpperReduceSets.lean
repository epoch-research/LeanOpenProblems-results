import Submission.UpperPath

/-! Vertex-subset counting for the reduction from arbitrary hosts. All edge counts in
this file are directed, so restriction and vertex deletion use ordinary products. -/
namespace E571.UpperProof
open Finset
variable {W : Type} (G : SimpleGraph W)

noncomputable def darts (s : Finset W) : Finset (W×W) := by classical exact (s×ˢs).filter (fun e => G.Adj e.1 e.2)
noncomputable def nbr (s : Finset W) (v : W) := by classical exact s.filter (G.Adj v)
@[simp] theorem mem_darts {s : Finset W} {p : W×W} : p∈darts G s ↔ (p.1∈s ∧ p.2∈s) ∧ G.Adj p.1 p.2 := by classical simp [darts]
@[simp] theorem mem_nbr {s : Finset W} {v w : W} : w∈nbr G s v ↔ w∈s ∧ G.Adj v w := by classical simp [nbr]

theorem darts_card (s : Finset W) : (darts G s).card = ∑ v∈s, (nbr G s v).card := by
  classical simp only [darts,nbr,card_filter,sum_product]
theorem darts_le (s : Finset W) : (darts G s).card ≤ s.card*s.card := by classical exact (card_filter_le ..).trans_eq (card_product ..)
theorem nbr_mono {s t : Finset W} (h : s⊆t) (v) : nbr G s v ⊆ nbr G t v := fun _ hv => mem_nbr G |>.mpr ⟨h ((mem_nbr G).mp hv).1,((mem_nbr G).mp hv).2⟩

theorem degree_restrict [Fintype W] [DecidableRel G.Adj] (s : Finset W) (v : s) :
    (G.induce (s : Set W)).degree v = (nbr G s v).card := by
  classical
  have hh := congrArg Finset.card (SimpleGraph.map_neighborFinset_induce (s := (s : Set W)) (G:=G) v)
  rw [card_map,Finset.toFinset_coe] at hh
  rw [←SimpleGraph.card_neighborFinset_eq_degree]; refine Eq.trans ?_ (congrArg card (show G.neighborFinset v.val ∩ s = nbr G s v.val from ?_))
  · convert hh using 2; ext; simp
  · ext w; simp [G.mem_neighborFinset, and_comm]

theorem univ_darts [Fintype W] [DecidableRel G.Adj] : (darts G univ).card = 2*G.edgeFinset.card := by
  classical
  rw [darts_card,←G.sum_degrees_eq_twice_card_edges];apply sum_congr rfl;intro v _
  rw [←G.card_neighborFinset_eq_degree]; congr 1;ext w;simp [G.mem_neighborFinset]

/-- Cost of deleting a low degree vertex (both orientations). -/
theorem erase_darts [DecidableEq W] (s : Finset W) (v : W) : (darts G s).card ≤ (darts G (s.erase v)).card + 2*(nbr G s v).card := by
  classical
  let N := nbr G s v
  let R := ({v} : Finset W) ×ˢ N
  let C := N ×ˢ ({v} : Finset W)
  have hh : darts G s ⊆ darts G (s.erase v) ∪ (R ∪ C) := by
    rintro ⟨x,y⟩ he; obtain ⟨⟨hx,hy⟩,hxy⟩ := (mem_darts G).mp he
    by_cases h₁ : x=v
    · subst x; exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,(mem_nbr G).mpr ⟨hy,hxy⟩⟩))
    by_cases h₂ : y=v
    · subst y; exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨(mem_nbr G).mpr ⟨hx,hxy.symm⟩,mem_singleton_self _⟩))
    exact mem_union_left _ ((mem_darts G).mpr ⟨⟨mem_erase.mpr ⟨h₁,hx⟩,mem_erase.mpr ⟨h₂,hy⟩⟩,hxy⟩)
  refine (card_le_card hh).trans ((card_union_le ..).trans (Nat.add_le_add_left ((card_union_le ..).trans_eq ?_) _))
  simp [R,C,N,two_mul]

theorem peel (s : Finset W) (δ : ℝ) (h : 2*δ*s.card < (darts G s).card) :
    ∃ B ⊆ s, B.Nonempty ∧ ∀ b∈B, δ ≤ (nbr G B b).card := by
  classical
  let viable := s.powerset.filter (fun B => 2*δ*B.card < (darts G B).card)
  have hs : s∈viable := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩
  obtain ⟨B,hB,hm⟩ := viable.exists_min_image card ⟨s,hs⟩
  obtain ⟨hb,hc⟩ := mem_filter.mp hB; have hbs := mem_powerset.mp hb
  have hne : B.Nonempty := by by_contra! hn; subst B; simp [darts] at hc
  refine ⟨B,hbs,hne,?_⟩; intro b hb; by_contra! hlow
  have hc' : ((B.erase b).card : ℝ)+1=B.card := by exact_mod_cast card_erase_add_one hb
  have hh : ((darts G B).card : ℝ) ≤ (darts G (B.erase b)).card + 2*(nbr G B b).card := by exact_mod_cast erase_darts G B b
  have h' : B.erase b ∈ viable := mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans hbs),by nlinarith⟩
  exact (Nat.not_le_of_lt (card_erase_lt_of_mem hb)) (hm _ h')

/-- A cover by `q` vertex buckets of capacity `m`, avoiding any rounding convention. -/
theorem buckets (q m : ℕ) (s : Finset W) (h : s.card ≤ q*m) :
    ∃ f : Fin q → Finset W, (∀ i, f i ⊆ s ∧ (f i).card ≤ m) ∧ ∀ v∈s, ∃ i, v∈f i := by
  classical
  induction q generalizing s with
  | zero => have he : s=∅ := card_eq_zero.mp (by simpa using h); subst s; exact ⟨Fin.elim0,fun i => i.elim0,by simp⟩
  | succ q ih =>
    obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq (min_le_left s.card m)
    have hsmall : (s\A).card ≤ q*m := by rw [card_sdiff_of_subset hA,hAc];rw [Nat.succ_mul] at h;omega
    obtain ⟨f,hf,hfc⟩ := ih _ hsmall
    refine ⟨Fin.cases A f,Fin.cases ⟨hA,hAc.trans_le (min_le_right ..)⟩ (fun i => ⟨(hf i).1.trans sdiff_subset,(hf i).2⟩),?_⟩
    intro v hv; by_cases ha : v∈A
    · exact ⟨0,ha⟩
    · obtain ⟨i,hi⟩ := hfc _ (mem_sdiff.mpr ⟨hv,ha⟩);exact ⟨i.succ,hi⟩

theorem darts_cover {s T : Finset W} {q : ℕ} (f : Fin q → Finset W) (h : ∀ v∈s, ∃ i, v∈f i) [DecidableEq W] :
    (darts G s).card ≤ (darts G (s\T)).card + ∑ i, (darts G (T∪f i)).card := by
  classical
  let g (i) := darts G (T∪f i)
  have hh : darts G s ⊆ darts G (s\T) ∪ univ.biUnion g := by
    rintro ⟨x,y⟩ he; obtain ⟨⟨hx,hy⟩,ha⟩ := (mem_darts G).mp he
    by_cases h₁ : x∈T
    · obtain ⟨i,hi⟩ := h _ hy; exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,(mem_darts G).mpr ⟨⟨mem_union_left _ h₁,mem_union_right _ hi⟩,ha⟩⟩)
    by_cases h₂ : y∈T
    · obtain ⟨i,hi⟩ := h _ hx; exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,(mem_darts G).mpr ⟨⟨mem_union_right _ hi,mem_union_left _ h₂⟩,ha⟩⟩)
    exact mem_union_left _ ((mem_darts G).mpr ⟨⟨mem_sdiff.mpr ⟨hx,h₁⟩,mem_sdiff.mpr ⟨hy,h₂⟩⟩,ha⟩)
  exact (card_le_card hh).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

theorem anchored_restrict {F : Frame} {k : ℕ} (s : Finset W) (h : F.Anchored k (G.induce (s : Set W))) : F.Anchored k G := by
  obtain ⟨f,ha,he⟩ := h; exact ⟨f.trans (Function.Embedding.subtype _),ha,he⟩
end E571.UpperProof
