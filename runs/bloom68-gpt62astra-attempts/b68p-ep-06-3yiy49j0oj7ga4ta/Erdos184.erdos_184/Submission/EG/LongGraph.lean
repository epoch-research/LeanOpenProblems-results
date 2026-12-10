import Submission.EG.DenseDefs

/-! Small incidence bounds for the long phase. `T` may be any subset of
the vertices, not necessarily an entire side. -/
namespace EG.Long

variable {E J : Edges ℕ} {X Z S T : Finset ℕ}

lemma on_between (h : Between E X Z) (hd : Disjoint X Z) : On E (X ∪ Z) := by
  intro x z hxz
  rcases h x z hxz with ⟨hx,hz⟩ | ⟨hx,hz⟩
  · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _ hz,
      fun he => Finset.disjoint_left.mp hd (he ▸ hx) hz⟩
  · exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_left _ hz,
      fun he => Finset.disjoint_left.mp hd (he ▸ hz) hx⟩

lemma adj_mono (he : J ⊆ E) (hs : T ⊆ S) (x : ℕ) : adjIn J x T ⊆ adjIn E x S :=
  fun _ hy => Finset.mem_filter.mpr ⟨hs (Finset.mem_filter.mp hy).1, he (Finset.mem_filter.mp hy).2⟩

lemma degree_mono {d : ℝ} (h : MaxDeg E S d) (he : J ⊆ E) (hs : T ⊆ S) : MaxDeg J T d :=
  fun x hx => (Nat.cast_le.mpr (Finset.card_le_card (adj_mono he hs x))).trans (h x (hs hx))

def star (E : Edges ℕ) (x : ℕ) (S : Finset ℕ) := (adjIn E x S).image fun y => s(x,y)

lemma edge_mem_star {x y : ℕ} (hy : y ∈ S) (he : s(x,y) ∈ E) : s(x,y) ∈ star E x S :=
  Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,he⟩,rfl⟩

lemma graph_card_le (hon : On E S) : E.card ≤ S.card*S.card := by
  have hsub : E ⊆ S.biUnion (fun x => star E x S) := by
    intro e; induction e using Sym2.ind with | _ x y =>
      intro he; obtain ⟨hx,hy,_⟩ := hon x y he
      exact Finset.mem_biUnion.mpr ⟨x,hx,edge_mem_star hy he⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, (star E x S).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, S.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (Finset.card_filter_le ..)
    _ = _ := by simp

@[simp] lemma mem_restrict {x y : ℕ} : s(x,y) ∈ induced E S ↔ s(x,y) ∈ E ∧ x ∈ S ∧ y ∈ S := by
  simp [induced]

/-- Deleting all vertices of `T` costs at most the degree bound times `|T|`. -/
lemma delete_cost {d : ℝ} (hon : On E S) (hdeg : MaxDeg E S d) (hT : T ⊆ S) :
    (E.card : ℝ) ≤ (induced E (S \ T)).card + T.card*d := by
  let H := T.biUnion (fun x => star E x S)
  have hsub : E ⊆ induced E (S \ T) ∪ H := by
    intro e; induction e using Sym2.ind with | _ x y =>
      intro he; obtain ⟨hx,hy,_⟩ := hon x y he
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hxT,edge_mem_star hy he⟩)
      by_cases hyT : y ∈ T
      · apply Finset.mem_union_right; apply Finset.mem_biUnion.mpr
        refine ⟨y,hyT,?_⟩; rw [Sym2.eq_swap]; exact edge_mem_star hx (Sym2.eq_swap ▸ he)
      exact Finset.mem_union_left _ (mem_restrict.mpr ⟨he,Finset.mem_sdiff.mpr ⟨hx,hxT⟩,
        Finset.mem_sdiff.mpr ⟨hy,hyT⟩⟩)
  have hun : E.card ≤ (induced E (S \ T)).card + H.card := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  have hcost : H.card ≤ ∑ x ∈ T, (adjIn E x S).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  calc
    _ ≤ (induced E (S \ T)).card + (H.card : ℝ) := by exact_mod_cast hun
    _ ≤ (induced E (S \ T)).card + ∑ x ∈ T, ((adjIn E x S).card : ℝ) := by gcongr; exact_mod_cast hcost
    _ ≤ (induced E (S \ T)).card + ∑ _ ∈ T, d := by gcongr with x hx; exact hdeg x (hT hx)
    _ = _ := by simp

/-- Stars on one side, counting just the neighbors on the other side, are
edge-disjoint. In particular high-degree pins can be charged to distinct edges. -/
lemma sum_degree_le_card (hd : Disjoint T Z) : ∑ x ∈ T, (adjIn E x Z).card ≤ E.card := by
  have hdj : (T : Set ℕ).PairwiseDisjoint (fun x => star E x Z) := by
    intro x hx y hy hxy; apply Finset.disjoint_left.mpr
    rintro e he he'; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨w,hw,heq⟩ := Finset.mem_image.mp he'
    rcases Sym2.eq_iff.mp heq with ⟨h,_⟩ | ⟨_,h⟩
    · exact hxy h.symm
    · exact Finset.disjoint_left.mp hd hx (h ▸ (Finset.mem_filter.mp hw).1)
  have hc (x : ℕ) : (star E x Z).card = (adjIn E x Z).card := by
    apply Finset.card_image_of_injective
    intro a b hab; rcases Sym2.eq_iff.mp hab with ⟨_,h⟩ | ⟨h,h'⟩ <;> omega
  calc
    _ = ∑ x ∈ T, (star E x Z).card := by simp_rw [hc]
    _ = (T.biUnion fun x => star E x Z).card := (Finset.card_biUnion hdj).symm
    _ ≤ _ := Finset.card_le_card (by
      intro e he; obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp he
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hz).2)

end EG.Long
