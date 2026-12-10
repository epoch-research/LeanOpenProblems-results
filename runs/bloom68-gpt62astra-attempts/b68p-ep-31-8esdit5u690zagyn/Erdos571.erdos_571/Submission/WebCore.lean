import Submission.WebEmbed

/-! Extracting a core from the last edges. When a vertex is peeled, charge its
paths to labels that disappear: prefixes on the left and endpoint pairs on the right. -/
namespace Erdos571.Work.WebCount
open Finset Classical
noncomputable section
variable {α β γ U : Type}

private theorem peel (S : Finset α) (key : α → β) (node : β → U) (other : α → U) {c M : ℕ}
    (hcap : ∀ t, (fib S (fun a => (key a, other a)) t).card ≤ c)
    (z : U) (hz : z ∈ S.image (node ∘ key))
    (hlo : ((fib S (node ∘ key) z).image other).card ≤ M) :
    ∃ T ⊂ S, ∃ b, (T.image key).card + b ≤ (S.image key).card ∧ S.card ≤ T.card + M*c*b := by
  let A := fib S (node ∘ key) z
  let T := S \ A
  have hsub : T ⊆ S := sdiff_subset
  have hA : A ⊆ S := fun _ ha => (mem_fib.mp ha).1
  obtain ⟨x,hx,ex⟩ := mem_image.mp hz
  have hne : T ≠ S := by
    intro e; have h : x ∈ T := e ▸ hx; exact (mem_sdiff.mp h).2 (mem_fib.mpr ⟨hx,ex⟩)
  let B := A.image key
  let N := A.image other
  have hdis : Disjoint (T.image key) B := by
    apply disjoint_left.mpr; intro y hy hb
    obtain ⟨t,ht,et⟩ := mem_image.mp hy; obtain ⟨a,ha,ea⟩ := mem_image.mp hb
    exact (mem_sdiff.mp ht).2 (mem_fib.mpr ⟨hsub ht,(congrArg node (et.trans ea.symm)).trans (mem_fib.mp ha).2⟩)
  have hcov : A.card ≤ (B ×ˢ N).card * c := count_le A _ (fun a => (key a,other a))
    (fun a ha => mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ ha⟩)
    (fun t _ => (card_le_card (fib_mono hA _ t)).trans (hcap t))
  rw [card_product] at hcov
  refine ⟨T,Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩,B.card,?_,?_⟩
  · rw [← card_union_of_disjoint hdis]; exact card_le_card (union_subset (image_subset_image hsub) (image_subset_image hA))
  · have hc := (card_le_card_sdiff_add_card (s := S) (t := A)).trans (Nat.add_le_add_left hcov T.card)
    apply hc.trans; apply Nat.add_le_add_left; rw [mul_comm (M*c) B.card, ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)

/-- Two types of labels bound the multiplicity of a bundle of last edges.
Neither bound is a bound on the size of the endpoint shadow alone. -/
theorem core_of_labels {G : SimpleGraph U} (S : Finset α) (key₁ : α → β) (key₂ : α → γ)
    (n₁ : β → U) (n₂ : γ → U) (M F : ℕ)
    (h₁ : ∀ t, (fib S (fun a => (key₁ a,n₂ (key₂ a))) t).card ≤ 1)
    (h₂ : ∀ t, (fib S (fun a => (key₂ a,n₁ (key₁ a))) t).card ≤ F)
    (hadj : ∀ a ∈ S, G.Adj (n₁ (key₁ a)) (n₂ (key₂ a)))
    (hlarge : M * (S.image key₁).card + M*F * (S.image key₂).card < S.card) :
    ∃ C : Core G M, C.side false ⊆ S.image (n₂ ∘ key₂) := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  let l := n₁ ∘ key₁; let r := n₂ ∘ key₂
  have reduceStep (T : Finset α) (hT : T ⊂ S)
      (hc : M * (T.image key₁).card + M*F * (T.image key₂).card < T.card) :
      ∃ C : Core G M, C.side false ⊆ S.image r := by
    have hs : T ⊆ S := hT.subset
    obtain ⟨C,hC⟩ := ih T hT (fun t => (card_le_card (fib_mono hs _ t)).trans (h₁ t))
      (fun t => (card_le_card (fib_mono hs _ t)).trans (h₂ t)) (fun a ha => hadj a (hs ha)) hc
    exact ⟨C,hC.trans (image_subset_image hs)⟩
  by_cases hl : ∃ z ∈ S.image l, ((fib S l z).image r).card ≤ M
  · obtain ⟨z,hz,hlo⟩ := hl
    obtain ⟨T,hT,b,hb,hc⟩ := peel S key₁ n₁ r h₁ z hz hlo
    have hB := Nat.mul_le_mul_left M hb
    have hC := Nat.mul_le_mul_left (M*F) (card_le_card (image_subset_image (f := key₂) hT.subset))
    simp only [Nat.mul_add,Nat.mul_one] at hB hc
    exact reduceStep T hT (by omega)
  by_cases hr : ∃ y ∈ S.image r, ((fib S r y).image l).card ≤ M
  · obtain ⟨y,hy,hlo⟩ := hr
    obtain ⟨T,hT,b,hb,hc⟩ := peel S key₂ n₂ l h₂ y hy hlo
    have hB := Nat.mul_le_mul_left (M*F) hb
    have hC := Nat.mul_le_mul_left M (card_le_card (image_subset_image (f := key₁) hT.subset))
    rw [Nat.mul_add] at hB
    exact reduceStep T hT (by omega)
  have hne : S.Nonempty := card_pos.mp (by omega)
  let side : Bool → Finset U := fun b => if b then S.image l else S.image r
  refine ⟨⟨side,?_,?_⟩,Subset.rfl⟩
  · intro b; cases b <;> exact hne.image _
  · intro b z hz; cases b
    · have hc : M ≤ ((fib S r z).image l).card := Nat.le_of_lt (lt_of_not_ge (fun hn => hr ⟨z,hz,hn⟩))
      apply hc.trans; apply card_le_card; intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,he⟩ := mem_fib.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha,he ▸ (hadj _ ha).symm⟩
    · have hc : M ≤ ((fib S l z).image r).card := Nat.le_of_lt (lt_of_not_ge (fun hn => hl ⟨z,hz,hn⟩))
      apply hc.trans; apply card_le_card; intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,he⟩ := mem_fib.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha,he ▸ hadj _ ha⟩

/-- Pick distinct popular partners. Every item initially has at least |V|/T partners;
after s selections at least a (2T)^(-s) fraction of the items remain. -/
theorem common_partners (S : Finset α) (V : Finset U) (R : α → U → Prop) (s T : ℕ)
    (hT : 0 < T) (hsize : 2*T*s < V.card) (hv : ∀ a ∈ S, V.card ≤ T * (V.filter (R a)).card) :
    ∃ X ⊆ V, X.card = s ∧ ∃ P ⊆ S, S.card ≤ (2*T)^s * P.card ∧ ∀ a ∈ P, ∀ x ∈ X, R a x := by
  induction s with
  | zero => exact ⟨∅,empty_subset _,by simp,S,Subset.rfl,by simp,by simp⟩
  | succ s ih =>
    obtain ⟨X,hX,hc,P,hP,hp,hR⟩ := ih (by rw [Nat.mul_succ] at hsize; omega)
    let W := V \ X
    have hW : W.Nonempty := card_pos.mp (by
      have := card_le_card_sdiff_add_card (s := V) (t := X); dsimp [W]; rw [Nat.mul_succ] at hsize; nlinarith)
    obtain ⟨x,hx,hkeep⟩ := popular P W R hW (T := 2*T) (by
      intro a ha; have hh := hv a (hP ha)
      have hsub : V.filter (R a) ⊆ W.filter (R a) ∪ X := by
        intro v hm; by_cases h : v ∈ X
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hm).1,h⟩,(mem_filter.mp hm).2⟩)
      have hdel := (card_le_card hsub).trans (card_union_le ..)
      have hm := Nat.mul_le_mul_left T hdel
      have hw : W.card ≤ V.card := card_le_card sdiff_subset
      rw [Nat.mul_add,hc] at hm; rw [Nat.mul_succ] at hsize; nlinarith)
    obtain ⟨hxV,hxX⟩ := mem_sdiff.mp hx
    refine ⟨insert x X,insert_subset hxV hX,by simp [card_insert_of_notMem hxX,hc],P.filter (fun a => R a x),
      (filter_subset ..).trans hP,?_,?_⟩
    · exact hp.trans (by rw [pow_succ,mul_assoc]; exact Nat.mul_le_mul_left _ hkeep)
    · intro a ha y hy; rcases mem_insert.mp hy with rfl | hy
      · exact (mem_filter.mp ha).2
      · exact hR _ (mem_filter.mp ha).1 _ hy

end
end Erdos571.Work.WebCount
