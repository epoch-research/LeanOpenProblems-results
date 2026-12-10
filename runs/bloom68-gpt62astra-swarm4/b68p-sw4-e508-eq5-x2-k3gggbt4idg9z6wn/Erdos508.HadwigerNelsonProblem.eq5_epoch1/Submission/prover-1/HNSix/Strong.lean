import Submission.HNSix.MatchTriple

/-! A strong triple's closed complementary palette, without a choice of cluster labels. -/
namespace HNSix.Strong
open Set HNSix.MatchGeom

/-- The conclusion, and the only interface required from the analytic TRACE lemma. -/
def PairSeparated (F : Hue → Set ℂ) : Prop := ∀ (x y : ℂ) (i j k : Hue), x ≠ y → i ≠ j → i ≠ k →
    (∀ z, dist z x = 1 → z ∈ F i ∨ z ∈ F j) → (∀ z, dist z y = 1 → z ∈ F i ∨ z ∈ F k) → 1 ≤ dist x y

theorem circle {F : Hue → Set ℂ} (hF : IsFiveCover F) {x : ℂ} {A : Finset Hue}
    (hp : ∀ i ∈ A, x ∈ F i) (hw : ∀ i ∈ A, ∀ j ∈ A, ¬Weak F x i j)
    {y : ℂ} (hy : dist y x = 1) : ∃ i ∉ A, y ∈ F i := by
  let T := {t : ℝ | ∃ i ∉ A, x+dir t ∈ F i}
  have ht : IsClosed T := by
    have E : T = ⋃ i : {i : Hue // i ∉ A}, trace F x i := by ext s; simp [T,trace]
    rw [E]; exact isClosed_iUnion_of_finite (fun _ => closed_trace hF _ _)
  have H : stable F x ⊆ T := by
    intro t hst; by_contra! hnT
    have Honly : ∀ i, x+dir t ∈ F i → i ∈ A := by by_contra! hf; obtain ⟨i,hi,ei⟩ := hf; exact hnT ⟨i,ei,hi⟩
    obtain ⟨i,hi⟩ := hF.2.1 (x+dir t)
    obtain ⟨j,hj,hji⟩ : ∃ j, x+dir t ∈ F j ∧ j≠i := by
      by_contra! h
      exact hF.2.2 i _ (unique_interior hF h) x (hp i (Honly i hi)) (by simp [dist_eq_norm])
    apply hw i (Honly i hi) j (Honly j hj)
    refine ⟨hji.symm,hp i (Honly i hi),hp j (Honly j hj),x+dir t,by simp [dist_eq_norm],?_⟩
    intro k hk; by_contra! hn₁
    exact noTripleArcAt hF x t k j i hn₁.2 hn₁.1 hji (arc_of_stable hst hk)
      (arc_of_stable hst hj) (arc_of_stable hst hi)
  obtain ⟨t,hd⟩ := exists_dir (show ‖y-x‖ = 1 by rwa [dist_eq_norm] at hy)
  have hm : t ∈ T := closure_minimal H ht (dense_stable hF x t)
  simpa only [T,mem_ofPred_eq,hd,add_sub_cancel] using hm

private theorem other_exists (A : Finset Hue) (hA : A.card = 3) (i : Hue) (hi : i ∉ A) :
    ∃ j, i ≠ j ∧ ∀ h : Hue, h ∉ A → h=i ∨ h=j := by
  have hc : Aᶜ.card = 2 := by rw [Finset.card_compl,hA]; decide
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
  have mem (z : Hue) : z∉A ↔ z=a ∨ z=b := by rw [← Finset.mem_compl,he]; simp
  rcases (mem i).mp hi with rfl|rfl
  · exact ⟨b,hab,fun k hk => (mem k).mp hk⟩
  · exact ⟨a,hab.symm,fun k hk => ((mem k).mp hk).symm⟩

theorem comp_pal {F : Hue → Set ℂ} (hF : IsFiveCover F) {x : ℂ} {A : Finset Hue}
    (hc : A.card = 3) (hp : ∀ i ∈ A, x ∈ F i) (hw : ∀ i ∈ A, ∀ j ∈ A, ¬Weak F x i j)
    {i : Hue} (hi : i ∉ A) : ∃ j, i ≠ j ∧ ∀ y, dist y x = 1 → y ∈ F i ∨ y ∈ F j := by
  obtain ⟨j,hj,h⟩ := other_exists A hc i hi; refine ⟨j,hj,?_⟩; intro y hdist
  obtain ⟨k,hk,hm⟩ := circle hF hp hw hdist
  rcases h k hk with rfl|rfl
  · exact Or.inl hm
  · exact Or.inr hm

end HNSix.Strong
