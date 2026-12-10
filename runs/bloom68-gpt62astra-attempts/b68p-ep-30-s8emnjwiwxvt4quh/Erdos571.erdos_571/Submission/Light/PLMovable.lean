import Submission.Light.PLSift

/-! # Peeling on actual restriction maps, with a finite charge potential

A failing mobility test removes its *entire* off-coordinate fibre. This
strictly decreases the sum of the numbers of occurring off-coordinate keys,
so no fibre is charged a second time. A set-aside fibre, likewise, is removed
as a whole from the current family. -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance movableFunDecEq {α β : Type} : DecidableEq (α→β) := fun _ _ => propDecidable _
variable {T : Page} {P : Pin T} (W : Foot T P) {V : Type}

def off {A : Type} (v : A) (f : A→V) (x : {x : A // x≠v}) := f x.val

def Flex (C : Finset (W.dom→V)) (J : ℕ) := ∀ p∈C, ∀ F : Finset V, F.card≤J →
  ∃ r∈C, W.Agree r p ∧ ∀ x : W.dom, x.val∉W.leaves → r x∉F

def Mobile (B : Finset W.dom) (C : Finset (W.dom→V)) (M : ℕ) := ∀ x∈B, ∀ p∈C, ∀ F : Finset V, F.card≤M →
  ∃ r∈C, off x r=off x p ∧ r x∉F

def weight (B : Finset W.dom) (S : Finset (W.dom→V)) := ∑ x∈B, (S.image (off x)).card

theorem peel_rows (B : Finset W.dom) (J M : ℕ) (S : Finset (W.dom→V)) : ∃ aside cost C : Finset (W.dom→V),
    aside⊆S ∧ cost⊆S ∧ C⊆S ∧ S⊆aside∪cost∪C ∧ W.Hits aside J ∧ cost.card≤M*weight W B S ∧ Flex W C J ∧ Mobile W B C M := by
  induction eq : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have next (G : Finset (W.dom→V)) (hGS : G⊆S) (ne : G.Nonempty) : (S\G).card < n := by
      have H := card_sdiff_add_card_eq_card hGS; have := card_pos.mpr ne; omega
    have leW (Z : Finset (W.dom→V)) (sub : Z⊆S) : weight W B Z ≤ weight W B S := sum_le_sum (fun x _ => card_le_card (image_subset_image sub))
    by_cases f : Flex W S J
    · by_cases m : Mobile W B S M
      · exact ⟨∅,∅,S,empty_subset _,empty_subset _,Subset.rfl,by simp,by simp [Foot.Hits],by simp,f,m⟩
      unfold Mobile at m; push Not at m
      obtain ⟨x,hx,p,hp,F,hF,fail⟩ := m
      let G := slice S (off x) (off x p)
      let Z := S\G
      have pg : p∈G := mem_slice.mpr ⟨hp,rfl⟩
      have ge (q) (hq : q∈G) : q x∈F := fail q (mem_slice.mp hq).1 (mem_slice.mp hq).2
      have size : G.card≤M := by
        apply le_trans _ hF; apply card_le_card_of_injOn (fun p : W.dom→V => p x) (fun q hq => ge q hq); intro r hr s hs e; funext y
        by_cases hy : y=x
        · simpa [hy] using e
        · exact congrFun ((mem_slice.mp hr).2.trans (mem_slice.mp hs).2.symm) ⟨y,hy⟩
      have strict : weight W B Z < weight W B S := by
        apply sum_lt_sum (fun i _ => card_le_card (image_subset_image (sdiff_subset (s := S) (t := G))))
        refine ⟨x,hx,card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨image_subset_image sdiff_subset,?_⟩)⟩
        intro eq; have hv : off x p∈Z.image (off x) := eq ▸ mem_image_of_mem (off x) hp
        obtain ⟨q,hq,he⟩ := mem_image.mp hv; exact (mem_sdiff.mp hq).2 (mem_slice.mpr ⟨(mem_sdiff.mp hq).1,he⟩)
      obtain ⟨A,E,C,a,e,c,cov,hit,cnt,fl,mo⟩ := ih _ (next G (filter_subset ..) ⟨p,pg⟩) Z rfl
      refine ⟨A,E∪G,C,a.trans sdiff_subset,union_subset (e.trans sdiff_subset) (filter_subset ..),c.trans sdiff_subset,?_,hit,?_,fl,mo⟩
      · intro r hr; by_cases hn : r∈G
        · exact mem_union_left _ (mem_union_right _ (mem_union_right _ hn))
        have h := cov (mem_sdiff.mpr ⟨hr,hn⟩); simp only [mem_union] at h ⊢; tauto
      · have H := Nat.mul_le_mul_left M (show weight W B Z+1 ≤ weight W B S from strict); have H' := card_union_le E G; nlinarith only [H,H',cnt,size]
    · unfold Flex at f; push Not at f; obtain ⟨p,hp,F,hF,fail⟩ := f
      let G := S.filter (fun q => W.Agree q p)
      let Z := S\G
      have pg : p∈G := mem_filter.mpr ⟨hp,fun _ _ => rfl⟩
      obtain ⟨A,E,C,a,e,c,cov,hit,cnt,fl,mo⟩ := ih _ (next G (filter_subset ..) ⟨p,pg⟩) Z rfl
      refine ⟨G∪A,E,C,union_subset (filter_subset ..) (a.trans sdiff_subset),e.trans sdiff_subset,c.trans sdiff_subset,?_,?_,cnt.trans (Nat.mul_le_mul_left _ (leW Z sdiff_subset)),fl,mo⟩
      · intro r hr; by_cases hn : r∈G
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hn))
        have hh := cov (mem_sdiff.mpr ⟨hr,hn⟩); simp only [mem_union] at hh ⊢; tauto
      · intro r hr; rcases mem_union.mp hr with hr|hr
        · refine ⟨F,hF,?_⟩; intro q hq same
          rcases mem_union.mp hq with hg|ha
          · exact fail _ (mem_filter.mp hg).1 (mem_filter.mp hg).2
          · have hz := mem_sdiff.mp (a ha); exact (hz.2 (mem_filter.mpr ⟨hz.1,fun x hx => (same x hx).trans ((mem_filter.mp hr).2 x hx)⟩)).elim
        · obtain ⟨F,hF,H⟩ := hit r hr; refine ⟨F,hF,?_⟩; intro q hq same
          rcases mem_union.mp hq with hg|ha
          · have hz := mem_sdiff.mp (a hr); exact (hz.2 (mem_filter.mpr ⟨hz.1,fun x hx => (same x hx).symm.trans ((mem_filter.mp hg).2 x hx)⟩)).elim
          · exact H q ha same

/-- Bridge a host-local restoration routine and the off-leaf rooted-tree
upper counts to the eventual core-negation API. The constants J,M need not
be functions of the cap B. -/
theorem movable_peel {h : T.lo<T.hi} {K : ℕ} (B : Finset W.dom) (J M : ℕ) (R : (w : Host K)→Finset (Restr W w)→Prop)
    (count : ∀ (w : Host K) x, x∈B → (((pages T h w).image W.proj).image (off x)).card≤w.n*(K*w.d)^(W.f-1))
    (mk : ∀ (w : Host K) (C : Finset (Restr W w)), C⊆(pages T h w).image W.proj → Flex W C J → Mobile W B C M → R w C) : Peel W h K R := by
  refine ⟨fun _ => J,fun _ => M*B.card,?_⟩; intro w
  let S := (pages T h w).image W.proj
  obtain ⟨a,e,c,_,_,hc,cov,hit,cnt,fl,mo⟩ := peel_rows W B J M S
  have size : weight W B S ≤ B.card*(w.n*(K*w.d)^(W.f-1)) := sum_le_card_nsmul _ _ _ (count w)
  exact ⟨a,e,c,cov,hit,cnt.trans ((Nat.mul_le_mul_left _ size).trans_eq (by ring)),mk w c hc fl mo⟩

end
end PP.PL
