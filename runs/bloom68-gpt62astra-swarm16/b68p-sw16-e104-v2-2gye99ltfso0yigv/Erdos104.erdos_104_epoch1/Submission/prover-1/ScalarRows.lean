import Submission.ScalarThom
import Submission.ScalarSlices
import Submission.ScalarPacketRanks
noncomputable section
namespace Erdos104.ScalarRows
open ScalarJet ScalarThom ScalarSlices ScalarPacketRanks Finset MvPolynomial
attribute [local instance low] Classical.propDecidable
def region (G : Poly) (D : ℕ) (v : Plane) := connectedComponentIn (locus G D v) v
def ComponentBound (D B : ℕ) : Prop := ∀ G : Poly, G.totalDegree ≤ D → ∀ A : Finset Plane,
    (A.image (region G D)).card ≤ B
variable {M : Type*}
private theorem big_fiber {X : Type*} (U : Finset M) (f : M → X) {K : ℕ}
    (hK : (U.image f).card ≤ K) : ∃ W ⊆ U, U.card ≤ K*W.card ∧
      ∀ e ∈ W, ∀ g ∈ W, f e = f g := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact ⟨∅,by simp⟩
  let F (x : X) := U.filter fun e => f e = x
  obtain ⟨t,_,ht⟩ := (U.image f).exists_max_image (fun x => (F x).card) (hU.image f)
  have hc := U.card_le_mul_card_image (f := f) (F t).card ht
  refine ⟨F t,filter_subset _ _,?_,fun _ he _ hg => (mem_filter.mp he).2.trans (mem_filter.mp hg).2.symm⟩
  exact hc.trans ((Nat.mul_le_mul_left _ hK).trans (Nat.mul_comm ..).le)
def WithinOrder (W : Finset M) (b c : M → ℝ) (rev : Bool) : Prop :=
  ∀ e ∈ W, ∀ f ∈ W, b e < b f → Earlier rev (c e) (c f)
private theorem orient_region (G : Poly) (D : ℕ) (hd : G.totalDegree ≤ D)
    (W : Finset M) (b c : M → ℝ) (z : M → Plane := fun e => ![b e,c e])
    (coords : ∀ e, z e = ![b e,c e] := by intros; rfl)
    (hz : ∀ e ∈ W, eval (z e) G = 0) (nr : ∀ e ∈ W, ∀ j, line (z e) j G ≠ 0)
    (same : ∀ e ∈ W, ∀ f ∈ W, region G D (z e) = region G D (z f)) :
    ∃ rev, WithinOrder W b c rev := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨r,hr⟩
  · exact ⟨false,by simp [WithinOrder]⟩
  let S := region G D (z r)
  have sub : S ⊆ locus G D (z r) := connectedComponentIn_subset ..
  have mem (e : W) : z e ∈ S := by
    change z e ∈ region G D (z r); rw [← same e e.property r hr]; exact mem_connectedComponentIn (show word G D (z e) = word G D (z e) from rfl)
  let x (s : S) := s.val 0; let y (s : S) := s.val 1
  have inj (j : Axis) : Function.Injective (fun s : S => s.val j) := fun x y he => Subtype.ext
    (injOn_locus G D hd (hz r hr) (nr r hr) j (sub x.property) (sub y.property) he)
  let := Subtype.preconnectedSpace (s := S) isPreconnected_connectedComponentIn
  have so := ConnectedOrder.sample_order (x := x) (y := y)
    ((continuous_apply 0).comp continuous_subtype_val) (inj 0)
    ((continuous_apply 1).comp continuous_subtype_val) (inj 1) (univ : Finset W) (fun e => ⟨z e,mem e⟩)
  rcases so with so | so
  · refine ⟨false,fun e he f hf h => ?_⟩
    have H := so ⟨e,he⟩ (mem_univ _) ⟨f,hf⟩ (mem_univ _)
    simpa [x,y,coords,Earlier,h] using H
  · refine ⟨true,fun e he f hf h => ?_⟩
    have H := so ⟨e,he⟩ (mem_univ _) ⟨f,hf⟩ (mem_univ _)
    simpa [x,y,coords,Earlier,h] using H
private lemma menu_le (U : Finset M) (f : M → ℝ) {q} (cap : ∀ x, (U.filter fun e => f e=x).card ≤ q)
    (S : Finset ℝ) : (U.filter fun e => f e ∈ S).card ≤ S.card * q := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact (Finset.sum_le_sum fun x (_ : x ∈ S) => cap x).trans_eq (by simp)
theorem orient_slice {D B q : ℕ} (law : ComponentBound D B) (G : Poly) (hg : G ≠ 0) (hd : G.totalDegree ≤ D)
    (U : Finset M) (b c : M → ℝ) (hb : ∀ x, (U.filter fun e => b e=x).card ≤ q)
    (hc : ∀ x, (U.filter fun e => c e=x).card ≤ q) (hz : ∀ e ∈ U, eval ![b e,c e] G=0) :
    ∃ (W : Finset M) (rev : Bool), W ⊆ U ∧ WithinOrder W b c rev ∧ U.card ≤ 2*D*q + B*W.card := by
  obtain ⟨bad,hbad,ok⟩ := exceptional_axes G hg
  let z (e : M) : Plane := ![b e,c e]
  let T := U.filter fun e => b e ∉ bad 0 ∧ c e ∉ bad 1
  have ht : U.card ≤ T.card + 2*D*q := by
    have sub : U \ T ⊆ (U.filter fun e => b e ∈ bad 0) ∪ (U.filter fun e => c e ∈ bad 1) := by
      intro e he; obtain ⟨he,hno⟩ := mem_sdiff.mp he; by_cases h : b e ∈ bad 0
      · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he,by by_contra hn; exact hno (mem_filter.mpr ⟨he,h,hn⟩)⟩)
    have loss := (card_le_card sub).trans (card_union_le ..)
    have h0 := (menu_le U b hb (bad 0)).trans (Nat.mul_le_mul_right q ((hbad 0).trans hd))
    have h1 := (menu_le U c hc (bad 1)).trans (Nat.mul_le_mul_right q ((hbad 1).trans hd))
    have hs : T ⊆ U := filter_subset _ _
    have hh := card_sdiff_add_card_eq_card hs; rw [Nat.mul_assoc]; omega
  have ntr (e : M) (he : e ∈ T) : ∀ j, line (z e) j G ≠ 0 := by
    have he' := (mem_filter.mp he).2; intro j; fin_cases j
    · exact ok (z e) 1 0 (by decide) he'.2
    · exact ok (z e) 0 1 (by decide) he'.1
  have hbnd := law G hd (T.image z)
  rw [image_image] at hbnd
  obtain ⟨W,hW,hm,hcomp⟩ := big_fiber T (region G D ∘ z) hbnd
  have hw : W ⊆ U := hW.trans (filter_subset _ _)
  obtain ⟨s,hs⟩ := orient_region G D hd W b c z (fun _ => rfl) (fun e he => hz e (hw he)) (fun e he => ntr e (hW he)) hcomp
  exact ⟨W,s,hw,hs,by omega⟩
private lemma pair_cap_fiber (E : Finset M) (a b : M → ℝ) {q : ℕ} (hc : PairCap E a b q) (r s : ℝ) :
    ((E.filter fun e => a e=r).filter fun e => b e=s).card ≤ q := by
  simpa only [filter_filter] using hc r s
theorem orient (H : MvPolynomial (Fin 3) ℂ) (hnz : H ≠ 0) {D B q n : ℕ}
    (hd : H.totalDegree ≤ D) (law : ComponentBound D B) (E : Finset M) (a b c : M → ℝ)
    (ha : (E.image a).card ≤ n) (hb : (E.image b).card ≤ n)
    (hab : PairCap E a b q) (hac : PairCap E a c q)
    (eqn : ∀ e ∈ E, eval ![(c e:ℂ),(b e:ℂ),(a e:ℂ)] H = 0) :
    ∃ (T : Finset M) (rev : Bool), T ⊆ E ∧ RowOrder T a b c rev ∧
      E.card ≤ 3*D*q*n + 2*B*T.card := by
  obtain ⟨p,hp,dP,hZ⟩ := exists_real_relation H hnz
  obtain ⟨bad,dbad,out⟩ := except_anchors p hp
  let E' := E.filter fun e => a e ∉ bad
  let A := E'.image a
  let row (r : ℝ) := E'.filter fun e => a e=r
  have sub : E' ⊆ E := filter_subset _ _
  have an : A.card ≤ n := (card_le_card (image_mono _ sub)).trans ha
  have lev (r : ℝ) : (E.filter fun e => a e = r).card ≤ q * n := by
    let R := E.filter fun e => a e=r
    have hi : (R.image b).card ≤ n := (card_le_card (image_mono _ (filter_subset _ _))).trans hb
    exact (R.card_le_mul_card_image (f := b) q fun s _ => pair_cap_fiber E a b hab r s).trans
      (Nat.mul_le_mul_left q hi)
  have start : E.card ≤ E'.card + D*q*n := by
    have tot := card_filter_add_card_filter_not (s := E) (fun e => a e ∈ bad)
    have bill := (menu_le E a lev bad).trans (Nat.mul_le_mul_right (q*n) ((dbad.trans dP).trans hd))
    change (E.filter fun e => a e ∈ bad).card + E'.card = E.card at tot
    rw [Nat.mul_assoc]; omega
  have row_sub (r) : row r ⊆ E := (filter_subset _ _).trans sub
  have capF (r) (f : M → ℝ) (cap : PairCap E a f q) (x : ℝ) :
      ((row r).filter fun e => f e=x).card ≤ q :=
    (card_le_card (filter_subset_filter _ (filter_subset_filter _ sub))).trans (pair_cap_fiber E a f cap r x)
  have one (r : ℝ) (hr : r ∈ A) := orient_slice law (slice r p)
    (out r (by obtain ⟨e,he,rfl⟩ := mem_image.mp hr; exact (mem_filter.mp he).2))
    ((slice_degree ..).trans (dP.trans hd)) (row r) b c (capF r b hab) (capF r c hac) (by
      intro e he
      rw [← (mem_filter.mp he).2,eval_slice]; apply hZ
      have hvec : (Complex.ofReal ∘ ![c e,b e,a e]) = ![(c e:ℂ),(b e:ℂ),(a e:ℂ)] := by funext i; fin_cases i <;> rfl
      rw [hvec]; exact eqn e (row_sub r he))
  choose! W rev hwSub ho hBill using one
  let U := A.biUnion W
  have sliceU {e : M} (he : e ∈ U) : a e ∈ A ∧ e ∈ W (a e) := by
    obtain ⟨r,hr,hw⟩ := mem_biUnion.mp he
    have ea := (mem_filter.mp (hwSub r hr hw)).2
    rw [ea]; exact ⟨hr,hw⟩
  have ue : U ⊆ E := fun _ he => row_sub _ (hwSub _ (sliceU he).1 (sliceU he).2)
  have hdis : (A : Set ℝ).PairwiseDisjoint W := by
    intro r hr s hs hne; apply Finset.disjoint_left.mpr; intro e he hf; apply hne
    exact (mem_filter.mp (hwSub r hr he)).2.symm.trans (mem_filter.mp (hwSub s hs hf)).2
  have hmass : E'.card ≤ 2*D*q*n + B*U.card := by
    calc
      _ = ∑ r ∈ A, (row r).card := card_eq_sum_card_image ..
      _ ≤ ∑ r ∈ A, (2*D*q + B*(W r).card) := sum_le_sum hBill
      _ = A.card*(2*D*q) + B*U.card := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]; rw [← card_biUnion hdis]; rfl
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (2*D*q) an]
  obtain ⟨T,hTU,sz,same⟩ := big_fiber U (fun e => rev (a e)) (K := 2) (card_le_univ ..)
  rcases T.eq_empty_or_nonempty with rfl | ⟨e₀,h₀⟩
  · exact ⟨∅,false,empty_subset _,(by simp [RowOrder]),by simp only [card_empty,mul_zero] at sz ⊢; nlinarith⟩
  refine ⟨T,rev (a e₀),hTU.trans ue,?_,by nlinarith [Nat.mul_le_mul_left B sz]⟩
  intro e he f hf hef hlt
  rw [← same e he e₀ h₀]
  exact ho (a e) (sliceU (hTU he)).1 e (sliceU (hTU he)).2 f (hef ▸ (sliceU (hTU hf)).2) hlt
theorem dense_or_small (H : MvPolynomial (Fin 3) ℂ) (hnz : H ≠ 0) {D B q n J : ℕ}
    (hd : H.totalDegree ≤ D) (law : ComponentBound D B) (E : Finset M) (a b c : M → ℝ)
    (ha : (E.image a).card ≤ n) (hb : (E.image b).card ≤ n) (hc : (E.image c).card ≤ n)
    (hab : PairCap E a b q) (hac : PairCap E a c q)
    (eqn : ∀ e ∈ E, eval ![(c e:ℂ),(b e:ℂ),(a e:ℂ)] H = 0) (dense : n^2 ≤ J*E.card) :
    n ≤ 6*D*q*J ∨ ∃ (T : Finset M) (rev : Bool), Rows E T a b c n rev ∧ n^2 ≤ (4*B*q*J)*T.card := by
  obtain ⟨T,s,sub,ho,hm⟩ := orient H hnz hd law E a b c ha hb hab hac eqn
  by_cases small : n ≤ 6*D*q*J
  · exact Or.inl small
  obtain ⟨U,hU,hi,hsize⟩ := faithful_subset T a b q (hab.mono sub)
  refine Or.inr ⟨U,s,⟨hU.trans sub,ha,hb,hc,hi,ho.mono hU⟩,?_⟩
  have large := Nat.mul_le_mul_right n (le_of_not_ge small)
  have h0 := dense.trans (Nat.mul_le_mul_left J hm)
  have h1 := Nat.mul_le_mul_left (2*B*J) hsize
  nlinarith
end Erdos104.ScalarRows
