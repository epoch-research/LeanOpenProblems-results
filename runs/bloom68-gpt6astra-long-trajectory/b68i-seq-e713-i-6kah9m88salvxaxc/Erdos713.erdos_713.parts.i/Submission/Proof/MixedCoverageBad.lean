import Submission.Proof.MixedCoverageFirst

/-! Actual unconditional bad eight-set families. Repeated ports are paid
physically; same-edge centre independence is NEVER used. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable sampleFintype
variable {V : Type*} [Fintype V]

noncomputable def targetPairs (K : SimpleGraph V) (p A A' : V) : Finset (Finset V) :=
  (K.neighborFinset A ×ˢ K.neighborFinset A').biUnion fun qr => SingleWeak.tripleSets p qr.1 qr.2
lemma targetPairs_card (K : SimpleGraph V) (p A A' : V) :
    (targetPairs K p A A').card ≤ K.degree A*K.degree A'*(Fintype.card V)^5 := by
  exact card_biUnion_le.trans ((sum_le_sum (fun _ _ => SingleWeak.tripleSets_card _ _ _)).trans_eq
    (by simp [mul_assoc]))

noncomputable def pairSets (p q : V) : Finset (Finset V) :=
  (univ.powersetCard 8).filter fun J => p ≠ q ∧ {p,q} ⊆ J
lemma mem_pairSets {p q : V} {J : Finset V} : J ∈ pairSets p q ↔ J.card=8 ∧ p≠q ∧ p∈J ∧ q∈J := by
  simp [pairSets,and_assoc,insert_subset_iff,singleton_subset_iff]
lemma pairSets_card (p q : V) : (pairSets p q).card ≤ (Fintype.card V)^6 := by
  by_cases h : p=q
  · subst q; simp [pairSets]
  · have hc : ({p,q}:Finset V).card=2 := by simp [h]
    have hh := Subdivision.card_supersets_le_pow ({p,q}:Finset V) (t:=8) (by omega)
    simpa [pairSets,h,hc] using hh

def SameEvent (T K B : SimpleGraph V) (role : V → Fin 4) (p z b A A' : V) (w : Sample V) : Prop :=
  A ≠ A' ∧ First T K B role w p A z b ∧ First T K B role w p A' z b
noncomputable def sameTerm (T K B : SimpleGraph V) (role : V → Fin 4) (p z b A A' : V)
    (w : Sample V) : Finset (Finset V) := if SameEvent T K B role p z b A A' w then targetPairs K p A A' else ∅
noncomputable def sameBad (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) : Finset (Finset V) :=
  (univ : Finset (V × V × V × V × V)).biUnion fun i => sameTerm T K B role i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 w

def DifferentEvent (T K B : SimpleGraph V) (role : V → Fin 4) (b p z A p' z' A' : V) (w : Sample V) : Prop :=
  p ≠ p' ∧ First T K B role w p A z b ∧ First T K B role w p' A' z' b
noncomputable def differentTerm (T K B : SimpleGraph V) (role : V → Fin 4) (b p z A p' z' A' : V)
    (w : Sample V) : Finset (Finset V) := if DifferentEvent T K B role b p z A p' z' A' w then
      SingleWeak.differentFamily p p' (K.neighborFinset A) else ∅
noncomputable def differentBad (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) : Finset (Finset V) :=
  (univ : Finset (V × V × V × V × V × V × V)).biUnion fun i =>
    differentTerm T K B role i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2 w

def MiddleEvent (K : SimpleGraph V) (p q z : V) (w : Sample V) : Prop :=
  p ≠ q ∧ K.Adj p z ∧ K.Adj q z ∧ middle w p 0=z ∧ middle w q 0=z
noncomputable def middleTerm (K : SimpleGraph V) (p q z : V) (w : Sample V) : Finset (Finset V) :=
  if MiddleEvent K p q z w then pairSets p q else ∅
noncomputable def middleBad (K : SimpleGraph V) (w : Sample V) : Finset (Finset V) :=
  (univ : Finset (V × V × V)).biUnion fun i => middleTerm K i.1 i.2.1 i.2.2 w
noncomputable def allBad (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) : Finset (Finset V) :=
  (SingleWeak.outerBad K ∪ sameBad T K B role w) ∪ differentBad T K B role w ∪ middleBad K w

lemma sameTerm_expect (T K B : SimpleGraph V) (role : V → Fin 4) (p z b A A' : V)
    (M : ℝ) (hM : 0 ≤ M) (hdeg : ∀ v, (K.degree v:ℝ) ≤ M) :
    (sampleLaw T K B).expect (fun w => ((sameTerm T K B role p z b A A' w).card:ℝ)) ≤
      (coeff T K B role p A z b*coeff T K B role p A' z b/(K.degree p:ℝ)) *
        (M^2*(Fintype.card V:ℝ)^5) := by
  have hprob : (sampleLaw T K B).prob (SameEvent T K B role p z b A A') ≤
      coeff T K B role p A z b*coeff T K B role p A' z b/(K.degree p:ℝ) := by
    by_cases hne : A=A'
    · have he : (sampleLaw T K B).prob (SameEvent T K B role p z b A A')=0 := by simp [SameEvent,hne,FiniteLaw.prob]
      rw [he]; exact div_nonneg (mul_nonneg (coeff_nonneg _ _ _ _ _ _ _ _) (coeff_nonneg _ _ _ _ _ _ _ _)) (Nat.cast_nonneg _)
    · exact ((sampleLaw T K B).prob_mono (fun _ h => h.2)).trans_eq (first_same_probability _ _ _ _ _ _ _ _ _ hne)
  have hc : ((targetPairs K p A A').card:ℝ) ≤ M^2*(Fintype.card V:ℝ)^5 := by
    have hh : ((targetPairs K p A A').card:ℝ) ≤ (K.degree A:ℝ)*(K.degree A':ℝ)*(Fintype.card V:ℝ)^5 := by exact_mod_cast targetPairs_card K p A A'
    exact hh.trans (mul_le_mul_of_nonneg_right (by
      rw [pow_two]; exact mul_le_mul (hdeg A) (hdeg A') (Nat.cast_nonneg _) hM) (by positivity))
  unfold sameTerm
  rw [SingleWeak.expect_card_cond]
  have hh := mul_le_mul hc hprob ((sampleLaw T K B).prob_nonneg _) (by positivity)
  simpa only [mul_comm] using hh

lemma sameBad_expect (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (U M : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hcap : SingleWeak.OffBMesocap K (B.edgeFinset:Set (Sym2 V)) U)
    (hdeg : ∀ v, (K.degree v:ℝ) ≤ M) :
    (sampleLaw T K B).expect (fun w => ((sameBad T K B role w).card:ℝ)) ≤ U*M^3*(Fintype.card V:ℝ)^6 := by
  let c := M^2*(Fintype.card V:ℝ)^5
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum := (SingleWeak.expect_card_biUnion (sampleLaw T K B) (univ : Finset (V × V × V × V × V))
    (fun i w => sameTerm T K B role i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 w)).trans
    (sum_le_sum (fun i _ => sameTerm_expect _ _ _ _ _ _ _ _ _ M hM hdeg))
  have he : (∑ p, ∑ z, ∑ b, r T K B role p b z^2/(K.degree p:ℝ))*c =
      ∑ p, ∑ z, ∑ b, ∑ A, ∑ A',
        (coeff T K B role p A z b*coeff T K B role p A' z b/(K.degree p:ℝ))*c := by
    simp only [r,pow_two,sum_mul,mul_sum,sum_div,mul_assoc,mul_left_comm,mul_comm]
  calc
    _ ≤ (∑ p, ∑ z, ∑ b, r T K B role p b z^2/(K.degree p:ℝ))*c := by
      rw [he]; simpa only [Fintype.sum_prod_type,sameBad,c] using hsum
    _ ≤ (U*(Fintype.card V:ℝ)*M)*c := mul_le_mul_of_nonneg_right (same_moment _ _ _ hTK _ U M hU hcap hdeg) hc
    _ = _ := by dsimp [c]; ring

lemma differentTerm_expect (T K B : SimpleGraph V) (role : V → Fin 4) (b p z A p' z' A' : V)
    (M : ℝ) (hM : 0 ≤ M) (hdeg : ∀ v, (K.degree v:ℝ) ≤ M) :
    (sampleLaw T K B).expect (fun w => ((differentTerm T K B role b p z A p' z' A' w).card:ℝ)) ≤
      (coeff T K B role p A z b/(K.degree p:ℝ))*(coeff T K B role p' A' z' b/(K.degree p':ℝ))*
        (M*(Fintype.card V:ℝ)^5) := by
  have hprob : (sampleLaw T K B).prob (DifferentEvent T K B role b p z A p' z' A') ≤
      (coeff T K B role p A z b/(K.degree p:ℝ))*(coeff T K B role p' A' z' b/(K.degree p':ℝ)) := by
    by_cases hne : p=p'
    · have he : (sampleLaw T K B).prob (DifferentEvent T K B role b p z A p' z' A')=0 := by simp [DifferentEvent,hne,FiniteLaw.prob]
      rw [he]; exact mul_nonneg (div_nonneg (coeff_nonneg _ _ _ _ _ _ _ _) (Nat.cast_nonneg _))
        (div_nonneg (coeff_nonneg _ _ _ _ _ _ _ _) (Nat.cast_nonneg _))
    · exact ((sampleLaw T K B).prob_mono (fun _ h => h.2)).trans_eq (first_different_probability _ _ _ _ _ _ _ _ _ _ _ hne)
  have hc : ((SingleWeak.differentFamily p p' (K.neighborFinset A)).card:ℝ) ≤ M*(Fintype.card V:ℝ)^5 := by
    have hh : ((SingleWeak.differentFamily p p' (K.neighborFinset A)).card:ℝ) ≤ (K.degree A:ℝ)*(Fintype.card V:ℝ)^5 := by
      exact_mod_cast SingleWeak.differentFamily_card p p' (K.neighborFinset A)
    exact hh.trans (mul_le_mul_of_nonneg_right (hdeg A) (by positivity))
  unfold differentTerm
  rw [SingleWeak.expect_card_cond]
  simpa only [mul_comm] using mul_le_mul hc hprob ((sampleLaw T K B).prob_nonneg _) (by positivity)

lemma differentBad_expect (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (h9 : SquareCore.LocalNine K B)
    (M m : ℝ) (hM : 0 ≤ M) (hm : 0 < m) (hmin : ∀ p, 0 < K.degree p → m ≤ K.degree p)
    (hdeg : ∀ v, (K.degree v:ℝ) ≤ M) :
    (sampleLaw T K B).expect (fun w => ((differentBad T K B role w).card:ℝ)) ≤ 6400*M^5*(Fintype.card V:ℝ)^6/m^2 := by
  let c := M*(Fintype.card V:ℝ)^5
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum := (SingleWeak.expect_card_biUnion (sampleLaw T K B) (univ : Finset (V × V × V × V × V × V × V))
    (fun i w => differentTerm T K B role i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2 w)).trans
    (sum_le_sum (fun i _ => differentTerm_expect _ _ _ _ _ _ _ _ _ _ _ M hM hdeg))
  have he : (∑ b, centreLoad T K B role b^2)*c =
      ∑ b, ∑ p, ∑ z, ∑ A, ∑ p', ∑ z', ∑ A',
        (coeff T K B role p A z b/(K.degree p:ℝ))*(coeff T K B role p' A' z' b/(K.degree p':ℝ))*c := by
    simp only [centreLoad,r,pow_two,sum_mul,mul_sum,sum_div,mul_assoc,mul_left_comm]
  calc
    _ ≤ (∑ b, centreLoad T K B role b^2)*c := by rw [he]; simpa only [Fintype.sum_prod_type,differentBad,c] using hsum
    _ ≤ (6400*(Fintype.card V:ℝ)*M^4/m^2)*c := mul_le_mul_of_nonneg_right (centre_second_moment _ _ _ hTK _ h9 M m hM hm hmin hdeg) hc
    _ = _ := by dsimp [c]; ring

lemma middleTerm_expect (T K B : SimpleGraph V) (p q z : V) (m : ℝ) (hm : 0 < m)
    (hmin : ∀ p, 0 < K.degree p → m ≤ K.degree p) :
    (sampleLaw T K B).expect (fun w => ((middleTerm K p q z w).card:ℝ)) ≤
      (if z ∈ K.neighborFinset p ∩ K.neighborFinset q then (codeg K p q:ℝ) else 0) *
        ((Fintype.card V:ℝ)^6/m^2) := by
  by_cases he : p ≠ q ∧ K.Adj p z ∧ K.Adj q z
  · have hp : m ≤ K.degree p := hmin p ((K.degree_pos_iff_exists_adj p).mpr ⟨z,he.2.1⟩)
    have hq : m ≤ K.degree q := hmin q ((K.degree_pos_iff_exists_adj q).mpr ⟨z,he.2.2⟩)
    have hz : z ∈ K.neighborFinset p ∩ K.neighborFinset q := by simp [he.2.1,he.2.2]
    have hcodeg : (1:ℝ) ≤ (codeg K p q:ℝ) := by
      exact_mod_cast (show 0 < codeg K p q from card_pos.mpr ⟨z,hz⟩)
    have hprob : (sampleLaw T K B).prob (MiddleEvent K p q z) ≤ (1/m)^2 := by
      have hh := (sampleLaw T K B).prob_mono (fun w (h : MiddleEvent K p q z w) => h.2.2.2)
      rw [middle_different_probability T K B p q z he.1 he.2.1 he.2.2] at hh
      refine hh.trans ?_
      rw [pow_two]
      exact mul_le_mul (div_le_div₀ (by norm_num) le_rfl hm hp) (div_le_div₀ (by norm_num) le_rfl hm hq)
        (by positivity) (by positivity)
    unfold middleTerm
    rw [SingleWeak.expect_card_cond,if_pos hz]
    have hc : ((pairSets p q).card:ℝ) ≤ (Fintype.card V:ℝ)^6 := by exact_mod_cast pairSets_card p q
    calc
      _ ≤ (Fintype.card V:ℝ)^6*(1/m)^2 := mul_le_mul hc hprob ((sampleLaw T K B).prob_nonneg _) (by positivity)
      _ ≤ (codeg K p q:ℝ)*((Fintype.card V:ℝ)^6/m^2) := by
        have hh := mul_le_mul_of_nonneg_right hcodeg (show 0 ≤ (Fintype.card V:ℝ)^6/m^2 by positivity)
        simpa only [one_div,div_eq_mul_inv,inv_pow,one_mul] using hh
  · have hn (w : Sample V) : ¬ MiddleEvent K p q z w := fun h => he ⟨h.1,h.2.1,h.2.2.1⟩
    simp only [middleTerm,if_neg (hn _),card_empty,Nat.cast_zero,FiniteLaw.expect_const]
    split_ifs <;> positivity

lemma middleBad_expect (T K B : SimpleGraph V) (M m : ℝ) (hM : 0 ≤ M) (hm : 0 < m)
    (hmin : ∀ p, 0 < K.degree p → m ≤ K.degree p) (hdeg : ∀ v, (K.degree v:ℝ) ≤ M) :
    (sampleLaw T K B).expect (fun w => ((middleBad K w).card:ℝ)) ≤ M^3*(Fintype.card V:ℝ)^7/m^2 := by
  let c := (Fintype.card V:ℝ)^6/m^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum := (SingleWeak.expect_card_biUnion (sampleLaw T K B) (univ : Finset (V × V × V))
    (fun i w => middleTerm K i.1 i.2.1 i.2.2 w)).trans
    (sum_le_sum (fun i _ => middleTerm_expect T K B i.1 i.2.1 i.2.2 m hm hmin))
  have he (p q : V) : (∑ z : V, if z ∈ K.neighborFinset p ∩ K.neighborFinset q then (codeg K p q:ℝ) else 0) =
      (codeg K p q:ℝ)^2 := by
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,codeg,pow_two]
  calc
    _ ≤ (∑ p : V, ∑ q : V, (codeg K p q:ℝ)^2)*c := by
      simpa only [Fintype.sum_prod_type,← sum_mul,he,middleBad,c] using hsum
    _ ≤ ((Fintype.card V:ℝ)*M^3)*c := mul_le_mul_of_nonneg_right (codeg_second_moment K M hM hdeg) hc
    _ = _ := by dsimp [c]; ring

/-- Absolute bound on physical bad eight-sets, before any light-clique test.
This is stronger than the written safe slot-pair bound; removal also counts
unordered eight-sets, so no relative-homomorphism inference is involved. -/
theorem allBad_expect (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (h9 : SquareCore.LocalNine K B)
    (U M m : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M) (hm : 0 < m)
    (hcap : SingleWeak.OffBMesocap K (B.edgeFinset:Set (Sym2 V)) U)
    (hmin : ∀ p, 0 < K.degree p → m ≤ K.degree p) (hdeg : ∀ v, (K.degree v:ℝ) ≤ M) :
    (sampleLaw T K B).expect (fun w => ((allBad T K B role w).card:ℝ)) ≤
      (Fintype.card V:ℝ)*M^3*(Fintype.card V:ℝ)^5 + U*M^3*(Fintype.card V:ℝ)^6 +
        6400*M^5*(Fintype.card V:ℝ)^6/m^2 + M^3*(Fintype.card V:ℝ)^7/m^2 := by
  have hcard (w : Sample V) : ((allBad T K B role w).card:ℝ) ≤
      ((SingleWeak.outerBad K).card:ℝ)+((sameBad T K B role w).card:ℝ)+
        ((differentBad T K B role w).card:ℝ)+((middleBad K w).card:ℝ) := by
    have h1 := card_union_le (SingleWeak.outerBad K) (sameBad T K B role w)
    have h2 := card_union_le (SingleWeak.outerBad K ∪ sameBad T K B role w) (differentBad T K B role w)
    have h3 := card_union_le (SingleWeak.outerBad K ∪ sameBad T K B role w ∪ differentBad T K B role w) (middleBad K w)
    exact_mod_cast (show (allBad T K B role w).card ≤ (SingleWeak.outerBad K).card+(sameBad T K B role w).card+
      (differentBad T K B role w).card+(middleBad K w).card by dsimp [allBad]; omega)
  have he := (sampleLaw T K B).expect_mono hcard
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const] at he
  exact he.trans (add_le_add (add_le_add (add_le_add (SingleWeak.outerBad_card K hM hdeg)
    (sameBad_expect T K B hTK role U M hU hM hcap hdeg)) (differentBad_expect T K B hTK role h9 M m hM hm hmin hdeg))
      (middleBad_expect T K B M m hM hm hmin hdeg))

end MixedCoverage
