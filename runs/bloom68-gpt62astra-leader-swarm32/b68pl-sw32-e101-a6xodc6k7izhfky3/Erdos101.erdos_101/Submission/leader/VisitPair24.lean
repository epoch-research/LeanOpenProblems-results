import Submission.MotionCommon24
/-! # Fixed-pair dichotomy on internal visit masks -/
noncomputable section
namespace Erdos101.VisitPair24
open Filter Finset MotionCommon24
open scoped Classical
variable {I X N : Type*} {U : Ultrafilter I}
variable {A E : I → Type*} {R : Fin 3 → I → Type*}

private theorem color_fiber {J S : Type*} [Fintype S] [Nonempty S] (F : Finset J) (c : J → S) :
    ∃ a : S, F.card ≤ Fintype.card S * (F.filter (fun e => c e = a)).card := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => (F.filter fun e => c e = a).card) univ_nonempty
  use a
  calc
    F.card = ∑ s : S, (F.filter fun e => c e = s).card := card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ ∑ _s : S, (F.filter fun e => c e = a).card := sum_le_sum fun s hs => ha s hs
    _ = _ := by simp


theorem branch (F : ∀ i, Finset (E i)) (V : Fin 3 → ∀ i, E i → Prop) :
    ∃ u v : Fin 3, u≠v ∧ ∃ t : Bool, ∃ G : ∀ i, Finset (E i),
      (∀ᶠ i in U, G i ⊆ F i ∧ (F i).card ≤ 8*(G i).card ∧
        ∀ e ∈ G i, (V u i e ↔ t=true) ∧ (V v i e ↔ t=true)) := by
  let c := fun (i : I) (e : E i) (a : Fin 3) => decide (V a i e)
  let T := fun (i : I) (t : Fin 3 → Bool) => (F i).filter fun e => c i e=t
  have h : ∀ᶠ i in U, ∃ t : Fin 3 → Bool, (F i).card ≤ 8*(T i t).card := by
    refine .of_forall fun i => ?_
    obtain ⟨t,ht⟩ := color_fiber (F i) (c i)
    refine ⟨t,?_⟩
    simpa only [show Fintype.card (Fin 3 → Bool) = 8 by decide] using ht.trans_eq (congrArg (fun G : Finset (E i) => Fintype.card (Fin 3 → Bool)*G.card) (show _ = T i t by ext x; simp [T]))
  obtain ⟨t,ht⟩ := Ultrafilter.eventually_exists_iff.mp h
  obtain ⟨u,v,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt t (by decide)
  refine ⟨u,v,hn,t u,fun i => T i t,ht.mono (fun i hi => ⟨filter_subset ..,hi,?_⟩)⟩
  intro e he'
  have hT := (mem_filter.mp he').2
  have hu := congrFun hT u; have hv := congrFun hT v
  simp only [c] at hu hv
  simp [← he, ← hu] at hv ⊢
  exact hv

/-- The visiting branch shrinks to ONE common external implicit curve. In the
other branch all legal edge sequences give TWO missed centers. Both branches
return a bona fide positive-density sequence of finite subtemplates; neither
spatially external classifiers nor a sum of external exception counts appears
on the right-hand side. -/
theorem dichotomy [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ s i, Nonempty (R s i)]
    (H : Pts U A X) (Z : N → Set X) (C : ∀ s : Fin 3, Mask H Z (R s))
    {D K : ℕ} (hK : 0 < K) (hD : Overlap Z D) (n : I → ℕ)
    (F : ∀ i, Finset (E i)) (a : ∀ i, E i → A i) (b : ∀ s i, E i → R s i)
    (hn : ∀ᶠ i in U, D*(4*(8*K))^2 < n i) (hd : ∀ᶠ i in U, n i^2 ≤ K*(F i).card)
    (hA : ∀ᶠ i in U, Fintype.card (A i) ≤ n i)
    (hR : ∀ᶠ i in U, ∀ s, ((F i).image (b s i)).card ≤ n i)
    (hI : ∀ᶠ i in U, ∀ s, ((F i):Set _).InjOn (fun e => (a i e,b s i e))) :
    ∃ u v : Fin 3, u≠v ∧ ∃ G : ∀ i, Finset (E i),
      (∀ᶠ i in U, G i ⊆ F i ∧ n i^2 ≤ (16*(8*K)^2)*(G i).card) ∧
        ((∀ e : ∀ i, E i, (∀ᶠ i in U, e i ∈ G i) →
          H.p (fun i => a i (e i)) ∉ Z ((C u).c (fun i => b u i (e i))) ∧
          H.p (fun i => a i (e i)) ∉ Z ((C v).c (fun i => b v i (e i)))) ∨
         (∃ w : ∀ i, R u i, ∀ e : ∀ i, E i, (∀ᶠ i in U, e i ∈ G i) →
          H.p (fun i => a i (e i)) ∈ Z ((C u).c w) ∧
          (C u).c (fun i => b u i (e i)) = (C u).c w ∧ (C v).c (fun i => b v i (e i)) = (C u).c w)) := by
  let V (s : Fin 3) (i : I) (e : E i) := a i e ∈ (C s).visit i (b s i e)
  obtain ⟨u,v,hnv,t,T,hT⟩ := branch (U := U) F V
  refine ⟨u,v,hnv,?_⟩
  have hsize : ∀ᶠ i in U, n i ^2 ≤ (8*K)*(T i).card := (hd.and hT).mono fun i ⟨hi,ht⟩ =>
    (hi.trans (Nat.mul_le_mul_left K ht.2.1)).trans_eq (by ring)
  cases t with
  | false =>
    refine ⟨T, (hT.and hsize).mono (fun i ⟨hh,hi⟩ => ⟨hh.1,hi.trans (Nat.mul_le_mul_right _ ?_)⟩),Or.inl ?_⟩
    · nlinarith
    intro e he
    have Hs := (hT.and he).mono fun i ⟨hi,hi'⟩ => hi.2.2 (e i) hi'
    simp only [Bool.false_eq_true,iff_false] at Hs
    exact ⟨((C u).test ..).not.mpr (Ultrafilter.eventually_not.mp (Hs.mono fun _ => And.left)),
      ((C v).test ..).not.mpr (Ultrafilter.eventually_not.mp (Hs.mono fun _ => And.right))⟩
  | true =>
    have hN : ∀ᶠ i in U, Fintype.card (A i) ≤ n i ∧ ((T i).image (b u i)).card ≤ n i ∧ ((T i).image (b v i)).card ≤ n i := by
      filter_upwards [hT,hA,hR] with i hi ha hr
      exact ⟨ha,(card_le_card <| image_mono (b u i) hi.1).trans (hr u),(card_le_card <| image_mono (b v i) hi.1).trans (hr v)⟩
    have hI' : ∀ᶠ i in U, ((T i):Set _).InjOn (fun e => (a i e,b u i e)) ∧ ((T i): Set _).InjOn (fun e => (a i e,b v i e)) :=
      (hI.and hT).mono fun _ ⟨hi,ht⟩ => ⟨(hi u).mono ht.1,(hi v).mono ht.1⟩
    have hv : ∀ᶠ i in U, ∀ e ∈ T i, V u i e ∧ V v i e :=
      hT.mono fun _ ht e he => ⟨(ht.2.2 e he).1.mpr rfl,(ht.2.2 e he).2.mpr rfl⟩
    obtain ⟨w,G,hG,hE⟩ := limit_common (C u) (C v) (K := 8*K) (by positivity) hD n T a (b u) (b v)
      hn hsize hN hI' hv
    exact ⟨G,(hG.and hT).mono (fun _ ⟨hg,ht⟩ => ⟨fun _ h => ht.1 (hg.1 h),hg.2⟩),Or.inr ⟨w,hE⟩⟩
end Erdos101.VisitPair24
