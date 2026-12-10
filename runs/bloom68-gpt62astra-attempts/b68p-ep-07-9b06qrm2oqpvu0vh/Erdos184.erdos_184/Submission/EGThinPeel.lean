import Submission.EGThinLift
import Submission.EGThinPort

/-! # Extract charged, edge-disjoint mixed cycles until a small vertex cover remains -/
set_option maxHeartbeats 1200000
namespace EG.Thin
open Finset
variable {V : Type*} [DecidableEq V]

noncomputable def cash (S : Finset V) (h : V → ℕ) (F : Edges V) : ℝ := ∑ v ∈ S, ((nbr F S v).card:ℝ) / h v

theorem cash_nn (S : Finset V) (h : V → ℕ) (F : Edges V) : 0 ≤ cash S h F := sum_nonneg fun _ _ ↦ by positivity

private theorem nbr_sum {F X : Edges V} (hs : X ⊆ F) (S : Finset V) (v : V) :
    (nbr (F\X) S v).card + (nbr X S v).card = (nbr F S v).card := by
  rw [nbr_sub,card_sdiff_add_card_eq_card (nbr_mono hs Subset.rfl v)]

theorem cash_sum {F X : Edges V} (hs : X ⊆ F) (S : Finset V) (h : V → ℕ) : cash S h (F\X) + cash S h X = cash S h F := by
  unfold cash; rw [←sum_add_distrib]; apply sum_congr rfl; intro v _
  rw [←add_div,←Nat.cast_add, nbr_sum hs]

private theorem pay {F X : Edges V} {S : Finset V} (hF : On F S) {P C : Finset (V×V)}
    (hP : Matching P F) (hCP : C ⊆ P) (used : ∀ p ∈ C, s(p.1,p.2) ∈ X) (h : V → ℕ) :
    (∑ p ∈ C, ((min (h p.1) (h p.2):ℕ):ℝ)⁻¹) ≤ cash S h X := by
  classical
  let bit := fun p : V×V ↦ decide (h p.2 < h p.1)
  let tag := fun p ↦ endpoint p (bit p)
  have heq (p : V×V) : h (tag p) = min (h p.1) (h p.2) := by
    by_cases hh : h p.2 < h p.1
    · simp [tag,bit,endpoint,hh,min_eq_right hh.le]
    · simp [tag,bit,endpoint,hh,min_eq_left (le_of_not_gt hh)]
  have hne (p : V×V) (hp : p ∈ C) : (nbr X S (tag p)).Nonempty := by
    obtain ⟨hx,hy,_⟩ := hF _ _ (hP.1 p (hCP hp)); have he := used p hp
    cases hh : bit p
    · exact ⟨p.2,mem_nbr.mpr ⟨hy,by simpa [tag,hh,endpoint] using he⟩⟩
    · exact ⟨p.1,mem_nbr.mpr ⟨hx,by simpa [tag,hh,endpoint,Sym2.eq_swap] using he⟩⟩
  have htag : Set.InjOn tag C := fun p hp q hq he ↦ (hP.2 _ (hCP hp) _ (hCP hq) _ _ he).1
  have hsub : C.image tag ⊆ S := image_subset_iff.mpr (fun p hp ↦ marks_sub hP hF (end_mem (hCP hp) (bit p)))
  unfold cash
  calc
    _ ≤ ∑ p ∈ C, ((nbr X S (tag p)).card:ℝ)/h (tag p) := by
      apply sum_le_sum; intro p hp; rw [←heq p,inv_eq_one_div]
      apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast card_pos.mpr (hne p hp)
    _ = ∑ v ∈ C.image tag, ((nbr X S v).card:ℝ)/h v := (sum_image (f := fun v ↦ ((nbr X S v).card:ℝ)/h v) htag).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)

private theorem glue_peel {F J X Y R L : Edges V} {k : ℕ} (hXF : X ⊆ F) (hYJ : Y ⊆ J)
    (hr : R ⊆ F\X) (hj : L ⊆ J\Y) (dis : Disjoint F J) (pk : Pack (((F\X)\R)∪((J\Y)\L)) k) (pack : Pack (X∪Y) 1) :
    Pack ((F\R)∪(J\L)) (k+1) := by
  have ed : (((F\X)\R)∪((J\Y)\L))∪(X∪Y) = (F\R)∪(J\L) := by
    ext e; have hdis : e ∈ F → e ∉ J := fun h ↦ disjoint_left.mp dis h
    have h₁ := @hr e; have h₂ := @hj e; have h₃ := @hXF e; have h₄ := @hYJ e
    simp only [mem_sdiff,mem_union] at h₁ h₂ ⊢; tauto
  rw [←ed]; apply pk.join pack; rw [disjoint_left]; intro e he
  have hdis : e ∈ F → e ∉ J := fun h ↦ disjoint_left.mp dis h
  have h₃ := @hXF e; have h₄ := @hYJ e; simp only [mem_sdiff,mem_union] at he ⊢; tauto

/-- `h` is a fixed available-spoke guarantee. Reserving the extra *current* base
degree is an invariant strong enough to simplify all spoke-depletion accounting. -/
theorem peel (S B : Finset V) (F J : Edges V) (h : V → ℕ) (K t M : ℕ)
    (hK : 0<K) (hM : 0<M) (ht : 256 ≤ t) (hnum : 4*(8*t*(K*M)) ≤ 4^t)
    (hexp : ((K*M:ℕ):ℝ)^2 ≤ Real.exp ((t:ℝ)/8)) (hd : Disjoint S B) (hF : On F S) (hJ : Across J S B)
    (big : ∀ x y, s(x,y) ∈ F → 16*K*t ≤ min (h x) (h y))
    (spare : ∀ v ∈ S, h v + (nbr F S v).card ≤ (nbr J B v).card)
    (out : ∀ v ∈ S, (nbr J B v).card ≤ M) (back : ∀ b, (nbr J S b).card ≤ M) :
    ∃ R ⊆ F, ∃ J' ⊆ J, ∃ T ⊆ S, K*T.card ≤ 2*B.card ∧ (∀ x y, s(x,y) ∈ R → x ∈ T ∨ y ∈ T) ∧
      ∃ k : ℕ, Pack ((F\R)∪(J\J')) k ∧ (k:ℝ) ≤ 2048*K*(cash S h F - cash S h R) := by
  classical
  obtain ⟨P,hP,cover⟩ := maximal_matching F S hF
  by_cases large : B.card < K*P.card
  · let d := fun p : V×V ↦ min (h p.1) (h p.2)
    let U := fun p e ↦ nbr J B (endpoint p e)
    have endS (p : V×V) (hp : p ∈ P) (e : Bool) := marks_sub hP hF (end_mem hp e)
    have lists (p : V×V) (hp : p ∈ P) (e : Bool) : U p e ⊆ B ∧ d p ≤ (U p e).card ∧ (U p e).card ≤ M := by
      refine ⟨filter_subset ..,?_,out _ (endS p hp e)⟩
      have hs := spare _ (endS p hp e)
      have hm : d p ≤ h (endpoint p e) := by cases e <;> first | exact min_le_left .. | exact min_le_right ..
      exact hm.trans ((Nat.le_add_right ..).trans hs)
    obtain ⟨sgn,c,hc⟩ := weighted_port P B U d K t M hK hM ht large hnum hexp (fun p hp ↦ big _ _ (hP.1 _ hp)) lists
      (fun b ↦ (end_frequency hP hF b).trans (back b))
    have hne : c.paths ≠ [] := by intro he; rw [he] at hc; norm_num at hc
    obtain ⟨X,hXF,Y,hYJ,pack,hcons,used⟩ := lift_matching hP hF hd c hne
    have hp := pay hF hP (C:=c.paths.toFinset) (fun q hq ↦ c.paths_mem q (List.mem_toFinset.mp hq))
      (fun q hq ↦ used q (List.mem_toFinset.mp hq)) h
    have charge : 1 ≤ 2048*(K:ℝ)*cash S h X := hc.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    have hnon : X.Nonempty := by obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hne; exact ⟨_,used p hp⟩
    have shrink : (F\X).card < F.card := by have := card_sdiff_add_card_eq_card hXF; have := card_pos.mpr hnon; omega
    have dis : Disjoint F J := disjoint_left.mpr (by
      intro e; induction e using Sym2.inductionOn with | _ x y =>
        intro he hj; obtain ⟨hx,hy,_⟩ := hF _ _ he; rcases hJ _ _ hj with h'|h' <;> grind [disjoint_left.mp hd hx, disjoint_left.mp hd hy])
    obtain ⟨R,hr,J',hj,T,hT,hTn,cov,k,pk,hk⟩ := peel S B (F\X) (J\Y) h K t M hK hM ht hnum hexp hd
      (on_sub hF sdiff_subset) (fun x y he ↦ hJ x y (sdiff_subset he)) (fun x y he ↦ big x y (sdiff_subset he)) (by
      intro v hv; have := nbr_sum hXF S v; have := nbr_sum hYJ B v; have := hcons v hv; have := spare v hv; omega)
      (fun v hv ↦ (card_le_card (nbr_mono sdiff_subset Subset.rfl v)).trans (out v hv))
      (fun b ↦ (card_le_card (nbr_mono sdiff_subset Subset.rfl b)).trans (back b))
    refine ⟨R,hr.trans sdiff_subset,J',hj.trans sdiff_subset,T,hT,hTn,cov,k+1,?_,?_⟩
    · exact glue_peel hXF hYJ hr hj dis pk pack
    · push_cast; have := cash_sum hXF S h; nlinarith
  · refine ⟨F,Subset.rfl,J,Subset.rfl,marks P,marks_sub hP hF,?_,cover,0,by simpa using (Pack.empty (V:=V)),by simp⟩
    calc _ ≤ K*(2*P.card) := Nat.mul_le_mul_left K (marks_card P)
         _ = 2*(K*P.card) := by ring
         _ ≤ _ := Nat.mul_le_mul_left 2 (le_of_not_gt large)
termination_by F.card

end EG.Thin
