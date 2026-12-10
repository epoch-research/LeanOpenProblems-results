import Submission.EGThinPeel

/-! # Thinning one shore with a reserved supply of spokes -/
namespace EG.Thin
open Finset
variable {V : Type*} [DecidableEq V]

/-- The type of the bipartite input at the ambient vertex type. -/
abbrev BipBound (V : Type*) [DecidableEq V] := ∀ (E : Edges V) (A B : Finset V),
  Disjoint A B → Across E A B → Pack E (2*(A.card+B.card))

private theorem remove_low (H : Edges V) (S : Finset V) (hH : On H S) (r : ℕ) :
    ∃ F ⊆ H, (H\F).card ≤ r*S.card ∧ ∀ x y, s(x,y) ∈ F → r ≤ min (nbr H S x).card (nbr H S y).card := by
  let T := S.filter fun v ↦ r ≤ (nbr H S v).card
  let L := S\T
  let F := inside H T
  refine ⟨F,cross_sub ..,?_,fun x y he ↦ le_min (mem_filter.mp (mem_inside.mp he).2.1).2 (mem_filter.mp (mem_inside.mp he).2.2).2⟩
  have sub : H\F ⊆ L.biUnion (fun v ↦ cross H {v} S) := by
    apply edge_sub; intro x y he; obtain ⟨he,hnot⟩ := mem_sdiff.mp he
    obtain ⟨hx,hy,_⟩ := hH x y he
    by_cases hxT : x ∈ T
    · have hyT : y ∉ T := fun h ↦ hnot (mem_inside.mpr ⟨he,hxT,h⟩)
      exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,hyT⟩,mem_cross.mpr ⟨he,Or.inr ⟨mem_singleton_self _,hx⟩⟩⟩
    · exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxT⟩,mem_cross.mpr ⟨he,Or.inl ⟨mem_singleton_self _,hy⟩⟩⟩
  calc _ ≤ ∑ v ∈ L, (cross H {v} S).card := (card_le_card sub).trans card_biUnion_le
       _ ≤ ∑ _v ∈ L, r := sum_le_sum fun v hv ↦ by
         rw [star_card]; obtain ⟨hy,hn⟩ := mem_sdiff.mp hv; exact (lt_of_not_ge (fun h ↦ hn (mem_filter.mpr ⟨hy,h⟩))).le
       _ ≤ _ := by simp [mul_comm r]; exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

set_option maxHeartbeats 1000000 in
private theorem finish {H F J R L C : Edges V} {k a b : ℕ}
    (dis : Disjoint H J) (hf : F ⊆ H) (hr : R ⊆ F) (hl : L ⊆ J) (hc : C ⊆ R)
    (pk : Pack ((F\R)∪(J\L)) k) (pr : Pack (R\C) a) (pl : Pack L b) :
    Partial ((H∪J)\C) (k+a+b) (H\F).card := by
  have aux (e : Sym2 V) : (e ∈ H → e ∉ J) ∧ (e ∈ F → e ∈ H) ∧ (e ∈ R → e ∈ F) ∧
      (e ∈ L → e ∈ J) ∧ (e ∈ C → e ∈ R) := ⟨fun he ↦ disjoint_left.mp dis he,@hf e,@hr e,@hl e,@hc e⟩
  refine ⟨H\F,?_,le_rfl,?_⟩
  · intro e; have := aux e; simp only [mem_sdiff,mem_union]; tauto
  · have ed : ((((F\R)∪(J\L))∪(R\C))∪L) = ((H∪J)\C)\(H\F) := by
      ext e; have := aux e; simp only [mem_sdiff,mem_union]; tauto
    rw [← ed]; refine Pack.join ?_ pl ?_
    · apply pk.join pr; rw [disjoint_left]; intro e; have := aux e; simp only [mem_sdiff,mem_union]; tauto
    · rw [disjoint_left]; intro e; have := aux e; simp only [mem_sdiff,mem_union]; tauto

/-- Single-shore cleanup at logarithmic degree threshold. Besides the sparse error,
only a child on the matching marks remains. `J` is used solely as real spokes. -/
theorem shore (bip : BipBound V) (S B : Finset V) (H J : Edges V) (t M : ℕ)
    (hM : 0<M) (ht : 256 ≤ t) (hnum : 4*(8*t*(16*M)) ≤ 4^t)
    (hexp : ((16*M:ℕ):ℝ)^2 ≤ Real.exp ((t:ℝ)/8)) (hd : Disjoint S B) (hH : On H S) (hJ : Across J S B)
    (spare : ∀ v ∈ S, 2*(nbr H S v).card ≤ (nbr J B v).card)
    (out : ∀ v ∈ S, (nbr J B v).card ≤ M) (back : ∀ b, (nbr J S b).card ≤ M) :
    ∃ T ⊆ S, 16*T.card ≤ 2*B.card ∧ ∃ C ⊆ H, On C T ∧
      Partial ((H∪J)\C) (32772*S.card+2*B.card) (256*t*S.card) := by
  classical
  let h := fun v ↦ (nbr H S v).card
  obtain ⟨F,hF,hlow,big⟩ := remove_low H S hH (256*t)
  have deg (v : V) : (nbr F S v).card ≤ h v := card_le_card (nbr_mono hF Subset.rfl v)
  obtain ⟨R,hR,L,hL,T,hT,hTn,cov,k,pk,hk⟩ := peel S B F J h 16 t M (by decide) hM ht hnum hexp hd
    (on_sub hH hF) hJ big (by intro v hv; have := spare v hv; change 2*h v ≤ _ at this; have := deg v; omega) out back
  let C := inside R T
  have hC : C ⊆ R := cross_sub ..
  refine ⟨T,hT,hTn,C,hC.trans (hR.trans hF),on_inside (on_sub hH (hR.trans hF)) _,?_⟩
  have ac : Across (R\C) T (S\T) := by
    intro x y he; obtain ⟨he,hn⟩ := mem_sdiff.mp he; have hh := cov x y he
    obtain ⟨hx,hy,_⟩ := hH _ _ (hF (hR he)); simp only [C,mem_inside,he,true_and,not_and] at hn; simp only [mem_sdiff]; tauto
  have pr := bip (R\C) T (S\T) disjoint_sdiff ac
  have pl := bip L S B hd (fun x y he ↦ hJ _ _ (hL he))
  have dis : Disjoint H J := disjoint_left.mpr (by intro e; induction e using Sym2.inductionOn with | _ x y =>
    intro he hj; obtain ⟨hx,hy,_⟩ := hH _ _ he; have hx' := disjoint_left.mp hd hx; have hy' := disjoint_left.mp hd hy
    rcases hJ _ _ hj with hh|hh <;> tauto)
  apply (finish dis hF hR hL hC pk pr pl).mono _ hlow
  have cashle : cash S h F ≤ S.card := calc
    _ ≤ ∑ _v ∈ S, (1:ℝ) := sum_le_sum fun v _ ↦ by
      apply (div_le_div_of_nonneg_right (show ((nbr F S v).card:ℝ) ≤ h v by exact_mod_cast deg v) (by positivity)).trans (div_self_le_one _)
    _ = _ := by simp
  have hk' : k ≤ 32768*S.card := by
    have nn := cash_nn S h R; norm_num at hk; exact_mod_cast (show (k:ℝ) ≤ 32768*S.card by linarith)
  have := card_sdiff_add_card_eq_card hT; omega

end EG.Thin
