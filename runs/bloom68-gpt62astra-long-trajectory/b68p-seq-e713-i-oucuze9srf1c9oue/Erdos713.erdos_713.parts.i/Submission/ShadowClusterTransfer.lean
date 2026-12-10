import Submission.ShadowClusterDiagonal
import Submission.ShadowClusterActual

/-! Lift six chart incidences through the trace rule, then put the diagonal
on the consensus line of its strong pair. A point omitted by that line would
miss more than `k/10` actual labels; either endpoint misses at most `k/100`.
The small fringe not on the strong representative is paid by triple fibres. -/
namespace Shadow713.Trace.Cluster
open Finset Function Pencil Quartet LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Quartet

def role : Fin 7 → Role := ![.inl (false,false), .inl (false,true), .inl (true,false), .inl (true,true),
  .inr .row, .inr .col, .inr .symb]

theorem role_inj : Injective role := by unfold Injective; decide

def axis : Fin 6 → Axis := ![.row,.row,.col,.col,.symb,.symb]
def lane : Fin 6 → Bool := ![false,true,false,true,false,true]

theorem row_layout : ∀ i j, match role (sideRows i j) with
    | Sum.inl z => slot (axis i) z = lane i
    | Sum.inr d => d = axis i := by intro i j; fin_cases i <;> fin_cases j <;> rfl

end Quartet

variable {P B : Type*} [Fintype P] [Fintype B] {T : Trace P B} {k : ℝ}
namespace Selection
variable (S : Selection T k)

def errors := S.pairsᶜ ∪ T.badPairs

theorem side_thick (hk : Large k) (i : S.L) (t : Fin 3 → P) (hon : ∀ j, S.inc (t j) i) :
    H ≤ T.mult (tripleSet t) := by
  have hn : (tripleSet t).card ≤ 3 := card_image_le.trans (by simp)
  have hs : ∑ x ∈ tripleSet t, S.missed i x ≤ (3:ℝ)*(k/10) := by
    calc _ ≤ ∑ _x ∈ tripleSet t, k/10 := by
           apply sum_le_sum; intro x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact (mem_filter.mp (hon j)).2
         _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; have := large_pos hk; gcongr; exact_mod_cast hn
  have hc := card_loss (S.U i) (T.pool (tripleSet t)); have hb := (S.pool_loss i (tripleSet t)).trans hs
  have he := mul_le_mul_of_nonneg_left hk (show 0 ≤ 1-eps-3/10 by norm_num [eps])
  have hH : (H:ℝ) ≤ (1-eps-3/10)*(10:ℝ)^60 := by norm_num [eps,H]
  have goal : (H:ℝ) ≤ (T.pool (tripleSet t)).card := hH.trans (he.trans (by linarith only [hc,hb,(S.cloud _ i.property).lo]))
  exact_mod_cast goal

theorem base_of_strong (hk : Large k) (h : T.AtScale k tiny) {u v w : P} (hp : (u,v) ∈ S.pairs)
    (hforce : (1-tiny)*k ≤ (T.mult {u,v,w} : ℝ)) : ∃ i : S.L, S.actual u i ∧ S.actual v i ∧ S.inc w i := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp; obtain ⟨hu,hv,hn⟩ := mem_offDiag.mp hp
  refine ⟨⟨i,hi⟩,hu,hv,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  let D := T.pool {u,v}; let U := S.U i
  have hm := Repeat.misses_le T h hn (inter_subset_right : U ∩ D ⊆ T.pool {u,v}) hforce
  have he := S.pool_loss i {u,v}
  rw [sum_insert (by simpa using hn : u ∉ ({v} : Finset P)),sum_singleton] at he
  have hs : U.filter (fun c ↦ w ∉ T.block c) ⊆ (U \ D) ∪ Repeat.misses T (U ∩ D) w := by
    intro c hc; obtain ⟨hc,hw⟩ := mem_filter.mp hc; by_cases hd : c ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hc,hd⟩,hw⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hc,hd⟩)
  have hc : S.missed i w ≤ ((U \ D).card : ℝ) + (Repeat.misses T (U ∩ D) w).card := by
    unfold missed; exact_mod_cast (card_le_card hs).trans (card_union_le ..)
  have H := mul_le_mul_of_nonneg_right (show 1/100+1/100+2*tiny ≤ (1/10:ℝ) by norm_num [tiny,eps]) (large_pos hk).le
  change ((U \ D).card : ℝ) ≤ _ at he
  linarith only [hc,he,hm,(mem_filter.mp hu).2,(mem_filter.mp hv).2,H]

theorem close (hk : Large k) (h : T.AtScale k tiny) (q : Corner → P) (w : Open S.actual q)
    (clean : ∀ a b, a ≠ b → (pt w a,pt w b) ∉ S.errors)
    (goodDiag : diagonals w ∉ S.triples) : Nonempty (Diagram S.actual q) := by
  let p := pt w ∘ role
  have hp {i j : Fin 7} (hne : i ≠ j) : (p i,p j) ∈ S.pairs ∧ (p i,p j) ∉ T.badPairs := by
    have he := clean _ _ (fun eq ↦ hne (role_inj eq)); simpa [errors,not_or,p] using he
  have inj : Injective p := by
    intro i j he; by_contra hn; obtain ⟨a,_,ha⟩ := mem_biUnion.mp (hp hn).1; exact (mem_offDiag.mp ha).2.2 he
  have adm : T.admissible p := ⟨inj,fun i j hne hb ↦ (hp hne).2 (mem_filter.mpr ⟨mem_univ _,fun eq ↦ hne (inj eq),hb⟩)⟩
  have thick (i : Fin 6) : H ≤ T.mult (tripleSet (p ∘ sideRows i)) := by
    apply S.side_thick hk (w.side (axis i) (lane i)); intro j
    apply S.actual_inc hk
    change S.actual (pt w (role (sideRows i j))) _
    have hh := row_layout i j
    cases he : role (sideRows i j) with
    | inl z => rw [he] at hh; simpa only [pt,Sum.elim_inl,hh] using w.cornerOn z (axis i)
    | inr d => rw [he] at hh; change d = axis i at hh; subst d; exact w.anchorOn _ _
  obtain ⟨i,hu,hv,hw⟩ := S.base_of_strong hk h (hp (by decide : (4:Fin 7) ≠ 5)).1 (h.closure p adm thick)
  have hw' : S.actual (w.anchor .symb) i := by
    by_contra hn
    exact goodDiag (mem_biUnion.mpr ⟨(i:B),i.property,mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,mem_sdiff.mpr ⟨hw,hn⟩⟩⟩⟩)
  exact ⟨⟨i,w.anchor,w.side,fun d ↦ by cases d; exact hu; exact hv; exact hw',w.anchorOn,w.cornerOn⟩⟩

end Selection
end
end Shadow713.Trace.Cluster
