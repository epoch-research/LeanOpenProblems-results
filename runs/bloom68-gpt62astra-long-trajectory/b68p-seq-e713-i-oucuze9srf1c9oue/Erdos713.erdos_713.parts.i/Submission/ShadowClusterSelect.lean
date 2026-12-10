import Submission.ShadowClusterCloud

/-! Disjoint large pools centered on actual representative blocks. The auxiliary
consensus line keeps a point if at most `k/10` labels of the pool miss it.
The final strong part stays on the actual representative and uses `k/100`
instead. Closure on a strong pair puts the third point in its consensus
line. Later `ShadowClusterDiagonal` bounds the cost of the small difference. -/
namespace Shadow713.Trace.Cluster
open Finset Function LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P B : Type*} [Fintype P] [Fintype B] {T : Trace P B} {k : ℝ}

structure Selection (T : Trace P B) (k : ℝ) where
  seeds : Finset B
  U : B → Finset B
  goodSeed : seeds ⊆ good T k
  cloud : ∀ i ∈ seeds, Cloud T k i (U i)
  disjoint : (seeds : Set B).PairwiseDisjoint U
  cover : ∀ b ∈ good T k, ∃ i ∈ seeds, (((T.block b) \ T.block i).card : ℝ) ≤ 4*eps*k

theorem select (hk : Large k) (h : T.AtScale k tiny) : Nonempty (Selection T k) := by
  choose U hU using show ∀ b : B, ∃ u, b ∈ good T k → Cloud T k b u from fun b ↦ by
    by_cases hb : b ∈ good T k
    · obtain ⟨u,hu⟩ := good_cloud hk h hb; exact ⟨u,fun _ ↦ hu⟩
    · exact ⟨∅,fun hh ↦ (hb hh).elim⟩
  have kp := large_pos hk
  obtain ⟨s,hsg,hdis,hcov⟩ := pack_clouds (good T k) U (fun b hb ↦ card_pos.mp (by
    exact_mod_cast (lt_of_lt_of_le (mul_pos (by norm_num [eps]) kp) (hU b hb).lo : (0:ℝ) < _)))
  refine ⟨⟨s,U,hsg,fun i hi ↦ hU i (hsg hi),hdis,?_⟩⟩
  intro b hb; obtain ⟨i,hi,c,hc,hci⟩ := hcov b hb; refine ⟨i,hi,?_⟩
  have h₁ := (hU b hb).near c hc; have h₂ := (hU i (hsg hi)).near c hci
  have h₃ := card_diff_reverse (T.block i) (T.block c)
  have h₄ := card_diff_triangle (T.block b) (T.block c) (T.block i)
  have hs := (mem_filter.mp (hsg hi)).2.1
  have he := mul_le_mul_of_nonneg_right (show tiny ≤ eps by norm_num [eps,tiny]) kp.le
  linarith only [h₁,h₂,h₃,h₄,hs,h.block_cap c,he]

namespace Selection
variable (S : Selection T k)

abbrev L := ↥S.seeds

def missed (i : B) (x : P) : ℝ := ((S.U i).filter fun c ↦ x ∉ T.block c).card

def strong (i : B) := (T.block i).filter fun x ↦ S.missed i x ≤ k/100

def line (i : B) : Finset P := univ.filter fun x ↦ S.missed i x ≤ k/10

def inc (x : P) (i : S.L) := x ∈ S.line i

def pairs := S.seeds.biUnion fun i ↦ (S.strong i).offDiag

theorem strong_sub (hk : Large k) (i : B) : S.strong i ⊆ S.line i := by
  intro x hx; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (by linarith only [large_pos hk])⟩

theorem lines_hi (hk : Large k) (h : T.AtScale k tiny) :
    (Fintype.card S.L : ℝ) ≤ (1+3*eps)*k^2 := by
  rw [Fintype.card_coe]; have kp := large_pos hk
  apply le_of_mul_le_mul_right (a := (1-eps)*k) _ (mul_pos (by norm_num [eps]) kp)
  calc _ = ∑ _i ∈ S.seeds, (1-eps)*k := by simp
       _ ≤ ∑ i ∈ S.seeds, ((S.U i).card : ℝ) := sum_le_sum fun i hi ↦ (S.cloud i hi).lo
       _ ≤ (Fintype.card B : ℝ) := by exact_mod_cast ((card_biUnion S.disjoint).symm.trans_le (card_le_univ _))
       _ ≤ _ := h.labels_hi.trans (calc _ ≤ ((1+3*eps)*(1-eps))*k^3 := mul_le_mul_of_nonneg_right (by norm_num [tiny,eps]) (pow_nonneg kp.le 3)
                                        _ = _ := by ring)

theorem strong_loss (hk : Large k) {i : B} (hi : i ∈ S.seeds) :
    (((T.block i) \ S.strong i).card : ℝ) ≤ 200*eps*k := by
  have kp := large_pos hk; have ep := eps_pos; have H := S.cloud i hi
  have eqs : T.block i \ S.strong i = (T.block i).filter fun x ↦ k/100 < S.missed i x := by ext; simp [strong]; tauto
  apply le_of_mul_le_mul_right (a := k/100) _ (by positivity)
  rw [eqs]; refine (filter_markov (T.block i) (S.missed i) _ fun x _ ↦ Nat.cast_nonneg _).trans ?_
  calc _ = ∑ c ∈ S.U i, (((T.block i).filter fun x ↦ x ∉ T.block c).card : ℝ) := by
         simp only [missed,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]; rw [sum_comm]
       _ ≤ _ := ?_
  have eqc (c : B) : (T.block i).filter (fun x ↦ x ∉ T.block c) = T.block i \ T.block c := by ext; simp
  simp_rw [eqc]; calc
    _ ≤ ∑ _c ∈ S.U i, eps*k := sum_le_sum H.near
    _ ≤ (2*k)*(eps*k) := by simp only [sum_const,nsmul_eq_mul]; gcongr; exact H.hi.trans (mul_le_mul_of_nonneg_right (by norm_num [tiny,eps]) kp.le)
    _ = _ := by ring

theorem line_hi (hk : Large k) (h : T.AtScale k tiny) {i : B} (hi : i ∈ S.seeds) :
    ((S.line i).card : ℝ) ≤ (1+13*eps)*k := by
  have kp := large_pos hk; have ep := eps_pos; have H := S.cloud i hi
  let E := S.line i \ T.block i
  have hc (c : B) (hc : c ∈ S.U i) : (((T.block c) \ T.block i).card : ℝ) ≤ 3*eps*k := by
    have hh := card_diff_reverse (T.block i) (T.block c)
    have he := mul_le_mul_of_nonneg_right (show tiny ≤ eps by norm_num [tiny,eps]) kp.le
    linarith only [hh,H.near _ hc,h.block_cap c,(mem_filter.mp (S.goodSeed hi)).2.1,he]
  have hl (x : P) (hx : x ∈ E) : k/2 ≤ ((S.U i).filter fun c ↦ x ∈ T.block c).card := by
    have hm := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have eq := card_filter_add_card_filter_not (s := S.U i) (p := fun c ↦ x ∈ T.block c)
    have he : (((S.U i).filter fun c ↦ x ∈ T.block c).card : ℝ) + S.missed i x = (S.U i).card := by unfold missed; exact_mod_cast eq
    have hh := mul_le_mul_of_nonneg_right (show (1/2:ℝ)+1/10 ≤ 1-eps by norm_num [eps]) kp.le
    linarith only [he,H.lo,hm,hh]
  have he : (E.card : ℝ) ≤ 12*eps*k := by
    apply le_of_mul_le_mul_right (a := k/2) _ (by positivity)
    calc _ = ∑ _x ∈ E, k/2 := by simp
         _ ≤ _ := sum_le_sum hl
         _ = ∑ c ∈ S.U i, ((E.filter fun x ↦ x ∈ T.block c).card : ℝ) := by
           simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]; rw [sum_comm]
         _ ≤ ∑ _c ∈ S.U i, 3*eps*k := by
           apply sum_le_sum; intro c hc'; refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hc c hc')
           intro x hx; obtain ⟨hx,hc⟩ := mem_filter.mp hx; exact mem_sdiff.mpr ⟨hc,(mem_sdiff.mp hx).2⟩
         _ ≤ (2*k)*(3*eps*k) := by simp only [sum_const,nsmul_eq_mul]; gcongr; exact H.hi.trans (mul_le_mul_of_nonneg_right (by norm_num [tiny,eps]) kp.le)
         _ = _ := by ring
  have hh := card_loss (S.line i) (T.block i)
  have hh' := mul_le_mul_of_nonneg_right (show tiny ≤ eps by norm_num [tiny,eps]) kp.le
  change (((S.line i) \ T.block i).card : ℝ) ≤ _ at he
  linarith only [hh,hh',he,h.block_cap i]

theorem line_lo (hk : Large k) {i : B} (hi : i ∈ S.seeds) :
    (1-201*eps)*k ≤ (S.line i).card := by
  have hh := card_loss (T.block i) (S.strong i)
  have he : ((S.strong i).card : ℝ) ≤ (S.line i).card := Nat.cast_le.mpr (card_le_card (S.strong_sub hk i))
  linarith only [hh,he,S.strong_loss hk hi,(mem_filter.mp (S.goodSeed hi)).2.1]

/-- Near-total coverage by strong ordered pairs, using load on *all* good
blocks. This avoids any assumption that disjoint centers form a design. -/
theorem pairs_lo (hk : Large k) (h : T.AtScale k tiny) (hr : T.Repeated k tiny) :
    (1-500*eps)*k^4 ≤ S.pairs.card := by
  have kp := large_pos hk
  have hh (b) (hb : b ∈ good T k) : (1-420*eps)*k^2 ≤
      ((S.pairs.filter fun a ↦ b ∈ T.pool {a.1,a.2}).card : ℝ) := by
    obtain ⟨i,hi,hd⟩ := S.cover b hb
    let A := T.block b ∩ S.strong i
    have ha : (1-205*eps)*k ≤ A.card := by
      dsimp only [A]; rw [inter_real]
      have he := card_diff_triangle (T.block b) (T.block i) (S.strong i)
      linarith only [he,hd,S.strong_loss hk hi,(mem_filter.mp hb).2.1]
    refine (offDiag_lower A hk (by norm_num [eps]) ha ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (block_two hk h b)) (by norm_num [eps])).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro a ha; obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ha
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,mem_offDiag.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2,hn⟩⟩,?_⟩
    exact Repeat.mem_pool.mpr (insert_subset (mem_inter.mp hx).1 (singleton_subset_iff.mpr (mem_inter.mp hy).1))
  have count : ((1-3*eps)*k^3)*((1-420*eps)*k^2) ≤ (S.pairs.card : ℝ)*((1+tiny)*k) := by
    calc _ ≤ ((good T k).card : ℝ)*((1-420*eps)*k^2) := mul_le_mul_of_nonneg_right (good_count hk h hr) (mul_nonneg (by norm_num [eps]) (sq_nonneg k))
         _ = ∑ _b ∈ good T k, (1-420*eps)*k^2 := by simp
         _ ≤ _ := sum_le_sum hh
         _ = ∑ a ∈ S.pairs, (((good T k).filter fun b ↦ b ∈ T.pool {a.1,a.2}).card : ℝ) := by
           simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]; rw [sum_comm]
         _ ≤ ∑ _a ∈ S.pairs, (1+tiny)*k := by
           apply sum_le_sum; intro a ha
           obtain ⟨i,hi,hp⟩ := mem_biUnion.mp ha
           exact (Nat.cast_le.mpr (card_le_card (fun c h ↦ (mem_filter.mp h).2))).trans (h.pair_cap _ _ (mem_offDiag.mp hp).2.2)
         _ = _ := by simp
  apply le_of_mul_le_mul_right (a := (1+tiny)*k) _ (by have := tiny_pos; positivity)
  refine le_trans ?_ count
  calc _ = ((1-500*eps)*(1+tiny))*k^5 := by ring
       _ ≤ ((1-3*eps)*(1-420*eps))*k^5 := mul_le_mul_of_nonneg_right (by norm_num [eps,tiny]) (pow_nonneg kp.le 5)
       _ = _ := by ring

end Selection
end
end Shadow713.Trace.Cluster
