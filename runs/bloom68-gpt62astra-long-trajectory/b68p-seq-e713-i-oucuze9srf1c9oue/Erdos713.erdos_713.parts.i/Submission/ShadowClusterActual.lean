import Submission.ShadowClusterLinear

/-! The final chart uses only the strong part of each **actual** representative
block. The larger high-frequency line is kept for a provisional conclusion
of the trace rule, not as an incidence of the final Fano diagram. -/
namespace Shadow713.Trace.Cluster.Selection
open Finset Function Pencil
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P B : Type*} [Fintype P] [Fintype B] {T : Trace P B} {k : ℝ} (S : Selection T k)

def actual (x : P) (i : S.L) := x ∈ S.strong i

theorem actual_on {x : P} {i : S.L} (hx : S.actual x i) : x ∈ T.block (i : B) := (mem_filter.mp hx).1

theorem actual_inc (hk : Large k) {x : P} {i : S.L} : S.actual x i → S.inc x i := fun hx ↦ S.strong_sub hk i hx

theorem actual_linear (hk : Large k) (h : T.AtScale k tiny) : LinearChart S.actual :=
  fun hn hx hy hx' hy' ↦ S.linear hk h hn (S.actual_inc hk hx) (S.actual_inc hk hy) (S.actual_inc hk hx') (S.actual_inc hk hy')

theorem actual_covered : S.pairs ⊆ covered S.actual := by
  intro a ha; obtain ⟨i,hi,hp⟩ := mem_biUnion.mp ha; obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
  exact mem_covered.mpr ⟨hn,⟨i,hi⟩,hx,hy⟩

theorem actual_point_cap (hk : Large k) (h : T.AtScale k tiny) (p : P) :
    (degree S.actual p : ℝ) ≤ (1+300*eps)*k := by
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (S.point_cap hk h p)
  exact fun l hl ↦ mem_neigh.mpr (S.actual_inc hk (mem_neigh.mp hl))

theorem actual_line_cap (h : T.AtScale k tiny) (i : S.L) :
    (degree (dual S.actual) i : ℝ) ≤ (1+tiny)*k := by
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (h.block_cap (i : B))
  exact fun x hx ↦ S.actual_on ((mem_neigh (I := dual S.actual)).mp hx)

/-- Enough actual representative labels are selected: their strong parts
cover almost all ordered pairs, while none can cover more than the square
of the original block cap. -/
theorem lines_lo (hk : Large k) (h : T.AtScale k tiny) (hr : T.Repeated k tiny) :
    (1-510*eps)*k^2 ≤ S.seeds.card := by
  have kp := large_pos hk; have tp := tiny_pos
  have bound (i : B) : ((S.strong i).offDiag.card : ℝ) ≤ ((1+tiny)*k)^2 := by
    rw [offDiag_real]; refine (sub_le_self _ (Nat.cast_nonneg _)).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2)
    exact (Nat.cast_le.mpr (card_filter_le ..)).trans (h.block_cap i)
  apply le_of_mul_le_mul_right (a := ((1+tiny)*k)^2) _ (by positivity)
  calc _ = ((1-510*eps)*(1+tiny)^2)*k^4 := by ring
       _ ≤ (1-500*eps)*k^4 := mul_le_mul_of_nonneg_right (by norm_num [eps,tiny]) (pow_nonneg kp.le 4)
       _ ≤ _ := S.pairs_lo hk h hr
       _ ≤ ∑ i ∈ S.seeds, ((S.strong i).offDiag.card : ℝ) := by exact_mod_cast card_biUnion_le
       _ ≤ ∑ _i ∈ S.seeds, ((1+tiny)*k)^2 := sum_le_sum fun i _ ↦ bound i
       _ = _ := by simp

/-- The disjoint clouds really partition almost all original labels. Each
representative is a member of its own cloud (`Cloud.member`). -/
theorem labels_retained (hk : Large k) (h : T.AtScale k tiny) (hr : T.Repeated k tiny) :
    (1-520*eps)*k^3 ≤ (S.seeds.biUnion S.U).card := by
  have kp := large_pos hk
  calc _ ≤ ((1-510*eps)*(1-eps))*k^3 := mul_le_mul_of_nonneg_right (by norm_num [eps]) (pow_nonneg kp.le 3)
       _ = ((1-510*eps)*k^2)*((1-eps)*k) := by ring
       _ ≤ (S.seeds.card : ℝ)*((1-eps)*k) := mul_le_mul_of_nonneg_right (S.lines_lo hk h hr) (mul_nonneg (by norm_num [eps]) kp.le)
       _ = ∑ _i ∈ S.seeds, (1-eps)*k := by simp
       _ ≤ ∑ i ∈ S.seeds, ((S.U i).card : ℝ) := sum_le_sum fun i hi ↦ (S.cloud i hi).lo
       _ = _ := by exact_mod_cast (card_biUnion S.disjoint).symm

def fringe (i : B) := S.line i \ S.strong i

def triples := S.seeds.biUnion fun i ↦ S.strong i ×ˢ (S.strong i ×ˢ S.fringe i)

theorem fringe_hi (hk : Large k) (h : T.AtScale k tiny) {i : B} (hi : i ∈ S.seeds) :
    ((S.fringe i).card : ℝ) ≤ 214*eps*k := by
  have hcard := card_sdiff_add_card_eq_card (S.strong_sub hk i)
  have eq : ((S.fringe i).card : ℝ) + (S.strong i).card = (S.line i).card := by exact_mod_cast hcard
  linarith only [eq,card_loss (T.block i) (S.strong i),S.strong_loss hk hi,S.line_hi hk h hi,(mem_filter.mp (S.goodSeed hi)).2.1]

/-- The diagonal-only defect has normalization `k⁵`: two strong points on
a single representative, one point of its larger line missing there. -/
theorem triples_hi (hk : Large k) (h : T.AtScale k tiny) : (S.triples.card : ℝ) ≤ 1712*eps*k^5 := by
  have kp := large_pos hk; have ep := eps_pos
  have hL : (S.seeds.card : ℝ) ≤ 2*k^2 := by
    rw [← Fintype.card_coe]; exact (S.lines_hi hk h).trans (mul_le_mul_of_nonneg_right (by norm_num [eps]) (sq_nonneg k))
  have hh (i : B) : ((S.strong i).card : ℝ) ≤ 2*k := (Nat.cast_le.mpr (card_filter_le ..)).trans (block_two hk h i)
  calc _ ≤ ∑ i ∈ S.seeds, ((S.strong i).card : ℝ)*((S.strong i).card*(S.fringe i).card) := by
         unfold triples; exact_mod_cast card_biUnion_le.trans_eq (by simp [card_product])
       _ ≤ ∑ _i ∈ S.seeds, (2*k)*((2*k)*(214*eps*k)) := by
         apply sum_le_sum; intro i hi; gcongr; exacts [hh i,hh i,S.fringe_hi hk h hi]
       _ ≤ (2*k^2)*((2*k)*((2*k)*(214*eps*k))) := by rw [sum_const,nsmul_eq_mul]; gcongr
       _ = _ := by ring

end
end Shadow713.Trace.Cluster.Selection
