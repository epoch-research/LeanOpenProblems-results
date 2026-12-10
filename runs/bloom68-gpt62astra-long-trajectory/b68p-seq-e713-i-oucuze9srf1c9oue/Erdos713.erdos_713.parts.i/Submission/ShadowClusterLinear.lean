import Submission.ShadowClusterSelect

/-! Incidence estimates for an incomplete, exactly linear two-sorted chart.
Off-diagonal pairs are counted with their order throughout. -/
namespace Shadow713.Trace.Cluster
open Finset Function Pencil
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop}

def LinearChart (I : P → L → Prop) := ∀ {p q l m}, p ≠ q → I p l → I q l → I p m → I q m → l = m

omit [Fintype P] [Fintype L] in
theorem LinearChart.dual (h : LinearChart I) : LinearChart (dual I) := by
  intro l m x y hn hx hy hx' hy'; by_contra hxy; exact hn (h hxy hx hx' hy hy')

def covered (I : P → L → Prop) : Finset (P × P) := univ.biUnion fun l ↦ (neigh (dual I) l).offDiag

theorem mem_covered {p q : P} : (p,q) ∈ covered I ↔ p ≠ q ∧ ∃ l, I p l ∧ I q l := by
  simp only [covered,mem_biUnion,mem_univ,true_and,mem_offDiag,mem_neigh,dual]; tauto

theorem covered_sum (h : LinearChart I) : ((covered I).card : ℝ) =
    ∑ l, ((degree (dual I) l : ℝ)^2 - degree (dual I) l) := by
  have hd : (Set.univ : Set L).PairwiseDisjoint (fun l ↦ (neigh (dual I) l).offDiag) := by
    intro l _ m _ hn; apply disjoint_left.mpr; intro a ha hb
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp ha; obtain ⟨hx',hy',_⟩ := mem_offDiag.mp hb
    exact hn (h hne ((mem_neigh (I := dual I)).mp hx) ((mem_neigh (I := dual I)).mp hy) ((mem_neigh (I := dual I)).mp hx') ((mem_neigh (I := dual I)).mp hy'))
  unfold covered; rw [card_biUnion (by simpa using hd), Nat.cast_sum]; apply sum_congr rfl; intro l _; exact offDiag_real _

theorem degree_sum (I : P → L → Prop) : ∑ p, (degree I p : ℝ) = ∑ l, (degree (dual I) l : ℝ) :=
  sum_neighbors univ univ I

theorem missing_budget (h : LinearChart I) : badMass I ≤ (covered I)ᶜ.card := by
  have one {p q : P} {l : L} (hne : p ≠ q) (hp : I p l) (hq : I q l) : codeg I p q = 1 :=
    card_eq_one.mpr ⟨l,by ext m; rw [mem_common,mem_singleton]; exact ⟨fun ⟨a,b⟩ ↦ h hne a b hp hq,fun hh ↦ hh ▸ ⟨hp,hq⟩⟩⟩
  have separate (p q : P) : (if p ≠ q ∧ codeg I p q ≠ 1 then 1+codeg I p q else 0) ≤
      if (p,q) ∉ covered I then 1 else 0 := by
    by_cases hb : p ≠ q ∧ codeg I p q ≠ 1
    · rw [if_pos hb]; by_cases hm : (p,q) ∉ covered I
      · rw [if_pos hm]
        have hc : common I p q = ∅ := eq_empty_iff_forall_notMem.mpr fun l hl ↦ hm (mem_covered.mpr ⟨hb.1,l,mem_common.mp hl⟩)
        simp [codeg,hc]
      · obtain ⟨hn,l,hp,hq⟩ := mem_covered.mp (not_not.mp hm); exact (hb.2 (one hn hp hq)).elim
    · simp [hb]
  calc _ ≤ ∑ p, ∑ q, if (p,q) ∉ covered I then 1 else 0 := sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ separate p q
       _ = _ := by
         rw [← Fintype.sum_prod_type (fun a : P × P ↦ if a ∉ covered I then 1 else 0), ← card_filter]; congr 1; ext; simp

/-- Each other point belongs to at most one of the lines through `p`. -/
theorem pencil_capacity (h : LinearChart I) (p : P) :
    (∑ l ∈ neigh I p, ((degree (dual I) l : ℝ)-1)) ≤ Fintype.card P := by
  let u (l : L) := (neigh (dual I) l).erase p
  have hd : (neigh I p : Set L).PairwiseDisjoint u := by
    intro l hl m hm hne; apply disjoint_left.mpr; intro q hq hq'
    obtain ⟨hn,hq⟩ := mem_erase.mp hq; exact hne (h hn ((mem_neigh (I := dual I)).mp hq) (mem_neigh.mp hl) ((mem_neigh (I := dual I)).mp (mem_erase.mp hq').2) (mem_neigh.mp hm))
  calc _ = ∑ l ∈ neigh I p, ((u l).card : ℝ) := by
         apply sum_congr rfl; intro l hl
         have hh := card_erase_add_one (s := neigh (dual I) l) (a := p) ((mem_neigh (I := dual I)).mpr ((mem_neigh (I := I)).mp hl))
         have he : ((u l).card : ℝ)+1 = degree (dual I) l := by exact_mod_cast hh
         linarith only [he]
       _ ≤ _ := by exact_mod_cast (card_biUnion hd).symm.trans_le (card_le_univ _)

variable {B : Type*} [Fintype B] {T : Trace P B} {k : ℝ}
namespace Selection
variable (S : Selection T k)

theorem line_neigh (i : S.L) : neigh (dual S.inc) i = S.line i := by ext; simp [dual,inc]

theorem line_degree (i : S.L) : degree (dual S.inc) i = (S.line i).card := congrArg card (S.line_neigh i)

/-- Losing one point of a triple costs at most one miss. -/
theorem pool_loss (i : B) (s : Finset P) :
    (((S.U i) \ T.pool s).card : ℝ) ≤ ∑ x ∈ s, S.missed i x := by
  have hs : S.U i \ T.pool s ⊆ s.biUnion (fun x ↦ (S.U i).filter fun c ↦ x ∉ T.block c) := by
    intro c hc; obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
    have hh : ¬s ⊆ T.block c := fun h ↦ hn (Repeat.mem_pool.mpr h)
    obtain ⟨x,hx,hno⟩ := not_subset.mp hh; exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hc,hno⟩⟩
  unfold missed; exact_mod_cast (card_le_card hs).trans card_biUnion_le

theorem linear (hk : Large k) (h : T.AtScale k tiny) : LinearChart S.inc := by
  intro x y i j hn hxi hyi hxj hyj; by_contra hij
  have dis := S.disjoint i.property j.property (fun he ↦ hij (Subtype.ext he))
  let D := T.pool {x,y}
  have lb (a : S.L) (hx : S.inc x a) (hy : S.inc y a) : (1-eps-2/10)*k ≤ ((S.U a ∩ D).card : ℝ) := by
    rw [inter_real]; have he := S.pool_loss a {x,y}
    rw [sum_insert (by simpa using hn : x ∉ ({y} : Finset P)),sum_singleton] at he
    linarith only [he,(mem_filter.mp hx).2,(mem_filter.mp hy).2,(S.cloud _ a.property).lo]
  have dis' : Disjoint (S.U i ∩ D) (S.U j ∩ D) := dis.mono inter_subset_left inter_subset_left
  have hc := card_le_card (show (S.U i ∩ D) ∪ (S.U j ∩ D) ⊆ D from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dis'] at hc
  have hc' : ((S.U i ∩ D).card : ℝ) + (S.U j ∩ D).card ≤ T.mult {x,y} := by exact_mod_cast hc
  have hh := mul_lt_mul_of_pos_right (show 1+tiny < 2*(1-eps-2/10) by norm_num [tiny,eps]) (large_pos hk)
  linarith only [hc',hh,lb i hxi hyi,lb j hxj hyj,h.pair_cap x y hn]

theorem pairs_covered (hk : Large k) : S.pairs ⊆ covered S.inc := by
  intro a ha; obtain ⟨i,hi,hm⟩ := mem_biUnion.mp ha; obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hm
  exact mem_covered.mpr ⟨hn,⟨i,hi⟩,S.strong_sub hk i hx,S.strong_sub hk i hy⟩

theorem point_cap (hk : Large k) (h : T.AtScale k tiny) (p : P) :
    (degree S.inc p : ℝ) ≤ (1+300*eps)*k := by
  have kp := large_pos hk
  apply le_of_mul_le_mul_right (a := (1-202*eps)*k) _ (mul_pos (by norm_num [eps]) kp)
  calc _ = ∑ _l ∈ neigh S.inc p, (1-202*eps)*k := by simp [degree]
       _ ≤ ∑ l ∈ neigh S.inc p, ((degree (dual S.inc) l : ℝ)-1) := by
         apply sum_le_sum; intro l _; rw [S.line_degree]; linarith only [S.line_lo hk l.property,one_le_eps hk]
       _ ≤ _ := (pencil_capacity (S.linear hk h) p).trans (h.points_hi.trans (calc
         _ ≤ ((1+300*eps)*(1-202*eps))*k^2 := mul_le_mul_of_nonneg_right (by norm_num [eps,tiny]) (sq_nonneg k)
         _ = _ := by ring))

end Selection

/-- The square-sum lower bound for the point degrees transfers incidence
mass to actual line meets. Unlike a dualization of a first-excess bound,
this uses exact linearity of the trimmed chart. -/
theorem meets_of_covered (hk : Large k) (h : T.AtScale k tiny) (lin : LinearChart I)
    (cap : ∀ l, (degree (dual I) l : ℝ) ≤ (1+13*eps)*k)
    (cv : (1-500*eps)*k^4 ≤ (covered I).card) :
    (1-1200*eps)*k^4 ≤ (covered (dual I)).card := by
  have kp := large_pos hk; have ep := eps_pos
  rw [covered_sum lin] at cv
  have mass : (1-520*eps)*k^3 ≤ ∑ p, (degree I p : ℝ) := by
    rw [degree_sum]; apply le_of_mul_le_mul_right (a := (1+13*eps)*k) _ (by positivity)
    calc _ = ((1-520*eps)*(1+13*eps))*k^4 := by ring
         _ ≤ (1-500*eps)*k^4 := mul_le_mul_of_nonneg_right (by norm_num [eps]) (pow_nonneg kp.le 4)
         _ ≤ _ := cv
         _ ≤ ∑ l, ((degree (dual I) l : ℝ)*((1+13*eps)*k)) := by
           apply sum_le_sum; intro l _; have he := mul_le_mul_of_nonneg_left (cap l) (Nat.cast_nonneg (α := ℝ) (degree (dual I) l))
           nlinarith only [he,Nat.cast_nonneg (α := ℝ) (degree (dual I) l)]
         _ = _ := (sum_mul ..).symm
  rw [covered_sum (LinearChart.dual lin),dual_dual]
  have hc (p) : (2*k-1)*(degree I p : ℝ) - k^2 ≤ (degree I p : ℝ)^2 - degree I p := by nlinarith only [sq_nonneg ((degree I p:ℝ)-k)]
  have ht : (2-eps)*k ≤ 2*k-1 := by linarith only [one_le_eps hk]
  calc (1-1200*eps)*k^4 ≤ ((2-eps)*(1-520*eps) - (1+tiny))*k^4 := mul_le_mul_of_nonneg_right (by norm_num [eps,tiny]) (pow_nonneg kp.le 4)
       _ = ((2-eps)*k)*((1-520*eps)*k^3) - ((1+tiny)*k^2)*k^2 := by ring
       _ ≤ (2*k-1)*(∑ p, (degree I p : ℝ)) - (Fintype.card P : ℝ)*k^2 := by
         apply sub_le_sub (mul_le_mul ht mass (mul_nonneg (by norm_num [eps]) (pow_nonneg kp.le 3)) ((mul_nonneg (by norm_num [eps]) kp.le).trans ht))
         gcongr; exact h.points_hi
       _ = ∑ p, ((2*k-1)*(degree I p : ℝ) - k^2) := by simp [sum_sub_distrib,← mul_sum]
       _ ≤ _ := sum_le_sum fun p _ ↦ hc p

end
end Shadow713.Trace.Cluster
