import Submission.ModalExtraction

/-! # Concentration versus two columns at a tight transverse split

A finite list of positions carries almost all the geometric-mean mass of the split.
If a single vertical tag is heavy then one position is nearly full in all three actual
roles. Otherwise two different vertical tags capture most of both nonvertical roles in
this list. Lines passing through points in both lists occupy only boundedly many exact
line classes. The estimates use no bound on the number of tags or positions.
-/
namespace Erdos104.ColumnConcentration
open Finset

lemma amgm {a b c w : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hw : w^3≤a*b*c) :
    3*w≤a+b+c := by
  have ord (x y z : ℝ) (hx : 0≤x) (h₁ : x≤y) (h₂ : y≤z) : 27*(x*y*z)≤(x+y+z)^3 := by
    have e : (x+y+z)^3-27*(x*y*z) = 9*x*((y-x)^2+(y-x)*(z-y)+(z-y)^2)+(2*(y-x)+(z-y))^3 := by ring
    have _ := sub_nonneg.mpr h₁; have _ := sub_nonneg.mpr h₂
    exact sub_nonneg.mp (e.ge.trans' (by positivity))
  apply (show Odd 3 by decide).pow_le_pow.mp
  rcases le_total a b with h|h <;> rcases le_total b c with k|k <;> rcases le_total a c with l|l
    <;> first
      | nlinarith only [hw,ord a b c ha h k]
      | nlinarith only [hw,ord b a c hb h l]
      | nlinarith only [hw,ord a c b ha l k]
      | nlinarith only [hw,ord b c a hb k l]
      | nlinarith only [hw,ord c a b hc l h]
      | nlinarith only [hw,ord c b a hc k h]

variable {P X : Type*} [Fintype P] [Fintype X] [DecidableEq X]

def fib (col : P → X) (x : X) := univ.filter fun p => col p=x

def dark (col : P → X) (x : X) := univ.filter fun p => col p≠x

structure Data (P X : Type*) [Fintype P] [Fintype X] [DecidableEq X] where
  col : P → X
  a : P → ℝ
  b : P → ℝ
  c : P → ℝ
  lam : X → ℝ
  w : P → ℝ
  a0 : ∀p, 0≤a p
  b0 : ∀p, 0≤b p
  c0 : ∀p, 0≤c p
  lam0 : ∀ x, 0≤lam x
  lamSum : ∑ x, lam x = 1
  subtag : ∀ p, c p≤lam (col p)
  budget : ∑ p, a p*b p ≤ 1
  aCol : ∀x, ∑ p∈fib col x,a p ≤ 1
  bCol : ∀x, ∑ p∈fib col x,b p ≤ 1
  cube : ∀p, (w p)^3≤(a p*b p)*(a p*c p)*(b p*c p)

namespace Data
variable (J : Data P X)

def μ (p : P) := J.a p*J.b p
def ν (p : P) := J.a p*J.c p
def ξ (p : P) := J.b p*J.c p

lemma ord_sum (s : Finset X) (f : P→ℝ) :
    ∑p∈univ.filter (fun p => J.col p∈s), f p*J.lam (J.col p) = ∑x∈s,(∑p∈fib J.col x,f p)*J.lam x := by
  rw [←sum_fiberwise_eq_sum_filter]
  apply sum_congr rfl; intro x hx; rw [sum_mul]
  apply sum_congr rfl; intro p hp; rw [(mem_filter.mp hp).2]

lemma subset_budget (s : Finset X) {f : P→ℝ} (hf : ∀p, 0≤f p) (hcol : ∀x,∑p∈fib J.col x, f p≤1) :
    ∑p∈univ.filter (fun p => J.col p∈s), f p*J.c p ≤ ∑x∈s, J.lam x := calc
  _ ≤ ∑p∈univ.filter (fun p => J.col p∈s), f p*J.lam (J.col p) := sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (J.subtag p) (hf p))
  _ = _ := J.ord_sum s f
  _ ≤ _ := sum_le_sum (fun x _ => mul_le_of_le_one_left (J.lam0 x) (hcol x))

lemma totBudgets : (∑p,J.μ p)≤1 ∧ (∑p,J.ν p)≤1 ∧ (∑p,J.ξ p)≤1 := by
  refine ⟨J.budget,?_,?_⟩
  · simpa [ν,J.lamSum] using J.subset_budget univ J.a0 J.aCol
  · simpa [ξ,J.lamSum] using J.subset_budget univ J.b0 J.bCol

lemma outside_budget (x : X) {f : P→ℝ} (hf : ∀p, 0≤f p) (hcol : ∀x,∑p∈fib J.col x, f p≤1) :
    ∑p∈dark J.col x, f p*J.c p ≤ 1-J.lam x := by
  have h := J.subset_budget (univ.erase x) hf hcol
  simpa [dark,J.lamSum] using h

lemma ordinary (p : P) : 3*J.w p ≤ J.μ p+J.ν p+J.ξ p :=
  amgm (mul_nonneg (J.a0 _) (J.b0 _)) (mul_nonneg (J.a0 _) (J.c0 _)) (mul_nonneg (J.b0 _) (J.c0 _)) (J.cube _)

lemma skewed (p : P) : 3*J.w p ≤ J.μ p/4 + 2*J.ν p+2*J.ξ p := by
  have a : 0≤J.μ p := mul_nonneg (J.a0 _) (J.b0 _)
  have b : 0≤J.ν p := mul_nonneg (J.a0 _) (J.c0 _)
  have c : 0≤J.ξ p := mul_nonneg (J.b0 _) (J.c0 _)
  exact amgm (by positivity) (by positivity) (by positivity) ((J.cube p).trans_eq (by unfold μ ν ξ; ring))

lemma sum_over (s : Finset P) : 3*(∑p∈s,J.w p)≤(∑p∈s,J.μ p)+(∑p∈s,J.ν p)+(∑p∈s,J.ξ p) := by
  simpa only [mul_sum,sum_add_distrib] using sum_le_sum (s:=s) (fun p _ => J.ordinary p)

lemma sum_over_skewed (s : Finset P) : 3*(∑p∈s,J.w p)≤(∑p∈s,J.μ p)/4+2*(∑p∈s,J.ν p)+2*(∑p∈s,J.ξ p) := by
  simpa only [mul_sum,←sum_div,sum_add_distrib] using sum_le_sum (s:=s) (fun p _ => J.skewed p)

lemma split (x : X) (f : P→ℝ) : (∑p∈fib J.col x,f p)+(∑p∈dark J.col x,f p)=∑p,f p :=
  sum_filter_add_sum_filter_not ..

lemma saturated {κ : ℝ} (hw : 1-κ≤∑p,J.w p) :
    (1-3*κ≤∑p,J.μ p) ∧ (1-3*κ≤∑p,J.ν p) ∧ (1-3*κ≤∑p,J.ξ p) := by
  obtain ⟨p,q,r⟩ := J.totBudgets
  have sum := J.sum_over univ
  exact ⟨by linarith,by linarith,by linarith⟩

lemma bounds {g : P→ℝ} (g0 : ∀p,0≤g p) (gc : ∀x,∑p∈fib J.col x,g p≤1) (p : P) : g p≤1 := by
  exact (single_le_sum (s:=fib J.col (J.col p)) (fun i hi => g0 i) (mem_filter.mpr ⟨mem_univ _,rfl⟩)).trans (gc _)

/-- Concentration of the actual `a*b` overlap inside a dominant column, not merely
of the two pair budgets that involve the vertical tag. -/
theorem heavy_overlap (x : X) {κ α : ℝ} (hκ : 1-κ≤∑p,J.w p) (hα : 1-α≤J.lam x) :
    1-7*κ-3*α ≤ ∑p∈fib J.col x,J.μ p := by
  have ho := J.sum_over (fib J.col x)
  have hs := J.sum_over_skewed (dark J.col x)
  have s₁ := J.split x J.μ; have s₂ := J.split x J.ν; have s₃ := J.split x J.ξ; have s₄ := J.split x J.w
  have os₂ : ∑p∈dark J.col x,J.ν p ≤ 1-J.lam x := J.outside_budget x J.a0 J.aCol
  have os₃ : ∑p∈dark J.col x,J.ξ p ≤ 1-J.lam x := J.outside_budget x J.b0 J.bCol
  obtain ⟨a,b,c⟩ := J.totBudgets
  have h := (J.saturated hκ).1
  have ha : 0≤α := by
    have m : J.lam x≤1 := (single_le_sum (fun p _ => J.lam0 p) (mem_univ x)).trans_eq J.lamSum
    linarith
  linarith

/-- If one column is nearly full, some position in it contains nearly all three *actual*
roles. No geometric-weight versus actual-weight saturation argument is needed. -/
theorem near_child (x : X) {κ α : ℝ} (hκ : 1-κ≤∑p,J.w p) (hα : 1-α≤J.lam x)
    (tiny : 7*κ+3*α<1) : ∃p, J.col p=x ∧ 1-(7*κ+3*α)≤J.a p ∧
    1-2*(7*κ+3*α)≤J.b p ∧ 1-(10*κ+4*α)≤J.c p := by
  classical
  let F := fib J.col x
  have overlap : 1-7*κ-3*α≤∑p∈F,J.μ p := J.heavy_overlap x hκ hα
  have rich : F.Nonempty := by
    by_contra! h
    simp [h] at overlap; linarith
  obtain ⟨p,hp,hpmax⟩ := F.exists_max_image J.a rich
  have hpa : (∑q∈F,J.μ q) ≤ J.a p := calc
    _ ≤ ∑q∈F,J.a p*J.b q := sum_le_sum (fun q hq => mul_le_mul_of_nonneg_right (hpmax q hq) (J.b0 _))
    _ = J.a p*(∑q∈F,J.b q) := (mul_sum ..).symm
    _ ≤ J.a p := mul_le_of_le_one_right (J.a0 _) (J.bCol x)
  have residual (g : P→ℝ) (g1 : ∀q, g q≤1) (g0 : 0≤g p) : (∑q∈F,J.a q*g q) ≤ g p+(1-J.a p) := by
    have h₁ : (∑q∈F.erase p,J.a q*g q) ≤ ∑q∈F.erase p,J.a q :=
      sum_le_sum (fun q hq => mul_le_of_le_one_right (J.a0 _) (g1 _))
    have h₂ := F.sum_erase_add (fun q => J.a q * g q) hp
    have h₃ := F.sum_erase_add J.a hp
    have h₄ := mul_le_of_le_one_left g0 (J.bounds J.a0 J.aCol p)
    have h₅ : ∑q∈F,J.a q ≤ 1 := J.aCol x
    linarith
  have hb : (∑q∈F,J.μ q)≤J.b p+(1-J.a p) := residual J.b (J.bounds J.b0 J.bCol) (J.b0 _)
  have hc : (∑q∈F,J.ν q)≤J.c p+(1-J.a p) := residual J.c (fun q => (J.subtag q).trans ((single_le_sum (fun i _ => J.lam0 i) (mem_univ _)).trans_eq J.lamSum)) (J.c0 _)
  have bc := J.split x J.ν
  have bo : ∑p∈dark J.col x,J.ν p ≤ 1-J.lam x := J.outside_budget x J.a0 J.aCol
  have bt := (J.saturated hκ).2.1
  change (∑p∈F,J.ν p)+_=_ at bc
  exact ⟨p,(mem_filter.mp hp).2,by linarith,by linarith,by linarith⟩


def miss (x : X) := (1-(∑p∈fib J.col x,J.a p))+(1-(∑p∈fib J.col x,J.b p))

lemma miss0 (x : X) : 0≤J.miss x := add_nonneg (sub_nonneg.mpr (J.aCol _)) (sub_nonneg.mpr (J.bCol _))

lemma deficit {κ : ℝ} (hκ : 1-κ≤∑p,J.w p) : ∑x,J.miss x*J.lam x ≤ 6*κ := by
  have lift (f : P→ℝ) (f0 : ∀p,0≤f p) :
      (∑p,f p*J.c p) ≤ ∑x,(∑p∈fib J.col x,f p)*J.lam x := calc
    _ ≤ ∑p,f p*J.lam (J.col p) := sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (J.subtag p) (f0 p))
    _ = _ := by simpa using J.ord_sum univ f
  have a : (∑p,J.ν p)≤_ := lift J.a J.a0
  have b : (∑p,J.ξ p)≤_ := lift J.b J.b0
  obtain ⟨_,s,t⟩ := J.saturated hκ
  simp only [miss,add_mul,sub_mul,one_mul,sum_add_distrib,sum_sub_distrib,J.lamSum]
  linarith only [a,b,s,t]

def Covered (x : X) (ρ : ℝ) :=
  (1-ρ≤∑p∈fib J.col x,J.a p) ∧ (1-ρ≤∑p∈fib J.col x,J.b p)

/-- Nonconcentration in the vertical tags forces two distinct columns accounting for almost
all label mass of both line roles. The two columns may each have arbitrarily small tag mass. -/
theorem two_columns {κ α ρ : ℝ} (hκ : 1-κ≤∑p,J.w p) (hα : ∀x, J.lam x≤1-α)
    (ha : α≤1) (hr : 0 < ρ) (hsmall : 6*κ < α*ρ) :
    ∃ x y, x≠y ∧ J.Covered x ρ ∧ J.Covered y ρ := by
  classical
  let G := univ.filter fun x => J.miss x≤ρ
  let B := univ.filter fun x => ¬ J.miss x≤ρ
  have sum : (∑x∈G,J.lam x)+(∑x∈B,J.lam x)=1 :=
    (sum_filter_add_sum_filter_not univ _ _).trans J.lamSum
  have cost : (∑x∈B,J.lam x)*ρ ≤ 6*κ := calc
    _ = ∑x∈B,ρ*J.lam x := by rw [mul_comm,mul_sum]
    _ ≤ ∑x∈B,J.miss x*J.lam x := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right
      (not_le.mp (mem_filter.mp hx).2).le (J.lam0 x))
    _ ≤ ∑x,J.miss x*J.lam x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (J.miss0 _) (J.lam0 _))
    _ ≤ 6*κ := J.deficit hκ
  have big : 1-α<∑x∈G,J.lam x := by
    have := lt_of_mul_lt_mul_right (cost.trans_lt hsmall) (le_of_lt hr)
    linarith
  have gne : G.Nonempty := by
    by_contra! h; simp [h] at big; linarith
  obtain ⟨x,hx⟩ := gne
  have oth : ∃y∈G,y≠x := by
    by_contra! single
    have he := eq_singleton_iff_unique_mem.mpr ⟨hx,single⟩
    rw [he,sum_singleton] at big
    linarith [hα x]
  obtain ⟨y,hy,hyx⟩ := oth
  have cov (p) (hp : p∈G) : J.Covered p ρ := by
    have ht := (mem_filter.mp hp).2
    change (1-(∑q∈fib J.col p,J.a q))+(1-(∑q∈fib J.col p,J.b q))≤ρ at ht
    exact ⟨by linarith [J.bCol p],by linarith [J.aCol p]⟩
  exact ⟨x,y,hyx.symm,cov x hx,cov y hy⟩

/-- All actual roles are almost full at one position, or boundedly many pairs of positions
can contain almost all A and B lines. The bound on that list is just `Fintype.card P` here. -/
theorem alternative {κ α ρ : ℝ} (hκ : 1-κ≤∑p,J.w p) (tiny : 7*κ+3*α<1)
    (ha : α≤1) (hr : 0 < ρ) (hsmall : 6*κ<α*ρ) :
    (∃p, 1-(7*κ+3*α)≤J.a p ∧ 1-2*(7*κ+3*α)≤J.b p ∧ 1-(10*κ+4*α)≤J.c p) ∨
    ∃ x y, x≠y ∧ J.Covered x ρ ∧ J.Covered y ρ := by
  by_cases h : ∃x,1-α≤J.lam x
  · obtain ⟨x,h⟩ := h; obtain ⟨p,_,hp⟩ := J.near_child x hκ h tiny; exact Or.inl ⟨_,hp⟩
  · push Not at h; exact Or.inr (J.two_columns hκ (fun i => (h i).le) ha hr hsmall)
end Data

omit [Fintype X] in
/-- Two high-coverage columns of an actual mark split give a bounded list of *exact*
label classes. Applied separately to A and B, this preserves all but a `2ρ` fraction
of each original role. The only geometry is that two hits in different columns
prescribe a line. There is no injectivity hypothesis on the labels-to-lines map. -/
theorem class_cover {L C : Type*} [DecidableEq L] [DecidableEq C]
    (col : P→X) {x y : X} (hxy : x ≠ y) (parent : Finset L) (I : P→Finset L) (cls : L→C)
    (sub : ∀p,I p⊆parent) (disj : ∀z,(fib col z : Set P).PairwiseDisjoint I)
    (determ : ∀p q, col p≠col q → ∀ i∈I p, i∈I q → ∀j∈I p,j∈I q → cls i=cls j)
    {ρ : ℝ} (cx : (1-ρ)*(parent.card:ℝ) ≤ ∑p∈fib col x, ((I p).card:ℝ))
    (cy : (1-ρ)*(parent.card:ℝ) ≤ ∑p∈fib col y, ((I p).card:ℝ)) :
    ∃ S ⊆ parent, (1-2*ρ)*(parent.card:ℝ)≤(S.card:ℝ) ∧ (S.image cls).card ≤ (fib col x).card*(fib col y).card := by
  classical
  let F := fib col x; let G := fib col y
  let A := F.biUnion I; let B := G.biUnion I
  have incl (T : Finset P) : T.biUnion I ⊆ parent := by
    intro e he; obtain ⟨p,_,hp⟩ := mem_biUnion.mp he; exact sub p hp
  have ac : (A.card:ℝ)=∑p∈fib col x, ((I p).card:ℝ) := by exact_mod_cast (card_biUnion (disj x))
  have bc : (B.card:ℝ)=∑p∈fib col y, ((I p).card:ℝ) := by exact_mod_cast (card_biUnion (disj y))
  refine ⟨A∩B,inter_subset_left.trans (incl F),?_,?_⟩
  · have h₁ : ((A∪B).card:ℝ)+(↑(A∩B).card:ℝ)=(A.card:ℝ)+(B.card:ℝ) := by exact_mod_cast (card_union_add_card_inter A B)
    have h₂ : ((A∪B).card:ℝ)≤(parent.card:ℝ) := by exact_mod_cast (card_le_card (union_subset (incl F) (incl G)))
    linarith
  let H (r : P×P) := ((I r.1)∩(I r.2)).image cls
  calc
    _ ≤ ((F×ˢG).biUnion H).card := by
      apply card_le_card; intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hx,hy⟩ := mem_inter.mp hj
      obtain ⟨p,hp,hpj⟩ := mem_biUnion.mp hx
      obtain ⟨q,hq,hqj⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,mem_image.mpr ⟨j,mem_inter.mpr ⟨hpj,hqj⟩,rfl⟩⟩
    _ ≤ (F×ˢG).card*1 := by
      apply card_biUnion_le_card_mul
      intro r hr
      obtain ⟨hp,hq⟩ := mem_product.mp hr
      have ncol : col r.1≠col r.2 := by rw [(mem_filter.mp hp).2,(mem_filter.mp hq).2]; exact hxy
      apply card_le_one.mpr
      intro _ h₁ _ h₂
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁; obtain ⟨j,hj,rfl⟩ := mem_image.mp h₂
      obtain ⟨hp,hq⟩ := mem_inter.mp hi; obtain ⟨hr,hs⟩ := mem_inter.mp hj
      exact determ _ _ ncol i hp hq j hr hs
    _ = _ := by simp [F,G]


section Extremal
open ModalExtraction

/-- No real cube roots are needed in the transfer from the extremal profile lemma.
A common small discount `s` on the actual normalized mark counts certifies the cubic
geometric-mean inequalities on all selected positions. -/
theorem discounted {p q : Profile} {s : ℝ} (h : s^3*q.D≤p.D) :
    (s*q.m/p.m)^3≤((q.A/p.A)*(q.B/p.B))*((q.A/p.A)*(q.C/p.C))*((q.B/p.B)*(q.C/p.C)) := by
  have hp := p.v_pos; have hq := q.v_pos; have hm := p.m_pos
  have cub : (s*q.m)^3*p.V^2≤q.V^2*p.m^3 := calc
    _ = (s^3*q.D)*(q.V^2*p.V^2) := by unfold Profile.D; field_simp
    _ ≤ p.D*(q.V^2*p.V^2) := by gcongr
    _ = _ := by unfold Profile.D; field_simp
  calc
    _ ≤ (q.V/p.V)^2 := by rw [div_pow,div_pow]; exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr cub
    _ = _ := by unfold Profile.V; ring

/-- Finite data of the chosen (tight) list of position children. In the first two
roles each actual label hits at most one position per column. Across those two roles,
each pair of actual labels hits at most one position in total. -/
structure Cut (P X : Type*) [Fintype P] [Fintype X] [DecidableEq X] (o : Profile) (q : P→Profile) where
  col : P→X
  lam : X→ℝ
  nonneg : ∀x, 0≤lam x
  norm : ∑x,lam x=1
  tag : ∀p,(q p).C/o.C≤lam (col p)
  ab : ∑p,((q p).A/o.A)*((q p).B/o.B)≤1
  a : ∀x,∑p∈fib col x,(q p).A/o.A≤1
  b : ∀x,∑p∈fib col x,(q p).B/o.B≤1

namespace Cut

variable {o : Profile} {q : P → Profile} (K : Cut P X o q)

def capture (x : X) (ρ : ℝ) := 1-ρ ≤ ∑p∈fib K.col x,(q p).A/o.A ∧
  1-ρ ≤ ∑p∈fib K.col x,(q p).B/o.B

theorem columns {η ρ s : ℝ} (hη : 0 < η) (hη₁ : η≤1) (hr : 0 < ρ) (hr₁ : ρ≤1)
    (no : ∀p,¬o.Near (q p) η) (dens : ∀p,s^3*(q p).D≤o.D)
    (mass : (1-η*ρ/1000)*o.m ≤ s*(∑p,(q p).m)) :
    ∃x y, x≠y ∧ K.capture x ρ ∧ K.capture y ρ := by
  let J : Data P X := {
    col := K.col, a := fun p => (q p).A/o.A, b := fun p => (q p).B/o.B,
    c := fun p => (q p).C/o.C, lam := K.lam, w := fun p => s*(q p).m/o.m,
    a0 := fun p => div_nonneg (q p).ap.le o.ap.le,
    b0 := fun p => div_nonneg (q p).bp.le o.bp.le,
    c0 := fun p => div_nonneg (q p).cp.le o.cp.le,
    lam0 := K.nonneg, lamSum := K.norm, subtag := K.tag, budget := K.ab, aCol := K.a,
    bCol := K.b, cube := fun p => discounted (dens p) }
  have tight : 1-η*ρ/1000≤∑p,J.w p := by
    dsimp [J]; rw [←sum_div,←mul_sum]; exact (le_div_iff₀ o.m_pos).mpr mass
  have w1 : η*ρ≤η := mul_le_of_le_one_right hη.le hr₁
  have w0 : 0 < η*ρ := mul_pos hη hr
  rcases J.alternative tight (α:=η/24) (ρ:=ρ) (by linarith) (by linarith) hr (by nlinarith only [w0]) with hm|hh
  · obtain ⟨p,ha,hb,hc⟩ := hm
    exfalso; apply no p
    exact ⟨(le_div_iff₀ o.ap).mp ((by linarith : 1-η≤1-(7*(η*ρ/1000)+3*(η/24))).trans ha),
      (le_div_iff₀ o.bp).mp ((by linarith : 1-η≤1-2*(7*(η*ρ/1000)+3*(η/24))).trans hb),
      (le_div_iff₀ o.cp).mp ((by linarith : 1-η≤1-(10*(η*ρ/1000)+4*(η/24))).trans hc)⟩
  · exact hh

/-- Drop-in interface for the actual stable nodes of `ModalExtraction.extremize`.
The only asymptotic inputs left to supply on the finite list are the mass captured by
it and the ordinary large-child upper density bound (`dens`). -/
theorem stable_columns {T : Type*} (profile : T→Profile) (t : T) (u : P→T)
    (K : Cut P X (profile t) (fun p => profile (u p))) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (cap : (profile t).Cap d) (stable : Stable profile t) (rich : δ≤(profile t).D)
    (child : ∀p,(profile t).Child (profile (u p)) d) {ρ s : ℝ} (hr : 0 < ρ) (hr₁ : ρ≤1)
    (dens : ∀p,s^3*(profile (u p)).D≤(profile t).D)
    (mass : (1-(δ/(12*d^3))*ρ/1000)*(profile t).m ≤ s*(∑p,(profile (u p)).m)) :
    ∃x y, x≠y ∧ K.capture x ρ ∧ K.capture y ρ := by
  apply K.columns (by positivity : 0 < δ/(12*d^3)) ?_ hr hr₁ _ dens mass
  · apply (div_le_one (by positivity)).mpr; linarith [Profile.dens_cap cap,pow_pos hd 3]
  · intro p; exact no_near_child hd cap stable rich _ (child p)
end Cut
end Extremal
end Erdos104.ColumnConcentration
