import Submission.PrefixConservation

/-! # Actual finite residue charts for a one-fixed-role prefix family

Every role count is the cardinality of the active labels, not the multiplicity of a
nominal line. This turns a concrete affine table on a clipped list of positions
into a prepared split, over any field, retaining all original marks and site labels.
-/
noncomputable section
namespace Erdos104.AffinePrefix
open Finset ModalExtraction ColumnConcentration PrefixConservation
open scoped Classical
variable {E A B C : Type*} {K : Type*} [Field K]

def score (r : K×K) (x : K) := x*r.1+r.2

lemma score_unique {r s : K×K} {x y : K} (hne : x≠y) (hx : score r x=score s x) (hy : score r y=score s y) : r=s := by
  unfold score at *
  have hz : (x-y)*(r.1-s.1)=0 := by linear_combination hx-hy
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))
  exact Prod.ext h1 (by rw [h1] at hx; exact add_left_cancel hx)

/-- Native field equation and geometric disjointness of cross-role lines. The last
field requires disjoint line *classes* across the two roles, not slope distinctness
for every pair. A disjoint slope-color cut made once in the starting family suffices. -/
structure Table (M : Finset E) (a : E→A) (b : E→B) (c : E→C) (K : Type*) [Field K] where
  pos : E→K×K
  la : A→K×K
  lb : B→K×K
  tag : C→K
  aHit : ∀e∈M,score (la (a e)) (pos e).1=(pos e).2
  bHit : ∀e∈M,score (lb (b e)) (pos e).1=(pos e).2
  cHit : ∀e∈M,tag (c e)=(pos e).1
  apart : ∀e∈M,∀f∈M,la (a e)≠lb (b f)

structure Matches (P : Profile) (M : Finset E) (a : E→A) (b : E→B) (c : E→C) : Prop where
  ma : P.A = (M.image a).card
  mb : P.B = (M.image b).card
  mc : P.C = (M.image c).card
  mm : P.marks=M.card

namespace Table
variable {M : Finset E} {a : E→A} {b : E→B} {c : E→C} (L : Table M a b c K)

def cell (p : K×K) := M.filter (fun e => L.pos e=p)

def occ {α : Type*} (f : E→α) (p : K×K) := (L.cell p).image f

lemma occ_sub {α : Type*} (f : E→α) (p : K×K) : L.occ f p ⊆ M.image f := image_subset_image (filter_subset ..)

lemma hit {α : Type*} {f : E→α} (s : α→K×K) (h : ∀e∈M, score (s (f e)) (L.pos e).1=(L.pos e).2)
    {p : K×K} {x : α} (hx : x∈L.occ f p) : score (s x) p.1=p.2 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hm,he⟩ := mem_filter.mp hu
  exact he ▸ h u hm

lemma vhit {p : K×K} {x : C} (hx : x∈L.occ c p) : L.tag x=p.1 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hm,he⟩ := mem_filter.mp hu
  exact he ▸ L.cHit u hm

lemma same {p q : K×K} {x : A} {y : B}
    (xp : x∈L.occ a p) (xq : x∈L.occ a q) (yp : y∈L.occ b p) (yq : y∈L.occ b q) : p=q := by
  have h1 := L.hit _ L.aHit xp; have h2 := L.hit _ L.aHit xq
  have h3 := L.hit _ L.bHit yp; have h4 := L.hit _ L.bHit yq
  by_cases h : p.1=q.1
  · exact Prod.ext h (by rw [h,h2] at h1; exact h1.symm)
  · have eq := score_unique h (h1.trans h3.symm) (h2.trans h4.symm)
    obtain ⟨e,he,rfl⟩ := mem_image.mp (L.occ_sub a p xp)
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (L.occ_sub b p yp)
    exact (L.apart e he f hf eq).elim

lemma same_col {α : Type*} {f : E→α} {s : α→K×K} (h : ∀e∈M, score (s (f e)) (L.pos e).1=(L.pos e).2)
    {p q : K×K} {x : α} (xp : x∈L.occ f p) (xq : x∈L.occ f q) (eq : p.1=q.1) : p=q := by
  have h1 := L.hit _ h xp; have h2 := L.hit _ h xq
  exact Prod.ext eq (by rw [eq,h2] at h1; exact h1.symm)

lemma trace_mem {α : Type*} (f : E→α) {e : E} (he : e∈M) : f e ∈ L.occ f (L.pos e) :=
  mem_image_of_mem _ (mem_filter.mpr ⟨he,rfl⟩)

lemma key {p : K×K} {Y : Type*} {f : E→Y} {e : E} (he : e∈M) : f e ∉ (M.image f)\(L.occ f p) → f e ∈ L.occ f p :=
    fun h => by_contra fun hn => h (mem_sdiff.mpr ⟨mem_image_of_mem _ he,hn⟩)

/-- Two common labels suffice to force the position. Thus actual erasure is bounded by
minority-pair products, even when a label appears at many position children. -/
theorem child {P Q : Profile} {p : K×K} {d : ℕ} (par : Matches P M a b c) (ch : Matches Q (L.cell p) a b c)
    (hsm : (L.cell p).card < M.card) (ab : PairCap M a b d) (ac : PairCap M a c d) (bc : PairCap M b c d) :
    P.Child Q (d:ℝ) := by
  have hl := minority_loss (S:=M) (T:=L.cell p) (filter_subset ..) a b c
    ((M.image a)\L.occ a p) ((M.image b)\L.occ b p) ((M.image c)\L.occ c p) ab ac bc
    (fun e he na nb => mem_filter.mpr ⟨he,L.same (L.trace_mem a he) (L.key he na) (L.trace_mem b he) (L.key he nb)⟩)
    (fun e he na nc => mem_filter.mpr ⟨he,L.same_col L.aHit (L.trace_mem a he) (L.key he na) ((L.cHit e he).symm.trans (L.vhit (L.key he nc)))⟩)
    (fun e he nb nc => mem_filter.mpr ⟨he,L.same_col L.bHit (L.trace_mem b he) (L.key he nb) ((L.cHit e he).symm.trans (L.vhit (L.key he nc)))⟩)
  have sa := card_le_card (L.occ_sub a p); have sb := card_le_card (L.occ_sub b p); have sc := card_le_card (L.occ_sub c p)
  rw [card_sdiff_of_subset (L.occ_sub a p),card_sdiff_of_subset (L.occ_sub b p),card_sdiff_of_subset (L.occ_sub c p)] at hl
  constructor
  · simpa only [ch.mm,par.mm] using hsm
  · rw [ch.ma,par.ma]; exact_mod_cast sa
  · rw [ch.mb,par.mb]; exact_mod_cast sb
  · rw [ch.mc,par.mc]; exact_mod_cast sc
  · unfold Profile.m
    rw [ch.ma,par.ma,ch.mb,par.mb,ch.mc,par.mc,ch.mm,par.mm]
    have := (Nat.cast_le (α:=ℝ)).mpr hl
    push_cast [Nat.cast_sub sa,Nat.cast_sub sb,Nat.cast_sub sc,Nat.cast_sub hsm.le] at this
    exact this

lemma base {d : ℕ} {A B : Type*} (a : E→A) (b : E→B) (h : PairCap M a b d) : M.card ≤ d*(M.image a).card*(M.image b).card := by
    apply (card_le_card ?_).trans (rectangle_bound M a b _ _ h)
    exact fun e he => mem_filter.mpr ⟨he,mem_image_of_mem _ he,mem_image_of_mem _ he⟩

lemma cap {p : Profile} {d : ℕ} (par : Matches p M a b c) (ab : PairCap M a b d) (ac : PairCap M a c d) (bc : PairCap M b c d) : p.Cap d := by
  simp only [Profile.Cap,Profile.m,par.ma,par.mb,par.mc,par.mm]
  exact ⟨by exact_mod_cast base a b ab,by exact_mod_cast base a c ac,by exact_mod_cast base b c bc⟩

lemma sub_sum_card {α β : Type*} [DecidableEq β] (s : Finset α) (f : α→Finset β) (B : Finset β)
    (h : (s:Set α).PairwiseDisjoint f) (sub : ∀i∈s,f i⊆B) : ∑i∈s,(f i).card ≤ B.card := by
  rw [←card_biUnion h]; apply card_le_card; intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx; exact sub i hi hx

theorem ab_budget {P : Type*} [Fintype P] (pos : P→K×K) (inj : Function.Injective pos) :
    ∑i,(L.occ a (pos i)).card*(L.occ b (pos i)).card ≤ (M.image a).card*(M.image b).card := by
  have h : (↑(univ:Finset P):Set P).PairwiseDisjoint (fun i => (L.occ a (pos i))×ˢ(L.occ b (pos i))) := by
    intro i _ j _ hij; apply disjoint_left.mpr; intro z hi hj
    obtain ⟨a₁,b₁⟩ := mem_product.mp hi; obtain ⟨a₂,b₂⟩ := mem_product.mp hj
    exact hij (inj (L.same a₁ a₂ b₁ b₂))
  simpa only [card_product] using sub_sum_card univ _ ((M.image a)×ˢ(M.image b)) h (fun i _ => product_subset_product (L.occ_sub a _) (L.occ_sub b _))

lemma col_partition {P X Y : Type*} [Fintype P] [DecidableEq X] (pos : P→K×K) (inj : Function.Injective pos)
    (col : P→X) (read : X→K) (heq : ∀p,read (col p)=(pos p).1) {g : E→Y} {r : Y→K×K}
    (hh : ∀e∈M, score (r (g e)) (L.pos e).1=(L.pos e).2) (x : X) :
    (fib col x : Set P).PairwiseDisjoint (fun p => L.occ g (pos p)) := by
  intro i hi j hj hn; apply disjoint_left.mpr; intro y iy jy; apply hn; apply inj
  apply L.same_col hh iy jy
  rw [←heq,←heq,(mem_filter.mp hi).2,(mem_filter.mp hj).2]

lemma two_records {α : Type*} {f : E→α} {r : α→K×K} (hh : ∀e∈M,score (r (f e)) (L.pos e).1=(L.pos e).2)
    {p q : K×K} (h : p.1≠q.1) {x y : α} (hxp : x∈L.occ f p) (hxq : x∈L.occ f q)
    (hyp : y∈L.occ f p) (hyq : y∈L.occ f q) : (r x).1=(r y).1 := by
  exact congrArg Prod.fst (score_unique h ((L.hit _ hh hxp).trans (L.hit _ hh hyp).symm)
    ((L.hit _ hh hxq).trans (L.hit _ hh hyq).symm))

/-- Use small finite index types for the selected list even when residues live in an
arbitrarily large field universe. -/
def elem {α : Type*} (s : Finset α) (i : Fin s.card) : α := s.equivFin.symm i

lemma sum_elem {α R : Type*} [AddCommMonoid R] (s : Finset α) (f : α→R) :
    (∑i : Fin s.card, f (elem s i))=∑x∈s,f x :=
  (s.equivFin.symm.sum_comp (fun y => f y.val)).trans (s.sum_attach f)

lemma parent_sum {H : Finset (K×K)} : ∑i : Fin H.card,(L.cell (elem H i)).card = (M.filter (fun e=> L.pos e∈H)).card :=
  (sum_elem H _).trans (sum_card_fiberwise_eq_card_filter ..)

lemma tags_sum : ∑i : Fin ((M.image c).image L.tag).card, ((M.image c).filter (fun j=>L.tag j=elem _ i)).card = (M.image c).card := by
  rw [sum_elem _ (fun x=>((M.image c).filter (fun j=>L.tag j=x)).card),sum_card_fiberwise_eq_card_filter (M.image c) ((M.image c).image L.tag) L.tag]
  congr 1; apply filter_true_of_mem; intro y hy; exact mem_image_of_mem _ hy

lemma occ_col_budget {P X Y : Type*} [Fintype P] [DecidableEq X] (pos : P→K×K) (inj : Function.Injective pos)
    (col : P→X) (read : X→K) (heq : ∀p,read (col p)=(pos p).1) {g : E→Y} {r : Y→K×K}
    (hh : ∀e∈M, score (r (g e)) (L.pos e).1=(L.pos e).2) (x : X) :
    ∑i∈fib col x,((L.occ g (pos i)).card:ℝ) ≤ (M.image g).card := by
  exact_mod_cast sub_sum_card (fib col x) _ _ (L.col_partition pos inj col read heq hh x) (fun i _ => L.occ_sub _ _)

/-- A clipped finite list of native positions gives a prepared cut, with no hypotheses
on normalized arrays, projected disjointness, or fractional label weights. -/
theorem prepared {T : Type*} (p : T→Profile) (t : T) (par : Matches (p t) M a b c)
    {d g J : ℕ} (ab : PairCap M a b d) (ac : PairCap M a c d) (bc : PairCap M b c d)
    (lineCap : PairCap M (fun e=>(L.la (a e)).1) (fun e=>(L.lb (b e)).1) g)
    (H : Finset (K×K)) (hH : H⊆M.image L.pos) (hsize : H.card≤J)
    (ch : ∀z∈H, ∃u : T, Matches (p u) (L.cell z) a b c) (proper : ∀z∈H,(L.cell z).card<M.card)
    {κ ν : ℝ} (tight : (M.filter (fun e => L.pos e∉H)).card ≤ κ*(p t).m)
    (cheap : (g:ℝ)≤ν*(p t).m) : Nonempty (Prepared p t d J κ ν) := by
  classical
  let P := Fin H.card
  let pt : P→K×K := elem H
  have pt_inj : Function.Injective pt := Subtype.val_injective.comp H.equivFin.symm.injective
  have ht (i : P) : pt i∈H := (H.equivFin.symm i).property
  choose child childSpec using ch
  let u (i : P) : T := child (pt i) (ht i)
  have hch (i) : Matches (p (u i)) (L.cell (pt i)) a b c := childSpec _ _
  let tags := (M.image c).image L.tag
  let X := Fin tags.card
  let read : X→K := elem tags
  have active (i : P) : (pt i).1∈tags := by
    obtain ⟨e,he,ez⟩ := mem_image.mp (hH (ht i))
    exact mem_image.mpr ⟨c e,mem_image_of_mem _ he,(L.cHit e he).trans (congrArg Prod.fst ez)⟩
  let col (i : P) := tags.equivFin ⟨(pt i).1,active i⟩
  have read_col (i) : read (col i)=(pt i).1 := by simp [read,elem,col]
  let grp (x : X) := (M.image c).filter fun l => L.tag l=read x
  have gsum : ∑x:X,((grp x).card:ℝ)=(p t).C := by rw [par.mc]; exact_mod_cast L.tags_sum
  have apartA := L.col_partition pt pt_inj col read read_col L.aHit
  have apartB := L.col_partition pt pt_inj col read read_col L.bHit
  have ab0 : (∑i,((L.occ a (pt i)).card:ℝ)*(L.occ b (pt i)).card) ≤ ((M.image a).card:ℝ)*(M.image b).card := by
    exact_mod_cast L.ab_budget pt pt_inj
  let cut : Cut P X (p t) (fun i=>p (u i)) := {
    col:=col, lam:=fun x => (grp x).card/(p t).C,
    nonneg:=fun x => div_nonneg (by positivity) (p t).cp.le,
    norm:=by rw [←sum_div,gsum,div_self (p t).cp.ne'],
    tag:=fun i => by
      apply div_le_div_of_nonneg_right _ (p t).cp.le; rw [(hch i).mc]; exact_mod_cast
        card_le_card (show L.occ c (pt i)⊆grp (col i) from fun l hl => mem_filter.mpr
          ⟨L.occ_sub _ _ hl,(L.vhit hl).trans (read_col _).symm⟩),
    ab:=by
      simp_rw [div_mul_div_comm,←sum_div,div_le_one (mul_pos (p t).ap (p t).bp)]
      simpa only [par.ma,par.mb,fun i => (hch i).ma,fun i => (hch i).mb,occ] using ab0,
    a:=fun x => by
      rw [←sum_div,div_le_one (p t).ap,par.ma]
      simpa only [fun i=>(hch i).ma,occ] using L.occ_col_budget pt pt_inj col read read_col L.aHit x,
    b:=fun x => by
      rw [←sum_div,div_le_one (p t).bp,par.mb]
      simpa only [fun i=>(hch i).mb,occ] using L.occ_col_budget pt pt_inj col read read_col L.bHit x }
  refine ⟨{P:=P,X:=X,child:=u,cut:=cut,proper:=(fun i => L.child par (hch i) (proper _ (ht i)) ab ac bc),count:=(by simpa [P] using hsize),mass:=?_,cover:=?_}⟩
  · have convertS : ∑i:P, (p (u i)).m = (M.filter (fun e => L.pos e∈H)).card := by
      rw [←L.parent_sum (H:=H),Nat.cast_sum]; apply sum_congr rfl; intro i _
      change ((p (u i)).marks:ℝ) = ((L.cell (pt i)).card:ℝ); exact_mod_cast (hch i).mm
    rw [convertS]
    have hh : ((M.filter (fun e=>L.pos e∈H)).card:ℝ) + (M.filter (fun e=>L.pos e∉H)).card=(p t).m := by
      unfold Profile.m; rw [par.mm]; exact_mod_cast M.card_filter_add_card_filter_not (fun e=>L.pos e∈H)
    linarith only [hh,tight]
  · intro x y hxy ρ hρ cx cy
    have rinj : Function.Injective read := Subtype.val_injective.comp tags.equivFin.symm.injective
    have detA (i j : P) (h : col i≠col j) (k l : A) := L.two_records (x:=k) (y:=l) L.aHit (show (pt i).1≠(pt j).1 by rw [←read_col,←read_col]; exact rinj.ne h)
    have detB (i j : P) (h : col i≠col j) (k l : B) := L.two_records (x:=k) (y:=l) L.bHit (show (pt i).1≠(pt j).1 by rw [←read_col,←read_col]; exact rinj.ne h)
    have ca (z : X) (hz : z=x ∨ z=y) : 1-ρ≤∑i∈fib col z,((L.occ a (pt i)).card:ℝ)/(M.image a).card := by
      have h : cut.capture z ρ := hz.elim (fun eq=>eq ▸ cx) (fun eq=>eq ▸ cy)
      have A := h.1; change 1-ρ≤∑i∈fib col z,(p (u i)).A/(p t).A at A
      simpa only [par.ma,fun i => (hch i).ma,occ] using A
    have cb (z : X) (hz : z=x ∨ z=y) : 1-ρ≤∑i∈fib col z,((L.occ b (pt i)).card:ℝ)/(M.image b).card := by
      have h : cut.capture z ρ := hz.elim (fun eq=>eq ▸ cx) (fun eq=>eq ▸ cy)
      have B := h.2; change 1-ρ≤∑i∈fib col z,(p (u i)).B/(p t).B at B
      simpa only [par.mb,fun i => (hch i).mb,occ] using B
    have bound := two_column_loss col hxy M a b (M.image a) (M.image b)
      (fun e he => mem_image_of_mem _ he) (fun e he => mem_image_of_mem _ he)
      (fun i => L.occ a (pt i)) (fun i => L.occ b (pt i)) (fun l=>(L.la l).1) (fun l=>(L.lb l).1)
      ab lineCap (fun i=>L.occ_sub _ _) (fun i=>L.occ_sub _ _) apartA apartB
      (fun i j hij k hk hq l hl hq' => detA i j hij k l hk hq hl hq')
      (fun i j hij k hk hq l hl hq' => detB i j hij k l hk hq hl hq')
      (par.ma ▸ (p t).ap) (par.mb ▸ (p t).bp) ca cb
    have hm : (p t).m=(M.card:ℝ) := by unfold Profile.m; exact_mod_cast par.mm
    apply (hm.le.trans bound).trans
    rw [par.ma,par.mb]; gcongr
end Table

def sites (M : Finset E) (a : E→A) (b : E→B) (c : E→C) : ℕ :=
  (M.image a).card+(M.image b).card+(M.image c).card

lemma Matches.sites {u : Profile} {M : Finset E} {a : E→A} {b : E→B} {c : E→C} (h : Matches u M a b c) :
    (AffinePrefix.sites M a b c:ℝ) = u.A+u.B+u.C := by rw [h.ma,h.mb,h.mc]; simp [AffinePrefix.sites]

/-- Convert an integer absolute budget on the current roster to a relative tolerance
on its mark mass, using only a positive lower density cube. -/
lemma soften {u : Profile} {d δ ε : ℝ} {n h v : ℕ} (hd : 0 < δ) (hε : 0 < ε) (hD : δ≤u.D)
    (cap : u.Cap d) (hn : (n:ℝ)=u.A+u.B+u.C) (hA : 9*d^2/(δ*ε)≤(h:ℝ))
    (hcost : h*v≤n^2) : (v:ℝ)≤ε*u.m := by
  have conv : δ*((n:ℝ)^2)≤9*d^2*u.m := by
    rw [hn]; exact (mul_le_mul_of_nonneg_right hD (sq_nonneg _)).trans (Numeric.shape u cap)
  have cv : (h:ℝ)*(v:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hcost
  by_contra! contra
  by_cases dh : d=0
  · have ht := Profile.dens_cap cap; simp [dh] at ht; linarith
  have dpos := sq_pos_of_ne_zero dh
  have uv : δ*h*v ≤ 9*d^2*u.m := by linarith only [conv,mul_le_mul_of_nonneg_left cv hd.le]
  have ht := (div_le_iff₀ (mul_pos hd hε)).mp hA
  have hs : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) hA
  apply uv.not_gt
  calc
    _ ≤ ((h:ℝ)*(δ*ε))*u.m := mul_le_mul_of_nonneg_right ht u.m_pos.le
    _ = (δ*h)*(ε*u.m) := by ring
    _ < _ := mul_lt_mul_of_pos_left contra (mul_pos hd hs)

/-- A quantitative affine split certificate containing no analytic limits, field
embeddings or asymptotic density ratios. This uses exactly the cardinality scales
returned by the finite split-tightness and the three-constant subfamily estimates.
Universe-polymorphic in every finite label array and the residue field. -/
structure Issued {T : Type*} (p : T→Profile) (M : Finset E) (a : E→A) (b : E→B) (c : E→C)
    (K : Type*) [Field K] (J h g : ℕ) where
  chart : Table M a b c K
  positions : Finset (K×K)
  held : positions ⊆ M.image chart.pos
  short : positions.card≤J
  small : ∀z∈positions,(chart.cell z).card<M.card
  inside : ∀z∈positions,∃u,Matches (p u) (chart.cell z) a b c
  tight : h*(M.filter (fun e=>chart.pos e∉positions)).card ≤ (sites M a b c)^2
  m : ℕ
  fixed : PairCap M (fun e=>(chart.la (a e)).1) (fun e=>(chart.lb (b e)).1) m
  sparse : g*m≤(sites M a b c)^2

/-- Uniform conditional sparsity of the complete one-fixed affine-prefix family.
The only inputs beyond actual triples and pair caps are:
* a genuine proper affine split of any sufficiently large node, with transverse line classes;
* uniform list tightness `h * outside ≤ n²`, yielding a finite bound `J` independent of size;
* an arbitrary saving `g` for marks with one fixed slope in each line role.

The order of dependencies matches finite split tightness: the threshold (not the number
of positions `J`) may depend on `g`. Each field, site type, and mark type can vary by node. -/
theorem sparse {T : Type*} (p : T→Profile) {E A B C K : T→Type*} [∀t,Field (K t)]
    (M : ∀t,Finset (E t)) (a : ∀t,E t→A t) (b : ∀t,E t→B t) (c : ∀t,E t→C t)
    (hm : ∀t,Matches (p t) (M t) (a t) (b t) (c t)) {d : ℕ} (hd : 0<d)
    (ab : ∀t,PairCap (M t) (a t) (b t) d) (ac : ∀t,PairCap (M t) (a t) (c t) d) (bc : ∀t,PairCap (M t) (b t) (c t) d)
    (geometry : ∀ h : ℕ, ∃ J : ℕ, ∀g : ℕ, ∃ N : ℕ, ∀t, N ≤ sites (M t) (a t) (b t) (c t) →
      Nonempty (Issued p (M t) (a t) (b t) (c t) (K t) J h g)) :
    ∀ε : ℝ,0 < ε → ∃B : ℕ, ∀t, B ≤ sites (M t) (a t) (b t) (c t) →
      ((M t).card:ℝ)<ε*(sites (M t) (a t) (b t) (c t):ℝ)^2 := by
  classical
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  let n (t) := sites (M t) (a t) (b t) (c t)
  have hn (t) : (n t:ℝ)=(p t).A+(p t).B+(p t).C := (hm t).sites
  have cap (t) : (p t).Cap d := Table.cap (hm t) (ab t) (ac t) (bc t)
  have prep (δ : ℝ) (hδ : 0 < δ) (κ : ℝ) (hκ : 0 < κ) : ∃J : ℕ,∀ν : ℝ,0 < ν → ∃N : ℕ,
      ∀t,δ≤(p t).D → (N:ℝ)≤(p t).S → Nonempty (Prepared p t d J κ ν) := by
    obtain ⟨h,hh⟩ := exists_nat_ge (9*(d:ℝ)^2/(δ*κ))
    obtain ⟨J,list⟩ := geometry h
    refine ⟨J,fun ν hν => ?_⟩
    obtain ⟨g,hg⟩ := exists_nat_ge (9*(d:ℝ)^2/(δ*ν))
    obtain ⟨N,hN⟩ := list g
    refine ⟨d^2*N,fun t hD hS => ?_⟩
    have tbound : N≤n t := by
      have hp := ((p t).size_cap (cap t)).1
      push_cast at hS
      have := (le_of_mul_le_mul_left (hS.trans hp) (sq_pos_of_pos hdr)).trans (show (p t).A≤(n t:ℝ) by rw [hn]; have := (p t).bp; have := (p t).cp; linarith)
      exact_mod_cast this
    obtain ⟨L⟩ := hN t tbound
    exact L.chart.prepared p t (hm t) (ab t) (ac t) (bc t) L.fixed L.positions L.held L.short L.inside L.small
      (soften hδ hκ hD (cap t) (hn t) hh L.tight) (soften hδ hν hD (cap t) (hn t) hg L.sparse)
  intro ε hε
  obtain ⟨B,hB⟩ := PrefixConservation.sparse p hdr cap prep ε hε
  refine ⟨B,fun t ht => ?_⟩
  have nbig : (B:ℝ)≤n t := by exact_mod_cast ht
  have hmn : (p t).m=(M t).card := by unfold Profile.m; exact_mod_cast (hm t).mm
  rw [←hmn,show (AffinePrefix.sites (M t) (a t) (b t) (c t):ℝ)=(n t:ℝ) by rfl,hn]
  exact hB t (nbig.trans_eq (hn t))

end Erdos104.AffinePrefix
