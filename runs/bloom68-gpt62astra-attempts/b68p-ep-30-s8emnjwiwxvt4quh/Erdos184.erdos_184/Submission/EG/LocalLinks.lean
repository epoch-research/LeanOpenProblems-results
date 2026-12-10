import Submission.EG.LocalSelect

/-! # The two turns incident with a candidate bridge -/
namespace EG184.Local
open Finset SimpleGraph
variable {V : Type*} [Fintype V]

open Classical in
noncomputable def arrows (G : SimpleGraph V) (x : V → ℕ) (d : V → V → Bool) (l b c : ℕ) : Finset (V×V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ d e.1 e.2 = true ∧ cell x l e.1 = b ∧ cell x l e.2 = c

theorem mem_arrows {G : SimpleGraph V} {x : V → ℕ} {d : V → V → Bool} {l b c : ℕ} {e : V×V} :
    e ∈ arrows G x d l b c ↔ G.Adj e.1 e.2 ∧ d e.1 e.2 = true ∧ cell x l e.1 = b ∧ cell x l e.2 = c := by
  classical simp [arrows]

noncomputable abbrev candidates (G : SimpleGraph V) (x : V → ℕ) (d : V → V → Bool) (l a : ℕ) :=
  arrows G x d l (2*a) (2*a+1)
noncomputable abbrev reverseUnits (G : SimpleGraph V) (x : V → ℕ) (d : V → V → Bool) (l a : ℕ) :=
  arrows G x d l (2*a+1) (2*a)

def tight (skip : V → Option V) (e : V×V) := skip e.1 ≠ some e.2 ∧ skip e.2 ≠ some e.1
open Classical in
noncomputable def live (G : SimpleGraph V) (x : V → ℕ) (d : V → V → Bool) (l a : ℕ) (skip : V → Option V) :=
  (candidates G x d l a).filter (tight skip)

/-- The two possible directions exhaust the cut. -/
theorem partition_cut (G : SimpleGraph V) (x : V → ℕ) (d : V → V → Bool) (l a : ℕ) :
    (candidates G x d l a).val + (reverseUnits G x d l a).val = (cutArcs G x d l a).val := by
  classical
  let S := cutArcs G x d l a
  let P (e : V×V) := cell x l e.1 = 2*a
  have h₁ : S.filter P = candidates G x d l a := by
    ext e; simp only [S,P,cutArcs,candidates,mem_filter,mem_univ,true_and,mem_arrows,Across,parent_cell]
    constructor
    · rintro ⟨⟨ha,hd,⟨hp,hn⟩,hc⟩,hl⟩; exact ⟨ha,hd,by omega,by omega⟩
    · rintro ⟨ha,hd,hl,hr⟩; exact ⟨⟨ha,hd,⟨by omega,by omega⟩,by omega⟩,by omega⟩
  have h₂ : S.filter (fun e => ¬P e) = reverseUnits G x d l a := by
    ext e; simp only [S,P,cutArcs,reverseUnits,mem_filter,mem_univ,true_and,mem_arrows,Across,parent_cell]
    constructor
    · rintro ⟨⟨ha,hd,⟨hp,hn⟩,hc⟩,hl⟩; exact ⟨ha,hd,by omega,by omega⟩
    · rintro ⟨ha,hd,hl,hr⟩; exact ⟨⟨ha,hd,⟨by omega,by omega⟩,by omega⟩,by omega⟩
  rw [← h₁,← h₂,filter_val,filter_val]; exact Multiset.filter_add_not P _

open Classical in
noncomputable def endsOf (e : V×V) : Finset V := {e.1,e.2}

def linkLen (x : V → ℕ) (l : ℕ) (b c : V×V) := 2*(circ x l b.1 c.1 + circ x l b.2 c.2)

open Classical in
/-- Two injective port assignments, with the geometry and the normalized weight bound. -/
structure Links (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (A B : Finset (V×V)) where
  pre : A → B
  post : A → B
  pre_inj : Function.Injective pre
  post_inj : Function.Injective post
  src : ∀ e, (pre e).val.2 = e.val.1
  dst : ∀ e, (post e).val.1 = e.val.2
  posR : ∀ e, 0 < circ x l (pre e).val.1 (post e).val.1
  posL : ∀ e, 0 < circ x l (pre e).val.2 (post e).val.2
  load : ∀ v, (∑ e : A, if v ∈ endsOf e.val then (linkLen x l (pre e).val (post e).val : ℝ)/(2:ℝ)^l else 0) ≤
    4*(2 + bill G x l v)

omit [Fintype V] in
private theorem fiber_inj {n : V → ℕ} (f : ∀ v, Fin (n v) → V) (h : ∀ v, Function.Injective (f v)) :
    Function.Injective (fun q : Σ v, Fin (n v) => (q.1,f q.1 q.2)) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ he
  obtain rfl : u = v := congrArg Prod.fst he
  obtain rfl : i = j := h u (congrArg Prod.snd he)
  rfl

/-- Fit the live candidates between reverse units using the cyclic shift at each pivot. -/
theorem links_nonempty (G : SimpleGraph V) (x : V → ℕ) (d : V → V → Bool)
    (hsym : ∀ u v, G.Adj u v → d v u = !(d u v)) (l a : ℕ) (skip : V → Option V)
    (W : ∀ u, Turns G x l u skip d) : Nonempty (Links G x l (live G x d l a skip) (reverseUnits G x d l a)) := by
  classical
  let A := live G x d l a skip
  let B := reverseUnits G x d l a
  let L (e : A) := e.val.1
  let R (e : A) := e.val.2
  have mem (e : A) := mem_arrows.mp ((mem_filter (s := candidates G x d l a)).mp e.property).1
  have loose (e : A) : tight skip e.val := (mem_filter.mp e.property).2
  have cross (e : A) : Across x l (L e) (R e) := by
    have h := mem e
    simp only [Across,parent_cell,L,R]; omega
  have hm (e : A) : R e ∈ group G x l (L e) := (mem_group ..).mpr ⟨(mem e).1,cross e⟩
  have hm' (e : A) : L e ∈ group G x l (R e) := (mem_group ..).mpr ⟨(mem e).1.symm,across_symm (cross e)⟩
  have dir (e : A) : d (R e) (L e) = false := by rw [hsym _ _ (mem e).1]; simp [(mem e).2.1]
  choose j hj using fun e : A => (W (L e)).out_all _ (hm e) (loose e).1 (mem e).2.1
  choose k hk using fun e : A => (W (R e)).inc_all _ (hm' e) (loose e).2 (dir e)
  let Q := Σ u, Fin (W u).n
  let inN (q : Q) := (W q.1).inc q.2
  let outN (q : Q) := (W q.1).out q.2
  let leftKey (e : A) : Q := ⟨L e,j e⟩
  let rightKey (e : A) : Q := ⟨R e,k e⟩
  have heL (e : A) : outN (leftKey e) = R e := hj e
  have heR (e : A) : inN (rightKey e) = L e := hk e
  have left_inj : Function.Injective leftKey := by
    intro e f h; apply Subtype.ext
    exact Prod.ext (congrArg Sigma.fst h) ((heL e).symm.trans ((congrArg outN h).trans (heL f)))
  have right_inj : Function.Injective rightKey := by
    intro e f h; apply Subtype.ext
    exact Prod.ext ((heR e).symm.trans ((congrArg inN h).trans (heR f))) (congrArg Sigma.fst h)
  let pre (e : A) : B := ⟨(inN (leftKey e),L e),by
    have hh := (W (L e)).inc_mem (j e)
    have hadj := ((mem_group ..).mp hh).1
    apply mem_arrows.mpr
    refine ⟨hadj.symm,?_,(same_group_cell hh (hm e)).trans (mem e).2.2.2,(mem e).2.2.1⟩
    change d ((W (L e)).inc (j e)) (L e) = true
    rw [hsym _ _ hadj,(W _).inc_dir]; rfl⟩
  let post (e : A) : B := ⟨(R e,outN (rightKey e)),by
    have hh := (W (R e)).out_mem (k e)
    exact mem_arrows.mpr ⟨((mem_group ..).mp hh).1,(W _).out_dir _,(mem e).2.2.2,
      (same_group_cell hh (hm' e)).trans (mem e).2.2.1⟩⟩
  have hi : Function.Injective pre := by
    intro e f he
    apply left_inj; apply fiber_inj (fun u => (W u).inc) (fun u => (W u).inc_inj)
    exact congrArg (fun b : B => b.val.swap) he
  have ho : Function.Injective post := by
    intro e f he
    apply right_inj; apply fiber_inj (fun u => (W u).out) (fun u => (W u).out_inj)
    exact congrArg Subtype.val he
  let dist (q : Q) := circ x l (inN q) (outN q)
  have lR (e : A) : circ x l (pre e).val.1 (post e).val.1 = dist (leftKey e) := by
    change circ x l _ (R e) = circ x l _ _; rw [heL]
  have lL (e : A) : circ x l (pre e).val.2 (post e).val.2 = dist (rightKey e) := by
    change circ x l (L e) _ = circ x l _ _; rw [heR]
  have pos (q : Q) : 0 < dist q := (W q.1).pos q.2
  refine ⟨⟨pre,post,hi,ho,fun _ => rfl,fun _ => rfl,fun e => lR e ▸ pos _,fun e => lL e ▸ pos _,?_⟩⟩
  intro v
  let Wt (q : Q) := (dist q : ℝ)/(2:ℝ)^l
  let g (N : Q → V) (q : Q) := if v ∈ ({q.1,N q} : Finset V) then Wt q else 0
  have nn (N q) : 0 ≤ g N q := by dsimp [g,Wt]; split <;> positivity
  have cL := (sum_inject_le leftKey left_inj (g outN) (nn _)).trans
    (turn_load W (fun u => (W u).out) (fun u => (W u).out_inj) (fun u => (W u).out_mem) (fun u => (W u).back) v)
  have cR := (sum_inject_le rightKey right_inj (g inN) (nn _)).trans
    (turn_load W (fun u => (W u).inc) (fun u => (W u).inc_inj) (fun u => (W u).inc_mem) (fun u => (W u).fwd) v)
  have hhL (e : A) : ({(leftKey e).1, outN (leftKey e)} : Finset V) = endsOf e.val := by rw [heL]; rfl
  have hhR (e : A) : ({(rightKey e).1, inN (rightKey e)} : Finset V) = endsOf e.val := by rw [heR]; exact pair_comm ..
  calc
    _ = ∑ e : A, 2*(g outN (leftKey e) + g inN (rightKey e)) := by
      apply sum_congr rfl; intro e _
      simp only [g,hhL,hhR,linkLen,lR,lL,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Wt]
      split <;> ring
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; linarith

end EG184.Local
