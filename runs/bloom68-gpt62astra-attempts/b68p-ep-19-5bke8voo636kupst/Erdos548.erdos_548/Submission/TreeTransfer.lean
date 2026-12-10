import Mathlib

/-!
# A squarefree coefficient bound for embedding trees

Start a labelled tree embedding at a marked edge. The other host vertices are
ordered in two lists. To add a leaf, take the first neighbor of its parent in
the first list and set aside the skipped nonneighbors in a slot at the parent.
If no such neighbor exists, put the remaining first list into one more slot
at the failed parent. Rerooting the current tree there gives one slot per child
at every vertex. Write the root image, then in parent-first order each child's
slot followed by its image, then the second list. This permutation determines
the failed state: each child image is the first neighbor after its slot.

The proof below implements this accounting using generating series with
nonnegative coefficients. `F` represents an unrestricted list; `B` a list
of nonneighbors of a given vertex. `Model.first` splits a list at the first
neighbor, or records that the entire list consists of nonneighbors. The tree
recursion `tree_transfer` bounds the total loss by one unrestricted-list
coefficient per edge after the marked edge. In the squarefree multidegree
using all host vertices, the initial coefficient is `2e (n-1)!` and each
unit of loss is `n!`. A positive remaining coefficient supplies a graph
homomorphism in which each vertex is used at most once.
-/
namespace Erdos548.Transfer
noncomputable section
open scoped BigOperators

variable {R V : Type*} [CommSemiring R] [Fintype V]

def Below (a b : R) : Prop := ∃ d : R, a + d = b
local infix:50 " ≼ " => Below
lemma plusR (a d : R) : a ≼ a+d := ⟨d,rfl⟩
lemma reflR (a : R) : a ≼ a := ⟨0,add_zero _⟩
lemma trR {a b c : R} (h : a ≼ b) (g : b ≼ c) : a ≼ c := by
  obtain ⟨d,rfl⟩ := h; obtain ⟨e,rfl⟩ := g; exact ⟨d+e,(add_assoc ..).symm⟩
lemma addR {a b c d : R} (h : a ≼ b) (g : c ≼ d) : a+c ≼ b+d := by
  obtain ⟨x,rfl⟩ := h; obtain ⟨y,rfl⟩ := g; exact ⟨x+y,by ac_rfl⟩
lemma mulR {a b : R} (h : a ≼ b) (c : R) : a*c ≼ b*c := by
  obtain ⟨d,rfl⟩ := h; exact ⟨d*c,(add_mul ..).symm⟩
lemma sumR {a b : V → R} (h : ∀ v, a v ≼ b v) : ∑ v, a v ≼ ∑ v, b v := by
  classical
  choose d hd using h
  exact ⟨∑ v,d v, by simp [← Finset.sum_add_distrib,hd]⟩

structure Model (V R : Type*) [Fintype V] [CommSemiring R] where
  z : V → R
  F : R
  w : Bool → V → V → R
  B : Bool → V → R
  rev (s : Bool) (x y : V) : w s x y = w (!s) y x
  first (s : Bool) (x : V) : F = B s x + F * B s x * (∑ y,w s x y * z y)

inductive Tree where
  | pt
  | graft (u v : Tree) -- connect their roots, keeping the root of u
  deriving Inhabited

def edges : Tree → ℕ
  | .pt => 0
  | .graft u v => edges u + edges v + 1

variable (M : Model V R)
def m : Tree → Bool → V → R
  | .pt, _, _ => 1
  | .graft u v,s,x => m u s x * (M.B s x * ∑ y, M.w s x y * M.z y * m v (!s) y)

def Qop (s : Bool) (h : V → R) (x : V) : R :=
  ∑ y, M.w s x y * M.z y * (M.B (!s) y * h y)

def cost : Tree → Bool → V → R
  | .pt, _, _ => 0
  | .graft u v,s,x => cost u s x + m M u s x * (1+Qop M s (cost v (!s)) x)

lemma balance (t : Tree) (s : Bool) (x : V) :
    M.F = M.F * m M t s x + M.B s x * cost M t s x := by
  induction t generalizing s x with
  | pt => simp [m,cost]
  | graft u v hu hv =>
    have eqsum : M.F * (∑ y, M.w s x y * M.z y) =
        M.F * (∑ y, M.w s x y * M.z y * m M v (!s) y) + Qop M s (cost M v (!s)) x := by
      simp only [Qop, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      calc M.F * (M.w s x y * M.z y) = (M.F * m M v (!s) y + M.B (!s) y * cost M v (!s) y) * (M.w s x y * M.z y) := congrArg (· * _) (hv (!s) y)
        _ = _ := by ring
    have heq : M.F = M.F * (M.B s x * (∑ y, M.w s x y * M.z y * m M v (!s) y)) + M.B s x * (1 + Qop M s (cost M v (!s)) x) := calc
      _ = _ := M.first s x
      _ = M.B s x + M.B s x * (M.F * (∑ y, M.w s x y * M.z y)) := by ring
      _ = _ := by rw [eqsum]; ring
    calc M.F = M.F * m M u s x + M.B s x * cost M u s x := hu s x
      _ = _ := by conv_lhs => arg 1; arg 1; rw [heq]
                  simp only [m,cost]; ring

lemma capM (t : Tree) (s : Bool) (x : V) : M.F * m M t s x ≼ M.F :=
  ⟨_,(balance M t s x).symm⟩
lemma capB (s : Bool) (x : V) : M.F * M.B s x * (∑ y,M.w s x y * M.z y) ≼ M.F :=
  ⟨_,by rw [add_comm]; exact (M.first s x).symm⟩

def tot (h : V → R) : R := ∑ x, M.F * M.z x * h x
lemma tot_add (f g : V → R) : tot M (fun x => f x+g x) = tot M f + tot M g := by
  simp [tot,mul_add,Finset.sum_add_distrib]
lemma capProd (t : Tree) (s : Bool) (g : V → R) :
    tot M (fun x => m M t s x * g x) ≼ tot M g := by
  apply sumR; intro x
  convert mulR (capM M t s x) (M.z x * g x) using 1 <;> ring
lemma capQ (s : Bool) (g : V → R) : tot M (Qop M s g) ≼ tot M g := by
  unfold tot Qop
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sumR; intro y
  calc ∑ x, _ = (M.F * M.B (!s) y * (∑ x,M.w (!s) y x * M.z x)) * (M.z y * g y) := by
         simp only [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
         rw [M.rev s x y]; ring
       _ ≼ M.F * (M.z y * g y) := mulR (capB M (!s) y) _
       _ = _ := by ring

lemma cost_bound (t : Tree) (s : Bool) :
    tot M (cost M t s) ≼ (edges t : R) * tot M (fun _ => 1) := by
  induction t generalizing s with
  | pt => simp [cost,edges,tot,Below]
  | graft u v hu hv =>
    change tot M (fun x => cost M u s x + m M u s x * (1+Qop M s (cost M v (!s)) x)) ≼ _
    rw [tot_add]
    apply trR (addR (hu s) (capProd M u s (fun x => 1+Qop M s (cost M v (!s)) x)))
    rw [tot_add M (fun _ => 1)]
    have h := addR (reflR ((edges u : R)*tot M (fun _ => 1)))
      (addR (reflR (tot M (fun _ => 1))) (trR (capQ M s _) (hv (!s))))
    convert h using 1; simp [edges]; ring

/-- The two sides of a marked edge, with rooted trees grown from its endpoints. -/
def seed (s : Bool) (f g : V → R) : R :=
  ∑ x, ∑ y, M.F^2 * M.z x * M.w s x y * M.z y * f x * g y

lemma seed_swap (s : Bool) (f g : V → R) : seed M s f g = seed M (!s) g f := by
  unfold seed; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _; rw [M.rev s x y]; ring

lemma seed_one (s : Bool) (f : V → R) (v : Tree) :
    seed M s f (fun _ => 1) = seed M s f (m M v (!s)) + tot M (fun x => f x * Qop M s (cost M v (!s)) x) := by
  unfold seed tot Qop
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  calc _ = M.F * (M.F * m M v (!s) y + M.B (!s) y * cost M v (!s) y) * M.z x * M.w s x y * M.z y * f x := by rw [← balance M v (!s) y]; ring
       _ = _ := by ring

/-- Growing the two trees on a marked edge costs at most one unit per added edge. -/
theorem tree_transfer (u v : Tree) (s : Bool) :
    seed M s (fun _ => 1) (fun _ => 1) ≼
    seed M s (m M u s) (m M v (!s)) + ((edges u + edges v : ℕ) : R) * tot M (fun _ => 1) := by
  have h₁ : seed M s (fun _ => 1) (fun _ => 1) ≼ seed M s (m M u s) (fun _ => 1) + tot M (cost M u s) := by
    rw [seed_swap M s (fun _ => 1),seed_swap M s (m M u s),seed_one M (!s) (fun _ => 1) u]
    simp only [Bool.not_not,one_mul]
    exact addR (reflR _) (capQ M (!s) _)
  have h₂ : seed M s (m M u s) (fun _ => 1) ≼ seed M s (m M u s) (m M v (!s)) + tot M (cost M v (!s)) := by
    rw [seed_one M s (m M u s) v]
    exact addR (reflR _) (trR (capProd M u s _) (capQ M s _))
  apply trR h₁; apply trR (addR h₂ (reflR _))
  have h := addR (addR (reflR (seed M s (m M u s) (m M v (!s)))) (cost_bound M v (!s))) (cost_bound M u s)
  convert h using 1; push_cast; ring

end
end Erdos548.Transfer

/-! Concrete natural-coefficient model. A univariate parameter records degree, so that its
nth coefficient is just a finite polynomial on vertex labels. -/
namespace Erdos548.Transfer
noncomputable section
open scoped BigOperators PowerSeries
open PowerSeries

variable {P : Type*} [CommSemiring P]
def geom (a : P) : PowerSeries P := PowerSeries.mk (fun i => a^i)
def tick (a : P) : PowerSeries P := PowerSeries.C a * PowerSeries.X
lemma geom_eq (a : P) : geom a = 1 + geom a * tick a := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [geom,tick,← mul_assoc]
  | succ n => simp [geom,tick,← mul_assoc,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,pow_succ]
lemma geom_first [IsCancelAdd P] (a b : P) :
    geom (a+b) = geom a + geom (a+b) * geom a * tick b := by
  let F := geom (a+b); let B := geom a
  have h1 : F * B = B + F*B*tick a + F*B*tick b := by
    calc F * B = (1+F*tick (a+b)) * B := congrArg (· * _) (geom_eq (a+b))
      _ = _ := by simp only [tick,map_add]; ring
  have h2 : F * B = F + F*B*tick a := by
    calc F * B = F * (1+B*tick a) := congrArg (F * ·) (geom_eq a)
      _ = _ := by ring
  have h : F + F*B*tick a = (B+F*B*tick b) + F*B*tick a := calc
    _ = F*B := h2.symm
    _ = _ := h1
    _ = _ := by ac_rfl
  apply PowerSeries.ext; intro i
  have := congrArg (PowerSeries.coeff i) h
  simp only [map_add] at this
  exact add_right_cancel this

variable {V : Type*} [Fintype V]
abbrev Poly (V : Type*) := MvPolynomial V ℕ
abbrev Series (V : Type*) := PowerSeries (Poly V)
def Z (V : Type*) [Fintype V] : Poly V := ∑ y, MvPolynomial.X y
variable (G : SimpleGraph V)
open Classical in
def row (x : V) (b : Bool) : Poly V := ∑ y, if decide (G.Adj x y) == b then MvPolynomial.X y else 0
lemma split (x : V) : row G x false + row G x true = Z V := by
  classical
  unfold row Z; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
  by_cases h : G.Adj x y <;> simp [h]
open Classical in
def graphModel : Model V (Series V) where
  z x := tick (MvPolynomial.X x)
  F := geom (Z V)
  B _ x := geom (row G x false)
  w _ x y := if G.Adj x y then 1 else 0
  rev s x y := by rw [G.adj_comm x y]
  first s x := by
    have h : (∑ y, (if G.Adj x y then 1 else 0 : Series V) * tick (MvPolynomial.X y)) = tick (row G x true) := by
      unfold tick row; rw [map_sum,Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _
      by_cases h : G.Adj x y <;> simp [h]
    rw [h,← split G x]; exact geom_first _ _

omit [Fintype V] in
lemma below_coeff {a b : Series V} (h : Below a b) (n : ℕ) (d : V →₀ ℕ) :
    MvPolynomial.coeff d (PowerSeries.coeff n a) ≤ MvPolynomial.coeff d (PowerSeries.coeff n b) := by
  obtain ⟨w,rfl⟩ := h; simp [MvPolynomial.coeff_add]
end
end Erdos548.Transfer

/-! ## Coefficient of the squarefree host monomial -/
namespace Erdos548.Transfer
noncomputable section
open scoped PowerSeries BigOperators
variable {V : Type*}

open Classical in
def mask (s : Finset V) : V →₀ ℕ := Finsupp.indicator s fun _ _ => 1
@[simp] lemma mask_apply [DecidableEq V] (s : Finset V) (x : V) : mask s x = if x ∈ s then 1 else 0 := by
  classical
  simp [mask]
lemma mask_support (s : Finset V) : (mask s).support = s := by classical ext; simp
lemma mask_sum (s : Finset V) : (mask s).sum (fun _ n => n) = s.card := by
  classical
  simp only [Finsupp.sum, mask_support]; trans ∑ _ ∈ s, 1
  · apply Finset.sum_congr rfl; intro x h; simp [h]
  · simp
lemma mask_multi (s : Finset V) : (mask s).multinomial = s.card.factorial := by
  classical
  simp only [Finsupp.multinomial_eq,Nat.multinomial,mask_support]
  have e : ∑ i ∈ s, mask s i = s.card := by have := mask_sum s; simpa only [Finsupp.sum,mask_support] using this
  have t : ∏ i ∈ s, (mask s i).factorial = 1 := Finset.prod_eq_one (fun i hi => by simp [hi])
  rw [e,t,Nat.div_one]
lemma mask_add [DecidableEq V] (s : Finset V) (x : V) (h : x ∈ s) :
    mask (s.erase x) + Finsupp.single x 1 = mask s := by
  ext y; by_cases hy : x=y <;> simp_all [Ne.symm]
variable [Fintype V]
lemma pow_sqfree (s : Finset V) : MvPolynomial.coeff (mask s) ((Z V)^s.card) = s.card.factorial := by
  unfold Z; simp [MvPolynomial.coeff_sum_X_pow_of_fintype,mask_sum,mask_multi]

lemma coeff_two {x y : V} (h : x≠y) (d : ℕ) (hn : Fintype.card V = d+2) :
    MvPolynomial.coeff (mask Finset.univ) (Z V ^ d * MvPolynomial.X x * MvPolynomial.X y) = d.factorial := by
  classical
  let s := (Finset.univ : Finset V).erase y; let t := s.erase x
  have hx : x∈s := by simp [s,h]
  have hsc : s.card=d+1 := by simp [s,Finset.card_erase_of_mem,hn]
  have htc : t.card=d := by simp [t,Finset.card_erase_of_mem hx,hsc]
  have eq1 := mask_add (Finset.univ : Finset V) y (Finset.mem_univ y)
  have eq2 := mask_add s x hx
  rw [← eq1,MvPolynomial.coeff_mul_X]; change MvPolynomial.coeff (mask s) _ = _
  rw [← eq2,MvPolynomial.coeff_mul_X]; change MvPolynomial.coeff (mask t) _ = _
  rw [← htc, pow_sqfree]

variable (G : SimpleGraph V)
lemma tot_coeff (d : ℕ) (hn : Fintype.card V = d+2) :
    MvPolynomial.coeff (mask Finset.univ) (PowerSeries.coeff (d+2) (tot (graphModel G) (fun _=>1))) = (d+2).factorial := by
  have et : tot (graphModel G) (fun _ => 1) = geom (Z V) * tick (Z V) := by
    simp [tot,graphModel,Z,tick,Finset.sum_mul,Finset.mul_sum]
  have eh := congrArg (PowerSeries.coeff (d+2)) (geom_eq (Z V))
  simp [geom,PowerSeries.coeff_one] at eh
  change Z V ^ (d+2) = PowerSeries.coeff (d+2) (geom (Z V) * tick (Z V)) at eh
  rw [et,← eh, ← hn, ← Finset.card_univ, pow_sqfree]

omit [Fintype V] in
lemma geom_sq (a : Poly V) (d : ℕ) : PowerSeries.coeff d ((geom a)^2) = (d+1 : ℕ) • a^d := by
  rw [pow_two,PowerSeries.coeff_mul]; simp only [geom,PowerSeries.coeff_mk]
  calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, a^p.1 * a^p.2 = ∑ _ ∈ Finset.HasAntidiagonal.antidiagonal d, a^d := by
         apply Finset.sum_congr rfl; intro p hp; rw [← pow_add,Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
       _ = _ := by simp

lemma seed_coeff (d : ℕ) (hn : Fintype.card V = d+2) [DecidableRel G.Adj] :
    MvPolynomial.coeff (mask Finset.univ) (PowerSeries.coeff (d+2) (seed (graphModel G) false (fun _=>1) (fun _=>1))) = G.edgeFinset.card*2*(d+1).factorial := by
  classical
  have term (x y : V) (h : G.Adj x y) :
      MvPolynomial.coeff (mask Finset.univ) (PowerSeries.coeff (d+2) ((geom (Z V))^2 * tick (MvPolynomial.X x) * tick (MvPolynomial.X y))) = (d+1).factorial := by
    let p := (Z V)^d
    have eqp : (geom (Z V))^2 * tick (MvPolynomial.X x) * tick (MvPolynomial.X y) = ((geom (Z V))^2 * PowerSeries.C (MvPolynomial.X x) * PowerSeries.C (MvPolynomial.X y)) * PowerSeries.X^2 := by unfold tick; ring
    rw [eqp,PowerSeries.coeff_mul_X_pow,PowerSeries.coeff_mul_C,PowerSeries.coeff_mul_C,geom_sq, smul_mul_assoc, smul_mul_assoc]
    rw [MvPolynomial.coeff_smul,coeff_two h.ne d hn,Nat.factorial_succ]; rfl
  unfold seed; simp only [map_sum,MvPolynomial.coeff_sum]
  calc ∑ x, ∑ y, _ = ∑ x, G.degree x * (d+1).factorial := by
         apply Finset.sum_congr rfl; intro x _
         calc _ = ∑ y, if G.Adj x y then (d+1).factorial else 0 := by
                apply Finset.sum_congr rfl; intro y _
                by_cases h : G.Adj x y
                · simpa only [graphModel,h,if_true,mul_one] using term x y h
                · simp [graphModel,h]
              _ = _ := by rw [← Finset.sum_filter]; simp [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
       _ = _ := by rw [← Finset.sum_mul,G.sum_degrees_eq_twice_card_edges]; ring

lemma positive_seed [DecidableRel G.Adj] (u v : Tree) (d : ℕ) (hn : Fintype.card V = d+2)
    (h : (edges u + edges v)*(d+2) < G.edgeFinset.card*2) :
    0 < MvPolynomial.coeff (mask Finset.univ) (PowerSeries.coeff (d+2)
      (seed (graphModel G) false (m (graphModel G) u false) (m (graphModel G) v true))) := by
  let M := graphModel G
  have z := below_coeff (tree_transfer M u v false) (d+2) (mask Finset.univ)
  rw [← nsmul_eq_mul] at z
  simp only [map_add,map_nsmul,MvPolynomial.coeff_add,MvPolynomial.coeff_smul] at z
  dsimp only [M] at z
  rw [seed_coeff G d hn,tot_coeff G d hn] at z
  simp only [Bool.not_false,nsmul_eq_mul,Nat.cast_id] at z
  rw [Nat.factorial_succ (d+1)] at z
  have h' := Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos (d+1))
  nlinarith
end
end Erdos548.Transfer

/-! ## Representation of finite trees by grafts -/
namespace Erdos548.Transfer
noncomputable section
namespace Tree

abbrev Pos : Tree → Type
  | .pt => Unit
  | .graft u v => Pos u ⊕ Pos v

def root : (t : Tree) → Pos t
  | .pt => ()
  | .graft u _ => Sum.inl (root u)

def E : (t : Tree) → Pos t → Pos t → Prop
  | .pt,_,_ => False
  | .graft u _,.inl a,.inl b => E u a b
  | .graft _ v,.inr a,.inr b => E v a b
  | .graft u v,.inl a,.inr b => a=root u ∧ b=root v
  | .graft u v,.inr a,.inl b => a=root v ∧ b=root u

lemma sym {t : Tree} {a b : Pos t} (h : E t a b) : E t b a := by
  induction t with
  | pt => exact h.elim
  | graft u v hu hv => cases a <;> cases b <;> first | exact hu h | exact hv h | exact h.symm

structure AddAt (t : Tree) (a : Pos t) where
  t' : Tree
  old : Pos t ↪ Pos t'
  leaf : Pos t'
  fresh : ∀ x, old x ≠ leaf
  size : edges t' = edges t+1
  keepRoot : old (root t) = root t'
  keepE : ∀ x y, E t x y → E t' (old x) (old y)
  link : E t' (old a) leaf

/-- Insert a genuinely new leaf at any position of the rooted syntax. -/
def insert : (t : Tree) → (a : Pos t) → AddAt t a
  | .pt, a => {
        t' := .graft .pt .pt, old := ⟨Sum.inl, Sum.inl_injective⟩, leaf := Sum.inr (),
        fresh := by intro x h; cases h
        size := rfl, keepRoot := rfl, keepE := by intro x y h; exact h.elim,
        link := ⟨Subsingleton.elim ..,rfl⟩ }
  | .graft u v,.inl a =>
    let i := insert u a
    { t' := .graft i.t' v, old := i.old.sumMap (Function.Embedding.refl _), leaf := Sum.inl i.leaf,
      fresh := by rintro (x|y) h; exact i.fresh x (Sum.inl.inj h); cases h
      size := by simp [edges,i.size]; omega,
      keepRoot := congrArg Sum.inl i.keepRoot,
      keepE := by
        rintro (x|x) (y|y) h
        · exact i.keepE _ _ h
        · exact ⟨(congrArg i.old h.1).trans i.keepRoot,h.2⟩
        · exact ⟨h.1,(congrArg i.old h.2).trans i.keepRoot⟩
        · exact h
      link := i.link }
  | .graft u v,.inr a =>
    let i := insert v a
    { t' := .graft u i.t', old := (Function.Embedding.refl _).sumMap i.old, leaf := Sum.inr i.leaf,
      fresh := by rintro (x|y) h; cases h; exact i.fresh y (Sum.inr.inj h)
      size := by simp [edges,i.size]; omega,
      keepRoot := rfl,
      keepE := by
        rintro (x|x) (y|y) h
        · exact h
        · exact ⟨h.1,(congrArg i.old h.2).trans i.keepRoot⟩
        · exact ⟨(congrArg i.old h.1).trans i.keepRoot,h.2⟩
        · exact i.keepE _ _ h
      link := i.link }

open SimpleGraph
/-- A finite mathlib tree maps injectively and edge-preservingly into a graft expression with
exactly its own number of vertices. Construct it by reinserting leaves. -/
theorem represent {A : Type*} [Fintype A] (T : SimpleGraph A) (ht : T.IsTree) :
    ∃ t : Tree, edges t+1 = Fintype.card A ∧ ∃ f : A ↪ Pos t, ∀ x y, T.Adj x y → E t (f x) (f y) := by
  classical
  induction h : Fintype.card A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    have := ht.connected.nonempty
    cases subsingleton_or_nontrivial A with
    | inl hsub =>
      let f : A ↪ Pos .pt := ⟨fun _ => (),fun _ _ _ => Subsingleton.elim ..⟩
      exact ⟨.pt, by let _ : Unique A := uniqueOfSubsingleton (Classical.choice ‹Nonempty A›); simp [edges,← h], f,fun x y hxy => False.elim (hxy.ne (Subsingleton.elim ..))⟩
    | inr hnt =>
      obtain ⟨l,hl⟩ := ht.exists_vert_degree_one_of_nontrivial
      obtain ⟨p,hp,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
      let S := T.induce ({l}ᶜ : Set A)
      have hs : S.IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hl,ht.isAcyclic.induce _⟩
      have hn : Fintype.card ({l}ᶜ : Set A) = n-1 := by
        change Fintype.card {x : A // ¬x = l} = _
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,h]
      have hpos : 1<n := h ▸ Fintype.one_lt_card
      obtain ⟨t,he,f,hf⟩ := ih (n-1) (by omega) S hs hn
      let P : ({l}ᶜ : Set A) := ⟨p,hp.ne.symm⟩
      let i := insert t (f P)
      let g (a : A) : Pos i.t' := if h : a=l then i.leaf else i.old (f ⟨a,h⟩)
      have ginj : Function.Injective g := by
        intro a b hab
        by_cases ha : a=l <;> by_cases hb : b=l <;> simp [g,ha,hb,i.fresh,Ne.symm (i.fresh _)] at hab ⊢
        exact congrArg Subtype.val hab
      refine ⟨i.t', by have := i.size; omega, ⟨g,ginj⟩,?_⟩
      intro a b hab
      by_cases ha : a=l
      · subst a
        have hb := hu b hab; subst b
        simpa [g,hp.ne.symm,P] using (sym i.link)
      · by_cases hb : b=l
        · subst b
          have hh := hu a hab.symm; subst a
          simpa [g,hp.ne.symm,P] using i.link
        · simpa [g,ha,hb] using i.keepE _ _ (hf ⟨a,ha⟩ ⟨b,hb⟩ hab)

end Tree
end
end Erdos548.Transfer

/-! ## Recovering vertex-disjoint images from a squarefree coefficient -/
namespace Erdos548.Transfer
noncomputable section
open scoped BigOperators PowerSeries
variable {V : Type*}

/-- Multidegrees occurring somewhere in the auxiliary univariate series. -/
def Occ (d : V →₀ ℕ) (p : Series V) : Prop := ∃ n, MvPolynomial.coeff d (PowerSeries.coeff n p) ≠ 0
lemma not_occ_zero (d : V →₀ ℕ) : ¬ Occ d (0 : Series V) := by simp [Occ]
lemma occ_sum {A : Type*} [Fintype A] {p : A → Series V} {d : V →₀ ℕ} (h : Occ d (∑ x,p x)) : ∃ x, Occ d (p x) := by
  obtain ⟨n,h⟩ := h
  simp only [map_sum,MvPolynomial.coeff_sum] at h
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x,n,hx⟩
lemma occ_mul {p q : Series V} {d : V →₀ ℕ} (h : Occ d (p*q)) :
    ∃ i j : V →₀ ℕ, i+j=d ∧ Occ i p ∧ Occ j q := by
  classical
  obtain ⟨n,h⟩ := h
  rw [PowerSeries.coeff_mul,MvPolynomial.coeff_sum] at h
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_mul] at hk
  obtain ⟨a,ha,hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact ⟨a.1,a.2,Finset.HasAntidiagonal.mem_antidiagonal.mp ha,⟨k.1,left_ne_zero_of_mul hpos⟩,⟨k.2,right_ne_zero_of_mul hpos⟩⟩
lemma occ_tick {d : V →₀ ℕ} (x : V) (h : Occ d (tick (MvPolynomial.X x))) : d = Finsupp.single x 1 := by
  classical
  obtain ⟨n,h⟩ := h
  by_contra hn
  cases n with
  | zero => simp [tick] at h
  | succ n => cases n <;> simp [tick,PowerSeries.coeff_succ_mul_X,MvPolynomial.coeff_X,Ne.symm hn] at h

namespace Tree
variable (G : SimpleGraph V)
def Valid (t : Tree) (f : Pos t → V) := ∀ a b, E t a b → G.Adj (f a) (f b)
def rest : (t : Tree) → (Pos t → V) → (V →₀ ℕ)
  | .pt,_ => 0
  | .graft u v,f => rest u (fun a => f (.inl a)) + Finsupp.single (f (.inr (root v))) 1 + rest v (fun a => f (.inr a))
def load (t : Tree) (f : Pos t → V) : V →₀ ℕ := Finsupp.single (f (root t)) 1 + rest t f
lemma load_graft (u v : Tree) (f : Pos (u.graft v) → V) :
    load (u.graft v) f = load u (fun a=>f (.inl a)) + load v (fun a=>f (.inr a)) := by
  simp only [load,root,rest]; ac_rfl
lemma load_at (t : Tree) (f : Pos t → V) (a : Pos t) : 1 ≤ load t f (f a) := by
  induction t with
  | pt => cases a; simp [load,root,rest]
  | graft u v hu hv =>
    rw [load_graft,Finsupp.add_apply]; cases a with
    | inl a => exact (hu _ a).trans (Nat.le_add_right ..)
    | inr a => exact (hv _ a).trans (Nat.le_add_left ..)
lemma inj_of_load (t : Tree) (f : Pos t → V) (h : ∀ x, load t f x ≤ 1) : Function.Injective f := by
  induction t with
  | pt => exact fun a b _ => Subsingleton.elim ..
  | graft u v hu hv =>
    simp_rw [load_graft,Finsupp.add_apply] at h
    have U := hu (fun a=>f (.inl a)) (fun x => (Nat.le_add_right ..).trans (h x))
    have W := hv (fun a=>f (.inr a)) (fun x => (Nat.le_add_left ..).trans (h x))
    have dis (a : Pos u) (b : Pos v) : f (.inl a) ≠ f (.inr b) := by
      intro hab
      have e1 := load_at u (fun a=>f (.inl a)) a
      have e2 := load_at v (fun b=>f (.inr b)) b
      rw [← hab] at e2; specialize h (f (.inl a)); omega
    rintro (a|a) (b|b) hxy
    · exact congrArg Sum.inl (U hxy)
    · exact False.elim (dis a b hxy)
    · exact False.elim (dis b a hxy.symm)
    · exact congrArg Sum.inr (W hxy)

lemma valid_graft {u v : Tree} {f : Pos u→V} {g : Pos v→V}
    (hf : Valid G u f) (hg : Valid G v g) (e : G.Adj (f (root u)) (g (root v))) : Valid G (u.graft v) (Sum.elim f g) := by
  rintro (a|a) (b|b) hab
  · exact hf _ _ hab
  · obtain ⟨rfl,rfl⟩ := hab; exact e
  · obtain ⟨rfl,rfl⟩ := hab; exact e.symm
  · exact hg _ _ hab

variable [Fintype V]
lemma extract_m (t : Tree) (s : Bool) (x : V) (d : V →₀ ℕ)
    (h : Occ d (m (graphModel G) t s x)) :
    ∃ f : Pos t → V, f (root t) = x ∧ Valid G t f ∧ rest t f ≤ d := by
  classical
  induction t generalizing d s x with
  | pt => exact ⟨fun _ => x,rfl,(fun _ _ h => h.elim),zero_le⟩
  | graft u v hu hv =>
    obtain ⟨a,r,ed,ha,hr⟩ := occ_mul h
    obtain ⟨b,c,er,_,hc⟩ := occ_mul hr
    obtain ⟨y,hy⟩ := occ_sum hc
    have adj : G.Adj x y := by
      by_contra hnot
      apply not_occ_zero c
      simpa only [graphModel,hnot,if_false,zero_mul] using hy
    change Occ c (((if G.Adj x y then 1 else 0) * tick (MvPolynomial.X y)) * m (graphModel G) v (!s) y) at hy
    rw [if_pos adj,one_mul] at hy
    obtain ⟨z,w,ec,hz,hw⟩ := occ_mul hy
    have ez := occ_tick y hz
    obtain ⟨f,ex,ef,hf⟩ := hu s x a ha
    obtain ⟨g,ey,eg,hg⟩ := hv (!s) y w hw
    refine ⟨Sum.elim f g,ex,valid_graft G ef eg (ex ▸ ey ▸ adj),?_⟩
    change rest u f + Finsupp.single (g (root v)) 1 + rest v g ≤ d
    rw [ey,← ez,← ed,← er,← ec]
    intro j; have hf' := hf j; have hg' := hg j
    simp only [Finsupp.add_apply]; omega

lemma extract_branch (t : Tree) (s : Bool) (x : V) (d : V →₀ ℕ)
    (h : Occ d ((graphModel G).z x * m (graphModel G) t s x)) :
    ∃ f : Pos t → V, f (root t) = x ∧ Valid G t f ∧ load t f ≤ d := by
  obtain ⟨a,b,rfl,ha,hb⟩ := occ_mul h
  obtain ⟨f,ex,ef,hf⟩ := extract_m G t s x b hb
  refine ⟨f,ex,ef,?_⟩; rw [load,ex,← occ_tick x ha]; exact add_le_add le_rfl hf

lemma extract_seed (u v : Tree) (d : V →₀ ℕ)
    (h : Occ d (seed (graphModel G) false (m (graphModel G) u false) (m (graphModel G) v true))) :
    ∃ f : Pos (u.graft v) → V, Valid G (u.graft v) f ∧ load (u.graft v) f ≤ d := by
  classical
  let M := graphModel G
  obtain ⟨x,hx⟩ := occ_sum h
  obtain ⟨y,hy⟩ := occ_sum hx
  have adj : G.Adj x y := by
    by_contra hnot; apply not_occ_zero d
    simpa only [graphModel,hnot,if_false,mul_zero,zero_mul] using hy
  have he : M.w false x y = 1 := by simp [M,graphModel,adj]
  change Occ d (M.F^2 * M.z x * M.w false x y * M.z y * m M u false x * m M v true y) at hy
  rw [he,mul_one] at hy
  have heq : M.F^2 * M.z x * M.z y * m M u false x * m M v true y = M.F^2 * ((M.z x * m M u false x)*(M.z y * m M v true y)) := by ring
  rw [heq] at hy
  obtain ⟨a,b,ed,_,hb⟩ := occ_mul hy
  obtain ⟨c,e,eb,hc,he⟩ := occ_mul hb
  obtain ⟨f,ex,ef,hf⟩ := extract_branch G u false x c hc
  obtain ⟨g,ey,eg,hg⟩ := extract_branch G v true y e he
  refine ⟨Sum.elim f g,valid_graft G ef eg (ex ▸ ey ▸ adj),?_⟩
  rw [load_graft,← ed,← eb]
  exact (add_le_add hf hg).trans le_add_self
end Tree
end
end Erdos548.Transfer

/-! ## The strict edge threshold -/
namespace Erdos548.Transfer
open SimpleGraph

theorem strict_erdos_sos (n k : ℕ) (hk : k+1 ≤ n) (G : SimpleGraph (Fin n))
    (h : ((k : ℚ)-1)*n < 2*(G.edgeSet.ncard : ℚ)) (T : SimpleGraph (Fin (k+1)))
    (hT : T.IsTree) : T.IsContained G := by
  classical
  obtain ⟨t,he,f,hf⟩ := Tree.represent T hT
  rw [Fintype.card_fin] at he
  cases t with
  | pt =>
    have hk0 : k=0 := by simpa [edges] using he.symm
    subst k
    have hb : T = ⊥ := eq_bot_iff_forall_not_adj.mpr fun x y hxy => hxy.ne (Subsingleton.elim (α := Fin 1) x y)
    rw [hb,bot_isContained_iff_card_le]; simpa using hk
  | graft u v =>
    have ek : k = edges u + edges v + 1 := Nat.add_right_cancel he.symm
    obtain ⟨d,hd⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
    subst n
    have ha : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    rw [ha,ek] at h
    push_cast at h
    have hdens : ((edges u + edges v)*(d+2) : ℕ) < G.edgeFinset.card*2 := by
      exact_mod_cast (show ((edges u : ℚ)+edges v)*(d+2) < (G.edgeFinset.card : ℚ)*2 by linarith)
    have hz := positive_seed G u v d (Fintype.card_fin _) hdens
    obtain ⟨g,hg,hload⟩ := Tree.extract_seed G u v _ ⟨_,Nat.ne_of_gt hz⟩
    have hginj := Tree.inj_of_load _ g (fun x => (hload x).trans (by simp))
    exact ⟨⟨⟨fun a => g (f a), fun hxy => hg _ _ (hf _ _ hxy)⟩,hginj.comp f.injective⟩⟩

end Erdos548.Transfer
