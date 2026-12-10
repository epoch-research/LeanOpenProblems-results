import Submission.Upper.MiddleCount
import Submission.Upper.MiddlePrune

/-! # From supported paths to multidegrees of actual star states

Write the support length as `b+3`: the middle has `b+1` edges. Neither
multiplicity of a rich packing nor a choice of a lifting path is counted. -/

namespace Erdos571.Local.Middle
open Finset SimpleGraph Batch

variable {V : Type*} {G : SimpleGraph V} {b m k Q t : ℕ}

/-- Reverse the physical middle, with all its ordered positions. -/
def backwards (p : Segment G m) : Segment G m := Segment.ofSeq (fun i ↦ p.get (m-i))
  (fun i hi j hj e ↦ by have := Segment.inj (Nat.sub_le m i) (Nat.sub_le m j) e; omega)
  (fun i hi ↦ by simpa only [show m-(i+1)+1 = m-i by omega] using
    (p.adj (a := m-(i+1)) (by omega)).symm)

@[simp] theorem backwards_get (p : Segment G m) {i : ℕ} (hi : i ≤ m) :
    (backwards p).get i = p.get (m-i) := Segment.get_ofSeq hi

@[simp] theorem backwards_twice (p : Segment G m) : backwards (backwards p) = p := by
  apply Bounce.segment_ext; intro i hi
  simp [hi,Nat.sub_sub_self hi]

lemma rich_reverse {x y : V} (h : RichEnds G k Q x y) : RichEnds G k Q y x := by
  obtain ⟨p,ends,sep⟩ := h
  exact ⟨fun i ↦ backwards (p i),fun i ↦ by simpa using (ends i).symm,
    fun i j ne a ha ha' d hd hd' ↦ by
      rw [backwards_get _ ha'.le,backwards_get _ hd'.le]
      exact sep i j ne _ (by omega) (by omega) _ (by omega) (by omega)⟩

abbrev Star (V : Type*) (t : ℕ) := Σ _ : V, Fin t → V
abbrev Witness (G : SimpleGraph V) (b t : ℕ) := Row (Segment G (b+1)) V t

def src (e : Witness G b t) : Star V t := ⟨e.1.get 0,e.2.2⟩
def dst (e : Witness G b t) : Star V t := ⟨e.1.get (b+1),e.2.1⟩
def flip (e : Witness G b t) : Witness G b t := ⟨backwards e.1,e.2.2,e.2.1⟩

@[simp] lemma flip_twice (e : Witness G b t) : flip (flip e) = e := by simp [flip]
@[simp] lemma src_flip (e : Witness G b t) : src (flip e) = dst e := by simp [src,dst,flip]

variable [Fintype V] [DecidableRel G.Adj]

noncomputable def transitions (G : SimpleGraph V) [DecidableRel G.Adj]
    (b t : ℕ) (R : V → V → Prop) :=
  rows (@univ (Segment G (b+1)) (Fintype.ofFinite _))
    (fun p ↦ G.neighborFinset (p.get 0)) (fun p ↦ G.neighborFinset (p.get (b+1))) (fun _ ↦ R) t

@[simp] lemma mem_transitions {R : V → V → Prop} {e : Witness G b t} :
    e ∈ transitions G b t R ↔ (∀ i, G.Adj (dst e).1 ((dst e).2 i)) ∧
    (∀ i, G.Adj (src e).1 ((src e).2 i)) ∧ ∀ i j, R ((src e).2 i) ((dst e).2 j) := by
  classical simp [transitions,dst,src]

private lemma flip_mem {R : V → V → Prop} (sym : ∀ {x y}, R x y → R y x)
    {e : Witness G b t} (he : e ∈ transitions G b t R) : flip e ∈ transitions G b t R := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_transitions.mp he
  have hd : dst (flip e) = src e := by simp [dst,src,flip]
  rw [mem_transitions,hd,src_flip]; exact ⟨h₂,h₁,fun i j ↦ sym (h₃ j i)⟩

private def strip (p : Segment G (b+3)) : Σ _ : Segment G (b+1), Σ _ : V, V :=
  ⟨p.slice 1 (b+1) (by omega),p.get 0,p.get (b+3)⟩

omit [Fintype V] [DecidableRel G.Adj] in
private lemma strip_injective : Function.Injective (strip (G := G) (b := b)) := by
  intro p q eq
  have middle := congrArg Sigma.fst eq
  have first := congrArg (fun e : Σ _ : Segment G (b+1), Σ _ : V, V ↦ e.2.1) eq
  have last := congrArg (fun e : Σ _ : Segment G (b+1), Σ _ : V, V ↦ e.2.2) eq
  apply Bounce.segment_ext; intro i hi
  by_cases h0 : i = 0
  · subst i; exact first
  by_cases he : i = b+3
  · subst i; exact last
  have mid := congrArg (fun r : Segment G (b+1) ↦ r.get (i-1)) middle
  simpa only [strip, Segment.get_slice _ (show i-1 ≤ b+1 by omega),show 1+(i-1) = i by omega] using mid

/-- The density denominator after the two amplifications (and two-sided peeling). -/
def denominator (A t : ℕ) := 2*(A^t)^t

/-- At degree `D`, the retained multidegree has order `D^(b+1+t)`. -/
def multidegree (A t b D : ℕ) := (D / denominator A t)*D^(b+t)

/-- A nonempty reversible family of witnessed transitions, with an outgoing
multidegree guarantee at every used star. -/
structure Core (G : SimpleGraph V) [DecidableRel G.Adj] (b t : ℕ) (R : V → V → Prop) (u : ℕ) where
  family : Finset (Witness G b t)
  valid : family ⊆ transitions G b t R
  nonempty : family.Nonempty
  reversible : ∀ e ∈ family, flip e ∈ family
  degree : ∀ e ∈ family, u ≤ (binAt family src (src e)).card

/-- If the support bound fails, strip both edges, amplify the two endpoint
coordinates and peel. All intermediate counts use the same middle witnesses. -/
theorem core_of_support {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A b D k Q t : ℕ} (ht : 0 < t) (deg : ∀ v, G.degree v ≤ D)
    (mass : Fintype.card V * D^(b+3) < A*(supportPaths G (b+3) k Q).card) :
    Nonempty (Core G b t (RichEnds G k Q) (multidegree A t b D)) := by
  classical
  let P := @univ (Segment G (b+1)) (Fintype.ofFinite _)
  let X (p : Segment G (b+1)) := G.neighborFinset (p.get 0)
  let Y (p : Segment G (b+1)) := G.neighborFinset (p.get (b+1))
  let R := RichEnds G k Q
  have inject : (supportPaths G (b+3) k Q).card ≤ (singles P X Y (fun _ ↦ R)).card := by
    apply card_le_card_of_injOn strip _ strip_injective.injOn
    intro p hp
    have ends : R (p.get 0) (p.get (b+3)) := (mem_filter.mp hp).2
    change strip p ∈ singles P X Y (fun _ ↦ R)
    simp only [singles,P,strip,mem_sigma,mem_univ,true_and,mem_filter,X,Y,mem_neighborFinset,
      Segment.get_slice _ (Nat.zero_le _),Segment.get_slice _ le_rfl,Nat.add_zero]
    refine ⟨(p.adj (a := 0) (by omega)).symm,?_,ends⟩
    simpa only [show 1+(b+1) = b+2 by omega] using p.adj (a := b+2) (by omega)
  let n := Fintype.card V
  let E := transitions G b t R
  let C := (A^t)^t
  have large : n*D^(b+1)*D^t*D^t < C*E.card := dense_list_rows P X Y (fun _ ↦ R) ht
    (Bounce.paths_card_le deg P) (fun p _ ↦ deg _) (fun p _ ↦ deg _) (by
      simpa only [n,show b+3 = b+1+1+1 by omega,pow_succ D (b+1+1),pow_succ D (b+1),mul_assoc] using
        mass.trans_le (Nat.mul_le_mul_left _ inject))
  let states := (univ : Finset V).sigma fun v ↦ lists t (G.neighborFinset v)
  have hs : states.card ≤ n*D^t := by
    rw [card_sigma]; exact (sum_le_sum fun v _ ↦ (card_lists ..).le.trans (Nat.pow_le_pow_left (deg v) t)).trans_eq (by simp [n])
  let u := multidegree A t b D
  have budget : C*(states.card*u+states.card*u) ≤ n*D^(b+1)*D^t*D^t := calc
    _ ≤ C*((n*D^t)*u+(n*D^t)*u) := by gcongr
    _ = ((D / (2*C)) * (2*C)) * (n*D^(b+t)*D^t) := by dsimp only [u,multidegree,denominator,C]; ring
    _ ≤ D * (n*D^(b+t)*D^t) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = _ := by rw [pow_add,pow_succ]; ring
  obtain ⟨B,sub,pos,rev,bd⟩ := prune_multidegree E states src dst flip flip_twice src_flip
    (fun _ he ↦ flip_mem (fun h ↦ rich_reverse h) he)
    (fun e he ↦ mem_sigma.mpr ⟨mem_univ _,mem_lists.mpr (fun i ↦ (G.mem_neighborFinset _ _).mpr
      ((mem_transitions.mp he).2.1 i))⟩) (Nat.lt_of_mul_lt_mul_left (budget.trans_lt large))
  exact ⟨⟨B,sub,pos,rev,bd⟩⟩

end Erdos571.Local.Middle
