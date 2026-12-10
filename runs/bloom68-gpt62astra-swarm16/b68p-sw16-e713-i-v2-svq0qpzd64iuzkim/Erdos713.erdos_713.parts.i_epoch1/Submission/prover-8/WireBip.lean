import Submission.WireReroute

/-! Adapter for the concrete setup X ← M → Y (one undirected atom in M gives two
darts, and may share endpoints with other atoms). Its hypotheses count ordinary
fibres directly in M, without dependent sums over states. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713.WireConflict

namespace Net
variable {V E : Type*} (G : Net V E) [Fintype V] [Fintype E]

theorem sumOut (x : V) (Q : E → Prop) :
    (∑ y, ((univ : Finset (G.Fibre x y)).filter fun e => Q e.val).card) =
      (univ.filter fun e => G.src e=x ∧ Q e).card := by
  let f : (Σ y, {e : G.Fibre x y // Q e.val}) ≃ {e : E // G.src e=x ∧ Q e} :=
    ⟨fun ⟨y,e,he⟩ => ⟨e.val,e.property.1,he⟩,
     fun ⟨e,h1,h2⟩ => ⟨G.dst e,⟨e,h1,rfl⟩,h2⟩,
     fun ⟨y,⟨⟨e,hs,hd⟩,he⟩⟩ => by subst y; rfl, fun ⟨_,_,_⟩ => rfl⟩
  simpa only [Fintype.card_sigma,Fintype.card_subtype] using Fintype.card_congr f

theorem sumIn (y : V) (Q : E → Prop) :
    (∑ x, ((univ : Finset (G.Fibre x y)).filter fun e => Q e.val).card) =
      (univ.filter fun e => G.dst e=y ∧ Q e).card := by
  let f : (Σ x, {e : G.Fibre x y // Q e.val}) ≃ {e : E // G.dst e=y ∧ Q e} :=
    ⟨fun ⟨x,e,he⟩ => ⟨e.val,e.property.2,he⟩,
     fun ⟨e,h1,h2⟩ => ⟨G.src e,⟨e,rfl,h1⟩,h2⟩,
     fun ⟨x,⟨⟨e,hs,hd⟩,he⟩⟩ => by subst x; rfl, fun ⟨_,_,_⟩ => rfl⟩
  simpa only [Fintype.card_sigma,Fintype.card_subtype] using Fintype.card_congr f

end Net

structure Bip (X Y M : Type*) where
  left : M → X
  right : M → Y

namespace Bip
variable {X Y M L : Type*} (B : Bip X Y M)

def net : Net (X ⊕ Y) (M ⊕ M) where
  src := Sum.elim (Sum.inl ∘ B.left) (Sum.inr ∘ B.right)
  dst := Sum.elim (Sum.inr ∘ B.right) (Sum.inl ∘ B.left)

def rev : B.net.Reversal where
  flip := Sum.swap
  inv := Sum.swap_swap
  src_flip e := by cases e <;> rfl
  dst_flip e := by cases e <;> rfl

/-- Forget the traversal direction of a decorated atom. -/
def atom : M ⊕ M → M := Sum.elim id id

def forward : M ⊕ M → Bool := Sum.elim (fun _ => true) (fun _ => false)

variable [Fintype X] [Fintype Y] [Fintype M] [DecidableEq X] [DecidableEq Y]

def cap (d : Bool) (x y : X ⊕ Y) : Finset (B.net.Fibre x y) :=
  univ.filter fun e => forward e.val = d

def maxBy (left right : ℕ) (d : Bool) : ℕ := if d then left else right

theorem outBound {DX DY : ℕ}
    (hx : ∀ x, (univ.filter fun m => B.left m=x).card ≤ DX)
    (hy : ∀ y, (univ.filter fun m => B.right m=y).card ≤ DY)
    (d : Bool) (x : X ⊕ Y) : ∑ y, (B.cap d x y).card ≤ maxBy DX DY d := by
  unfold cap
  trans (univ.filter fun e => B.net.src e = x ∧ forward e = d).card
  · convert! (B.net.sumOut x (fun m => forward m=d)).le using 1 <;> congr!
  rw [Finset.card_filter,Fintype.sum_sum_type]
  cases d <;> cases x <;> simp [maxBy,forward,net,Finset.card_filter,-Finset.sum_boole] at * <;> solve_by_elim

/-- `tY` controls atoms at a fixed RIGHT state meeting a label in the left state or
private interior; `tX` the reverse. Thus the products are `DX*tY` and `DY*tX`. -/
theorem inBound (vx : X → Finset L) (vy : Y → Finset L) (f : M → Finset L) {tY tX : ℕ}
    (hY : ∀ y a, (univ.filter fun m => B.right m=y ∧ a∈vx (B.left m) ∪ f m).card ≤ tY)
    (hX : ∀ x a, (univ.filter fun m => B.left m=x ∧ a∈vy (B.right m) ∪ f m).card ≤ tX)
    (d : Bool) (y : X ⊕ Y) (a : L) :
    ∑ x, ((B.cap d x y).filter fun e => a ∈ B.net.exposed (Sum.elim vx vy) (f ∘ atom) e.val).card
      ≤ maxBy tY tX d := by
  unfold cap
  simp_rw [Finset.filter_filter]
  trans (univ.filter fun e => B.net.dst e = y ∧ (forward e = d ∧ a∈B.net.exposed (Sum.elim vx vy) (f ∘ atom) e)).card
  · convert! (B.net.sumIn y (fun m => forward m=d ∧ a∈B.net.exposed (Sum.elim vx vy) (f ∘ atom) m)).le using 1 <;> congr!
  cases d <;> cases y with
  | inl x => simp [maxBy,forward,net,Net.exposed,atom,Finset.card_filter,Fintype.sum_sum_type, -Finset.sum_boole] at * <;> solve_by_elim
  | inr y => simp [maxBy,forward,net,Net.exposed,atom,Finset.card_filter,Fintype.sum_sum_type, -Finset.sum_boole] at * <;> solve_by_elim

/-- Single-edge rerouting test used on any alleged positive set of bad atoms.
For an arbitrary blocker assignment on the atoms of this subgraph the conclusion
produces an actual atom and a `2*j-1` return avoiding its blocker. Distinct
occurrences of parallel atoms are counted; the blocker may include the omitted
atom's *own* decoration and/or boundary labels. -/
theorem exists_return (k : ℕ) (hk : 0 < k)
    (vx : X → Finset L) (vy : Y → Finset L) (f block : M → Finset L)
    {DX DY tY tX b : ℕ}
    (hx : ∀ x, (univ.filter fun m => B.left m=x).card ≤ DX)
    (hy : ∀ y, (univ.filter fun m => B.right m=y).card ≤ DY)
    (hY : ∀ y a, (univ.filter fun m => B.right m=y ∧ a∈vx (B.left m) ∪ f m).card ≤ tY)
    (hX : ∀ x a, (univ.filter fun m => B.left m=x ∧ a∈vy (B.right m) ∪ f m).card ≤ tX)
    (hb : ∀ m, ((vx (B.left m) ∪ vy (B.right m)) ∪ (f m ∪ block m)).card ≤ b)
    (hfL : ∀ m, Disjoint (f m) (vx (B.left m))) (hfR : ∀ m, Disjoint (f m) (vy (B.right m)))
    (hdense : (2*(Net.period k+1):ℕ) * ∑ d : Bool, Real.sqrt
        ((maxBy DX DY d * halfTrace B.net.mult k) * (((k+1)*b*maxBy tY tX d : ℕ) * halfTrace B.net.mult (k+1))) <
      halfTrace B.net.mult (k+1)) :
    ∃ e : M ⊕ M, Nonempty (Net.SafeReturn (G := B.net) (Sum.elim vx vy) (f ∘ atom) (block ∘ atom)
      (Net.period k-1) e) := by
  have cov x y (e : B.net.Fibre x y) : ∃ d, e∈ B.cap d x y :=
    ⟨forward e.val, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have symm (g : M → Finset L) (e : M ⊕ M) : (g ∘ atom) (B.rev.flip e) = (g ∘ atom) e := by cases e <;> rfl
  have tag (e) : (B.net.tagged (Sum.elim vx vy) (f ∘ atom) (block ∘ atom) e).card ≤ b := by
    cases e with
    | inl m => exact hb m
    | inr m => simpa only [Net.tagged,net,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,atom,id_eq,
        Finset.union_comm (vy _)] using hb m
  obtain ⟨c,hc⟩ := B.net.exists_clean B.rev k B.cap (maxBy DX DY) (maxBy tY tX) cov
    (Sum.elim vx vy) (f ∘ atom) (block ∘ atom) (symm f) (symm block) tag
    (B.outBound hx hy) (B.inBound vx vy f hY hX) hdense
  exact ⟨_,⟨Net.cleanReturn hk (fun e => by cases e with | inl m => exact hfL m | inr m => exact hfR m) c hc⟩⟩

end Bip
end Erdos713.WireConflict
