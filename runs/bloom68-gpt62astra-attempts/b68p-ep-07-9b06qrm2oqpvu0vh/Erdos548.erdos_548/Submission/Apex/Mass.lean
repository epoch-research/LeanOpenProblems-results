import Submission.Apex.TreeLaw

/-!
# Exact masses on the finite space of labellings

`EdgeData.exists_law` turns the conditional sampler into a nonnegative normalized
mass function on `V → W`. Its support is injective on assignments avoiding `o`; its one- and two-point
marginals are exact. The coupling input `Exchange` is an ordinary argument.
-/
namespace Erdos548.Diffuse.Apex
noncomputable section
open Finset SimpleGraph
variable {V W : Type*} [Fintype V] [Fintype W] {K : Family W} {d : ℕ} {T : SimpleGraph V}

/-- Mass of a finite event. -/
def mass {α : Type*} [Fintype α] (m : α → ℝ) (event : α → Prop) : ℝ := by
  classical exact ∑ a, if event a then m a else 0

lemma term_le_mass {α : Type*} [Fintype α] {m : α → ℝ} (h : ∀ a, 0 ≤ m a)
    {event : α → Prop} {a : α} (ha : event a) : m a ≤ mass m event := by
  classical
  unfold mass
  have hsum := single_le_sum (f := fun x => if event x then m x else 0)
    (fun x (_ : x ∈ (univ : Finset α)) => by split <;> simp [h]) (mem_univ a)
  simpa [ha] using hsum

namespace EdgeData
variable (D : EdgeData T K d)

/-- The requested joint law, as a finite positive mass summing to one. -/
theorem exists_law [DecidableEq V] (o : W)
    (fresh : ∀ d F p, Allowed K d F p → o ∉ F → ∀ x, p x ≠ 0 → x ∉ F)
    (ex : Exchange K) (hT : T.IsTree) (room : T.edgeSet.ncard ≤ d) :
    ∃ m : (V → W) → ℝ, (∀ f, 0 ≤ m f) ∧ (∑ f, m f) = 1 ∧
      (∀ f, m f ≠ 0 → (∀ u, f u ≠ o) → Function.Injective f) ∧
      (∀ u x, mass m (fun f => f u = x) = D.node u x) ∧
      ∀ u v, T.Adj u v → ∀ x y, mass m (fun f => f u = x ∧ f v = y) =
        D.node u x * D.move u v x y := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  have : Nonempty W := by
    by_contra hn
    have : IsEmpty W := not_nonempty_iff.mp hn
    have := D.total r; simp at this
  let : Inhabited W := Classical.inhabited_of_nonempty this
  obtain ⟨s,P,_,sn,all,_,valid,node,edge⟩ := D.rooted ex hT room r
  let E := D.expect s P
  have const (c : ℝ) : E (fun _ => c) = c := by
    change (∑ x, D.node s.root x * (P x).eval (fun _ => c)) = c
    calc
      _ = ∑ x, D.node s.root x * c := by
        apply sum_congr rfl; intro x _; by_cases hx : D.node s.root x = 0
        · simp [hx]
        · rw [Program.eval_const (valid x hx)]
      _ = c := by rw [← sum_mul,D.total,one_mul]
  have esum (g : (V → W) → (V → W) → ℝ) : E (fun z => ∑ f, g f z) = ∑ f, E (g f) := by
    unfold E expect integral
    simp only [Program.eval_sum, mul_sum]; rw [sum_comm]
  let m (f : V → W) := E (fun z => if f = z then 1 else 0)
  have marg (A : (V → W) → Prop) : mass m A = E (fun z => if A z then 1 else 0) := by
    calc
      _ = ∑ f, E (fun z => if f = z then (if A f then 1 else 0) else 0) := by
        apply sum_congr rfl; intro f _; by_cases hf : A f
        · simp [hf,m]
        · simp [hf,const]
      _ = E (fun z => ∑ f, if f = z then (if A f then 1 else 0) else 0) := (esum _).symm
      _ = _ := by simp
  refine ⟨m,?_,?_,?_,?_,?_⟩
  · intro f; apply sum_nonneg; intro x _
    by_cases hx : D.node s.root x = 0
    · simp [hx]
    · exact mul_nonneg (D.nonneg _ _) (Program.eval_nonneg (valid x hx) (fun t _ => by
        dsimp only; split <;> norm_num))
  · simpa [mass,const] using marg (fun _ => True)
  · intro f hf hclear; by_contra hn
    apply hf; apply sum_eq_zero; intro x _
    by_cases hx : D.node s.root x = 0
    · simp [hx]
    · apply mul_eq_zero_of_right; refine Eq.trans ?_ (Program.eval_const (valid x hx) 0)
      apply Program.eval_congr; intro t ht
      change (if f = Row.read s.verts (x,t) then (1 : ℝ) else 0) = 0
      apply if_neg; intro he
      have clear u : Row.read s.verts (x,t) u ≠ o := he ▸ hclear u
      have eqroot : Row.read s.verts (x,t) s.root = x := Row.read_first s.root s.tail (x,t)
      have clr : x ≠ o := eqroot ▸ clear s.root
      have clean : Row.Clean s.verts ∅ (x,t) := by
        refine ⟨Set.notMem_empty _, ?_⟩
        have hh : Row.Clean s.tail {x} t := by
          apply Program.clean_of_emits o fresh (by simpa using clr.symm) (List.nodup_cons.mp sn).2 (valid x hx) ht
          intro u hu
          have hne : u ≠ s.root := fun h => (List.nodup_cons.mp sn).1 (h ▸ hu)
          simpa [Shape.verts,Row.read,hne] using clear u
        simpa using hh
      have hi : Function.Injective (Row.read s.verts (x,t)) := fun a b h =>
        Row.read_injOn clean (all a) (all b) h
      exact hn (he.symm ▸ hi)
  · intro u x; rw [marg]
    have := node u (fun a => if a = x then 1 else 0)
    simpa [mul_ite] using this
  · intro u v huv x y; rw [marg]
    have := edge u v huv (fun a b => if a = x ∧ b = y then 1 else 0)
    refine Eq.trans ?_ (this.trans (by simp [edgeTest,ite_and,mul_ite,sum_ite_irrel]))
    apply congrArg E; funext z
    by_cases h : z u = x ∧ z v = y <;> simp [h]

end EdgeData
end
end Erdos548.Diffuse.Apex
