import Submission.ForkSpec22

/-! # Descend switched-flat gains to the original scalar group

Real gains immersed into the complex field by the generic motion model must still
give a switched-flat graph over the reals.  An equivariant (not homomorphic)
retraction for left translation along any subgroup suffices. -/

namespace Erdos101.ForkSpec22

variable {G H E X Y : Type*} [Group G] [Group H]

/-- A group operates freely by left multiplication on an ambient overgroup;
choosing orbit representatives gives an equivariant coordinate. -/
theorem exists_equivariant (j : G →* H) (hj : Function.Injective j) : ∃ f : H → G,
    ∀ g x, f (j g*x)=g*f x := by
  classical
  let s : Setoid H := {
    r := fun x y => ∃ g, j g*x=y
    iseqv := ⟨fun x => ⟨1, by simp⟩, fun {x y} ⟨g,hg⟩ => ⟨g⁻¹,by rw [← hg,map_inv,inv_mul_cancel_left]⟩,
      fun {x y z} ⟨g,hg⟩ ⟨h,hh⟩ => ⟨h*g,by rw [map_mul,mul_assoc,hg,hh]⟩⟩ }
  let q (x : H) := Quotient.mk s x
  have move (x : H) : ∃ g, j g*(q x).out=x := Quotient.exact (Quotient.out_eq (q x))
  choose f hf using move
  refine ⟨f, fun g x => hj ?_⟩
  have he : q (j g*x)=q x := (Quotient.sound (s:=s) (a:=x) (b:=j g*x) ⟨g,rfl⟩).symm
  apply mul_right_cancel (b := (q x).out)
  rw [map_mul,mul_assoc,hf,← he,hf]

/-- If a product decomposition exists over an overgroup on any edge set, it
exists over the original group on exactly the same edges. -/
theorem product_descends (j : G →* H) (hj : Function.Injective j) (T : Set E) (l : E → X) (r : E → Y)
    (g : E → G) (a : X → H) (b : Y → H) (h : ∀e∈T, j (g e)=a (l e)*b (r e)) :
    ∃ (c : X → G) (d : Y → G), ∀e∈T, g e=c (l e)*d (r e) := by
  obtain ⟨f,H⟩ := exists_equivariant j hj
  refine ⟨f ∘ a,fun y => (f ((b y)⁻¹))⁻¹,fun e he => ?_⟩
  have H' := H (g e) ((b (r e))⁻¹)
  rw [h e he,mul_inv_cancel_right] at H'
  simp only [Function.comp_apply,H',mul_inv_cancel_right]

open Filter TauCeti in
/-- Version of the realized switching theorem for true gains in *any* subgroup
of the specialized scalar field's unit group, e.g. ℝˣ→ℂˣ. -/
theorem Motion.round_subgroup {R k F K U W I : Type*} [CommRing R] [Field k] [Field F] [Algebra k F] [Field K]
    (L : Ultrafilter I) (M : Motion R k F ((L : Filter I).Germ K) U W E) (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ε α β : I → Type*} [∀i, Nonempty (ε i)] [∀i, DecidableEq (α i)]
    [∀i, DecidableEq (β i)] (j : G →* Kˣ) (hj : Function.Injective j)
    (A : ∀i, Finset (ε i)) (l : ∀i, ε i → α i) (r : ∀i, ε i → β i) (g : ∀i, ε i → G)
    (lift : ∀ z : (∀ i, ε i), (∀ᶠ i in L, z i∈A i) → E)
    (hl : ∀ a b ha hb, (∀ᶠ i in L, l i (a i)=l i (b i)) → M.left (lift a ha)=M.left (lift b hb))
    (hr : ∀ a b ha hb, (∀ᶠ i in L, r i (a i)=r i (b i)) → M.right (lift a ha)=M.right (lift b hb))
    (hg : ∀ a ha, (M.g (lift a ha) : (L : Filter I).Germ K)=Germ.ofFun (fun i => (j (g i (a i)) : K)))
    (pair : ∀ᶠ i in L, Set.InjOn (fun e => (l i e,r i e)) (A i)) :
    ∀ᶠ i in L, ∃ (a : α i → G) (b : β i → G) (T : Finset (ε i)), T ⊆ A i ∧
      (A i).card^2 ≤ 3*((A i).image (l i)).card*((A i).image (r i)).card*T.card ∧
      ∀ e∈T, g i e=a (l i e)*b (r i e) := by
  filter_upwards [M.round_product L hF hex A l r (fun i e => j (g i e)) lift hl hr hg pair] with i hi
  obtain ⟨a,b,T,hT,hsize,ht⟩ := hi
  obtain ⟨a',b',hv⟩ := product_descends j hj (↑T) (l i) (r i) (g i) a b ht
  exact ⟨a',b',T,hT,hsize,hv⟩

end Erdos101.ForkSpec22
#print axioms Erdos101.ForkSpec22.Motion.round_subgroup
