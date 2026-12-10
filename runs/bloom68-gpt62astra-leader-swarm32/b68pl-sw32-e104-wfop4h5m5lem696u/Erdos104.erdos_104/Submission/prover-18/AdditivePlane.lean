import Submission.AdditiveStatic

/-!
# Additive-tag upper bound over an ordered plane

For a genuine tripartite planar mark family, the only remaining geometric
input to `unconditional_cap_lift` is the uniform one-static-role obstruction.
The pair multiplicities are proved in this file directly from unit equations.
-/

noncomputable section
open Finset Filter Asymptotics
open Erdos104.StaticGerms
namespace Erdos104.AdditiveStatic

/-- Two unit circles intersect at at most two finite real points, uniformly
over arbitrary ordered fields (no square roots required). -/
theorem two_cap {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (U : Finset (Pt R)) {a b : Pt R} (hab : a≠b)
    (hA : ∀ p ∈ U, UnitPair p a) (hB : ∀ p ∈ U, UnitPair p b) : U.card ≤ 2 := by
  classical
  unfold UnitPair at hA hB
  let dx := b.1-a.1; let dy := b.2-a.2
  let x (p : Pt R) := 2*p.1-a.1-b.1
  let y (p : Pt R) := 2*p.2-a.2-b.2
  let t (p : Pt R) := dx*y p - dy*x p
  have hpos : dx^2+dy^2≠0 := by
    apply ne_of_gt
    by_cases hx : dx=0
    · have hy : dy≠0 := fun hy ↦ hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
      linarith only [sq_nonneg dx,sq_pos_of_ne_zero hy]
    · linarith only [sq_nonneg dy,sq_pos_of_ne_zero hx]
  have dot (p) (hp : p ∈ U) : dx*x p+dy*y p=0 := by
    dsimp [dx,dy,x,y]; linear_combination (hA p hp : (p.1-a.1)^2+(p.2-a.2)^2=1) - (hB p hp)
  have norm (p) (hp : p ∈ U) : x p^2+y p^2+(dx^2+dy^2)=4 := by
    dsimp [dx,dy,x,y]; linear_combination 2*(hA p hp)+2*(hB p hp)
  have sq (p) (hp : p ∈ U) : t p^2 = (dx^2+dy^2)*(4-(dx^2+dy^2)) := by
    calc
      _ = (dx^2+dy^2)*(x p^2+y p^2)-(dx*x p+dy*y p)^2 := by dsimp [t]; ring
      _ = _ := by rw [dot _ hp,zero_pow (by decide : (2:ℕ)≠0),sub_zero]; congr 1; linarith only [norm p hp]
  have inj : Set.InjOn t (U:Set (Pt R)) := by
    intro p hp q hq ht
    have z : dx*x p+dy*y p=dx*x q+dy*y q := (dot p hp).trans (dot q hq).symm
    change dx*y p-dy*x p=dx*y q-dy*x q at ht
    have hx : (dx^2+dy^2)*x p=(dx^2+dy^2)*x q := by linear_combination dx*z-dy*ht
    have hy : (dx^2+dy^2)*y p=(dx^2+dy^2)*y q := by linear_combination dy*z+dx*ht
    have hx' := mul_left_cancel₀ hpos hx; have hy' := mul_left_cancel₀ hpos hy
    refine Prod.ext ?_ ?_ <;> dsimp [x,y] at hx' hy' <;> linarith
  rcases U.eq_empty_or_nonempty with ho|⟨o,ho⟩
  · simp [ho]
  apply (card_le_card_of_injOn (s:=U) (t:={t o,-t o}) t ?_ inj).trans
  · exact (card_insert_le ..).trans_eq (by simp)
  intro p hp
  simpa only [mem_coe,mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp ((sq _ hp).trans (sq o ho).symm)

open TileData in
theorem cap_of_order {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n h : ℕ} (T : Tile R n h) :
    Cap T 2 := by
  classical
  intro r s hrs x y
  let U := T.centers.filter (fun e ↦ f T r e=x ∧ f T s e=y)
  suffices hU : U.card ≤ 2 by
    convert! hU using 1
    congr 1; ext e; simp [U]
  have hmem (e) : e∈U ↔ e∈T.centers ∧ f T r e=x ∧ f T s e=y := mem_filter
  rcases U.eq_empty_or_nonempty with hz | ⟨o,ho⟩
  · simp [hz]
  obtain ⟨ho,h₁,h₂⟩ := (hmem _).mp ho
  have ne : x≠y := fun eq ↦ hrs (T.separate r s x (h₁ ▸ f_mem T ho r) ((h₂.trans eq.symm) ▸ f_mem T ho s))
  apply two_cap U ne
  · intro p hp; obtain ⟨hm,eq,_⟩ := (hmem _).mp hp
    rw [← eq,f_eq T hm]; exact T.onUnit ⟨p,hm⟩ r
  · intro p hp; obtain ⟨hm,_,eq⟩ := (hmem _).mp hp
    rw [← eq,f_eq T hm]; exact T.onUnit ⟨p,hm⟩ s

/-- All proper marked additive-tagged circles with injective outer-site tags
obey the desired `o(n²)` from the one true static-role quota alone. -/
theorem unconditional_cap_lift {R I : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (HQ : StaticQuota R) (l : Filter I) (n h : I → ℕ) (T : (i:I) → Tile R (n i) (h i))
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (g : (i:I) → Tags (T i) (V i)) (hn : Tendsto n l atTop) :
    (fun i ↦ ((T i).centers.card:ℝ)) =o[l] (fun i ↦ (n i:ℝ)^2) :=
  marks_isLittleO HQ l n h T g (fun i ↦ cap_of_order (T i)) hn

end Erdos104.AdditiveStatic
end
