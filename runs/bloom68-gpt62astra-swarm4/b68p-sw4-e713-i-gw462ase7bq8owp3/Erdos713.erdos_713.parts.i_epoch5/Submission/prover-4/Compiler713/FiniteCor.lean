import Submission.Compiler713.Excellent

/-! # Finite corollaries for the bare singleton
No bounded-degree or integrability assumptions in the rich-fibre obstruction.
The almost-regular first-order upper is stated in natural numbers including
all error terms, so it also works on a finite trimmed or induced graph.
-/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Bare
set_option maxRecDepth 16000

variable {V : Type*} (G : SimpleGraph V)

/-- A rich robust fibre. The common line labels need not be distinct bags.
Disjointness of the point and line pools follows from irreflexivity alone. -/
theorem contains_of_fibre (A C : Finset V) (ha : 29≤A.card) (hc : 120≤C.card)
    (cross : ∀ a∈A, ∀ c∈C, G.Adj a c)
    (rob : ∀ a∈A, ∀ b∈A, a≠b → Robust G 57 K₀ a b) : S ⊑ G := by
  classical
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α:=Point ⊕ Port) (β:=A) (by
    rw [Fintype.card_coe, Fintype.card_sum,W]; exact ha)
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le (α:=Line × Fin 15) (β:=C) (by
    rw [Fintype.card_coe, show Fintype.card (Line × Fin 15)=120 by decide]; exact hc)
  let f : Slots → V := Sum.elim (fun i => (p i).val) (fun j => (l j).val)
  have h (i j) : G.Adj (p i) (l j) := cross _ (p i).property _ (l j).property
  apply contains_of_core H G f ?_ (fun {_ _ _} _ => h _ _) ?_
  · rintro (i|a) (j|b) he
    · exact congrArg Sum.inl (p.injective (Subtype.ext he))
    · exact ((h i b).ne he).elim
    · exact ((h j a).ne he.symm).elim
    · exact congrArg Sum.inr (l.injective (Subtype.ext he))
  · intro z; apply rob _ (p _).property _ (p _).property
    intro he; cases p.injective (Subtype.ext he : p (.inl (H.group z)) = p (.inr z))

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Exact sum over all degrees of the normalized high tail plus elementary
low-codegree bound. -/
theorem total_low_high (free : S.Free G) {M R Δ : ℕ} (hΔ : ∀v, G.degree v≤Δ)
    (hM : 0<M) (hR : 20000*M^8≤R) :
    M*(∑ v,(G.degree v)^2) ≤ M*R*(Fintype.card V)^2+(4*Δ+15*M)*(∑ v,G.degree v) := by
  classical
  let t := (univ : Finset (V×V)).filter (fun p => p.1≠p.2 ∧ R≤co G p)
  let r (x y : V) := x≠y
  let E := pairSet r univ univ
  have diag (l : V) : (pairSet r (inSet G univ l) (inSet G univ l)).card + G.degree l = (G.degree l)^2 := by
    have h : pairSet r (inSet G univ l) (inSet G univ l) = (G.neighborFinset l).offDiag := by
      ext ⟨x,y⟩; simp [pairSet,r,and_assoc]
    rw [h,offDiag_card,G.card_neighborFinset_eq_degree,pow_two]
    obtain h|h := Nat.eq_zero_or_pos (G.degree l)
    · simp [h]
    · exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ h)
  have w : (∑ p∈E,co G p) + (∑ v,G.degree v) = ∑ v,(G.degree v)^2 := by
    rw [show (∑ p∈E,co G p)=_ from pair_wedge G r univ,←sum_add_distrib]; exact sum_congr rfl fun l _ => diag l
  have ht : t⊆E := fun p hp => mem_filter.mpr ⟨by simp, (mem_filter.mp hp).2.1⟩
  have hlow : (∑ p∈E \ t,co G p) ≤ R*(Fintype.card V)^2 := by
    calc
      _ ≤ ∑ _p ∈ E \ t,R := sum_le_sum (fun p hp =>
        le_of_not_ge (fun hh => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp (mem_sdiff.mp hp).1).2,hh⟩)))
      _ ≤ _ := by simpa [pow_two,Nat.mul_comm] using Nat.mul_le_mul_right R (E \ t).card_le_univ
  have hsplit : (∑ p∈E \ t,co G p) + (∑ p∈t,co G p) = ∑ p∈E,co G p := by
    rw [←sum_union (sdiff_disjoint : Disjoint (E \ t) t),sdiff_union_of_subset ht]
  have hhi := integer_tail G free hΔ hM hR
  change M * (∑ p∈t,co G p) ≤ _ at hhi
  rw [←w,←hsplit]; nlinarith [Nat.mul_le_mul_left M hlow]

/-- Rough O_B(n^(3/2)) on every host with maximum degree at most B times
the mean. In this natural-number API the left is **squared volume**. -/
theorem almost_regular_bound (free : S.Free G) {B Δ : ℕ} (hΔ : ∀v, G.degree v≤Δ)
    (reg : Δ*Fintype.card V ≤ B*∑ v,G.degree v) :
    (∑ v,G.degree v)^2 ≤ (40000*(8*B+1)^8+30)*(Fintype.card V)^3 := by
  let M := 8*B+1
  let R := 20000*M^8
  let n := Fintype.card V
  let v := ∑ x,G.degree x
  have h := total_low_high G free hΔ (show 0<M by dsimp [M]; omega) (show 20000*M^8≤R by rfl)
  have j : v^2≤n*∑ x,(G.degree x)^2 := by simpa only [card_univ,Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun x => G.degree x))
  have vle : v≤n^2 := calc
    _ ≤ ∑ _x:V,n := sum_le_sum (fun x _ => (G.card_neighborFinset_eq_degree x) ▸ (G.neighborFinset x).card_le_univ)
    _ = _ := by simp [n,pow_two]
  have h1 : M*v^2 ≤ M*R*n^3 + (4*Δ+15*M)*n*v := by
    change M*_ ≤ M*R*n^2 + (4*Δ+15*M)*v at h
    nlinarith [Nat.mul_le_mul_left n h,Nat.mul_le_mul_left M j]
  have hn : M*v^2 ≤ M*R*n^3 + 4*B*v^2 + 15*M*n^3 := by
    change Δ*n≤B*v at reg
    nlinarith [Nat.mul_le_mul_right v reg,Nat.mul_le_mul_left (15*M*n) vle]
  suffices hh : v^2 ≤ (2*R+30)*n^3 by simpa [R,M,n,v,Nat.mul_assoc,←Nat.mul_assoc] using hh
  apply Nat.le_of_mul_le_mul_left (c:=M) _ (by dsimp [M]; omega)
  nlinarith [show 8*B*v^2≤M*v^2 from Nat.mul_le_mul_right _ (Nat.le_succ _)]

end Compiler713.Bare
