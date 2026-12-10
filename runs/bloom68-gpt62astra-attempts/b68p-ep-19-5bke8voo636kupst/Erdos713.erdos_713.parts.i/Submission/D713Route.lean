import Submission.D713RouteSupply
import Submission.D713RouteGrid

/-! Finite routing criterion. Constants are independent of the order. The last
inequality compares the common supply with the reverse blocking loss for the
whole system, *not* just for one path. Specialize `h=m=8` for the complete grid. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph D713.Route.Core
open scoped Classical
noncomputable section
variable {V Z : Type*} {G : SimpleGraph V} {l : Labels V Z} {g A N D : ℝ} {r h m q : ℕ}

set_option maxHeartbeats 650000 in
theorem route_core (C : Core G g A N D) (H : Local (G := G) l C.live q) (T : Finset V)
    (cross : ∀ x ∈ C.live, ∀ y ∈ row G C.live x, (x ∈ T ↔ y ∉ T))
    (room : (r*(q+1)*(q+1):ℕ) ≤ D/(16*A))
    (many : 2*(factor (r*(q+1)):ℝ)^h*(r*(r*(q+1))*(q+1):ℕ) ≤ baseMass A r*D)
    (enough : let a := eta A q r h
              N^h * ((h*r*(m*(h*(r*(q+1))))*(q+1):ℕ)*N) <
                N/(4*A)*(coeff g a r*N^(1-tau g r))^h*(a*D)) :
    Nonempty (Grid G l T r h m) := by
  classical
  let a := eta A q r h; let b := coeff g a r*N^(1-tau g r)
  let B := C.live.filter (· ∈ T)
  have hn := C.Npos; have hd := C.Dpos; have ha : 0 < A := by linarith [C.Aone]
  have ap : 0 < a := by dsimp [a,eta,baseMass,factor]; positivity
  have bp : 0 ≤ b := by dsimp [b,coeff]; have := growthConst_pos (g := g) r ap; positivity
  have hb := C.side_size T cross
  have nx : C.live.Nonempty := by by_contra! he; simp [he] at hb; linarith [div_pos hn (show 0 < 4*A by positivity)]
  let s (x : V) : Fin h → Finset (Leg G x) := if hx : x ∈ C.live then (C.pools (h := h) (r := r) H hx room many).choose else fun _ ↦ ∅
  have spec x (hx : x ∈ C.live) := (C.pools (h := h) (r := r) H hx room many).choose_spec
  let U (t : V) (i : Fin h) := C.live.filter fun z ↦ a*D^r/N ≤ ((s t i).filter fun p ↦ p.1=z).card
  obtain ⟨z,hz,large⟩ := common B C.live nx U bp (fun _ _ _ ↦ filter_subset ..) (by
    intro t ht i; have ht' := (mem_filter.mp ht).1; have e := (spec t ht').1 i
    exact C.heavy ht' _ (by simpa only [s,dif_pos ht'] using e.1) ap (by simpa only [s,dif_pos ht'] using e.2.2))
  let P := B.filter fun t ↦ ∀ i, z i ∈ U t i
  let K := m*(h*(r*(q+1)))
  have psub : P ⊆ C.live := (filter_subset ..).trans (filter_subset ..)
  have lower : ((h*r*K*(q+1):ℕ):ℝ)*N < P.card*(a*D) := by
    apply lt_of_mul_lt_mul_left (a := N^h) _ (by positivity)
    have e₁ := mul_le_mul_of_nonneg_right hb (pow_nonneg bp h)
    have e₂ := (e₁.trans large).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) C.size h) (Nat.cast_nonneg _))
    exact enough.trans_le (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right e₂ (mul_pos ap hd).le)
  apply grow_grid (z := z) T m (h*(r*(q+1))); intro S hs
  let bad (i : Fin h) := P.filter (fun t ↦ ¬ ∃ p : G.Walk t (z i), ⟨z i,p⟩ ∈ s t i ∧ Disjoint (foot l p.reverse) S)
  have bound (i) : ((bad i).card:ℝ)*a*D ≤ (r*K*(q+1):ℕ)*N := by
    apply le_trans (blocked C H P psub _ (hz i) (fun t ↦ s t i) (fun t ht ↦ by simpa only [s,dif_pos (psub ht)] using ((spec t (psub ht)).1 i).1)
      (fun t ht ↦ (mem_filter.mp ((mem_filter.mp ht).2 i)).2) S)
    gcongr
  have notall : ¬ P ⊆ univ.biUnion bad := by
    intro sub; have h := (card_le_card sub).trans card_biUnion_le
    have h' := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr h) (mul_pos ap hd).le
    have sum := sum_le_sum (s := univ) (fun i _ ↦ bound i)
    simp only [← sum_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at sum
    push_cast at *; nlinarith only [lower,h',sum]
  obtain ⟨t,ht,hgood⟩ := not_subset.mp notall; have ht' := psub ht
  have good (i) : ∃ p : G.Walk t (z i), ⟨z i,p⟩ ∈ s t i ∧ Disjoint (foot l p.reverse) S := by
    by_contra h; exact hgood (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨ht,h⟩⟩)
  choose p hp sep using good
  simp only [s,dif_pos ht'] at hp
  have walk i := (mem_pool ht' r).mp (((spec t ht').1 i).1 (hp i))
  let F : Fan G l r z := ⟨t,p,fun i ↦ (walk i).1,fun i ↦ ((spec t ht').1 i).2.1 _ (hp i),
    fun i j hij ↦ (spec t ht').2 i j hij ⟨_,p i⟩ (hp i) ⟨_,p j⟩ (hp j)⟩
  refine ⟨F,(mem_filter.mp (mem_filter.mp ht).1).2,?_,?_⟩
  · apply (card_biUnion_le_card_mul (univ : Finset (Fin h)) (fun i ↦ foot l (p i).reverse) (r*(q+1)) ?_).trans (by simp)
    intro i _; change (foot l (p i).reverse).card ≤ _
    simpa [(walk i).1] using C.foot_size H (hz i) (p := (p i).reverse) (by simpa using (walk i).2)
  · exact (disjoint_biUnion_left (univ : Finset (Fin h)) (fun i ↦ foot l (p i).reverse) S).mpr fun i _ ↦ sep i
end
end D713.Route
