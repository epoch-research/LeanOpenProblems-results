import Submission.ReturnsPorts184
import Submission.ReturnsRouter184

/-! # Cluster request budgets

The first/last gap bounds charge each tip occurrence once. Each of the two
remaining port sums charges at most the link load: only ordinary arrivals
and departures make a request. -/
namespace EG184.Returning
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
open Finset
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}
  {F : Fans J B P} {D : Ready F} {R : Sketch D}

def group (R : Sketch D) (c : Finset V) : Finset (Gap R) := univ.filter fun j => nodeAt R j = .inl c

def req (L : Links R) (T : EndpointAssignment D) (j : Gap R) : Router.Request V :=
  ⟨srcAt L T j,dstAt L T j,palette P (rib D j.1).side⟩

theorem adm (L : Links R) (T : EndpointAssignment D) (c : Finset V) (hc : c ∈ J.cl)
    (j : Gap R) (hj : j ∈ group R c) : Router.Admissible (P.layers c hc) (passive P) (req L T j) := by
  have a := src_loc L T j
  have b := dst_loc L T j
  rw [(mem_filter.mp hj).2] at a b
  exact ⟨a.2,b.2,inter_subset_right.trans (palette_passive _),P.dense c hc _⟩

theorem gap_count (R : Sketch D) (ht : 400 ≤ t) : Fintype.card (Gap R) ≤ t^1010 := calc
  _ = ∑ i : Idx D, ((R.routes i).length + 1) := by simp only [Gap, Fintype.card_sigma,Fintype.card_fin]
  _ ≤ ∑ _i : Idx D, (t^5+1) := sum_le_sum fun i _ => Nat.succ_le_succ (R.short i)
  _ = D.rs.length * (t^5+1) := by simp
  _ ≤ (100*(2*t^1000)) * (2*t^5) := by
    have hpos : 0 < t^5 := pow_pos (by omega) _
    exact Nat.mul_le_mul (D.npath.trans (Nat.mul_le_mul_left _ J.hi)) (by omega)
  _ = 400*t^(1000+5) := by rw [pow_add]; ring
  _ ≤ _ := Router.scale_le (by omega) ht (by decide)

private theorem split_start (f : Gap R → ℕ) : (∑ j, f j) =
    (∑ i : Idx D, f ⟨i,0⟩) + ∑ j : Pos R, f ⟨j.1,j.2.succ⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma (fun j : Pos R => f ⟨j.1,j.2.succ⟩), ← sum_add_distrib]
  exact sum_congr rfl fun i _ => Fin.sum_univ_succ _

private theorem split_end (f : Gap R → ℕ) : (∑ j, f j) =
    (∑ i : Idx D, f ⟨i,Fin.last _⟩) + ∑ j : Pos R, f ⟨j.1,j.2.castSucc⟩ := by
  rw [add_comm, Fintype.sum_sigma, Fintype.sum_sigma (fun j : Pos R => f ⟨j.1,j.2.castSucc⟩), ← sum_add_distrib]
  exact sum_congr rfl fun i _ => Fin.sum_univ_castSucc _

private def part (n : Node V) (x v : V) : ℕ := if ordinary n then atPort x v else 0

private theorem charge (L : Links R) (j : Pos R) (n : Node V) (x v : V)
    (h : ordinary n → Hit L j x) : part n x v ≤ if Hit L j v then 1 else 0 := by
  by_cases ho : ordinary n
  · by_cases he : x = v
    · subst v; simp [part,ho,atPort,h ho]
    · simp [part,ho,atPort,he]
  · simp [part,ho]

private theorem sum_hit (L : Links R) (v : V) : (∑ j : Pos R, if Hit L j v then 1 else 0) ≤ t^930 := by
  rw [← card_filter]
  apply le_trans _ (L.load v)
  exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩

private theorem sum_src (L : Links R) (T : EndpointAssignment D) (v : V) :
    (∑ j : Gap R, part (nodeAt R j) (srcAt L T j) v) ≤ (univ.filter (fun i => T.tip₁ i = v)).card + t^930 := by
  rw [split_start (R := R)]
  apply Nat.add_le_add
  · rw [card_filter]; apply sum_le_sum; intro i _
    by_cases h : T.tip₁ i = v <;> simp only [src_zero,node_zero,part,ordinary,atPort,h,↓reduceIte,le_refl]
  · apply le_trans _ (sum_hit L v)
    apply sum_le_sum; intro j _
    rw [node_succ,src_succ]
    exact charge L j _ _ _ (hit_arrive L j)

private theorem sum_dst (L : Links R) (T : EndpointAssignment D) (v : V) :
    (∑ j : Gap R, part (nodeAt R j) (dstAt L T j) v) ≤ (univ.filter (fun i => T.tip₂ i = v)).card + t^930 := by
  rw [split_end (R := R)]
  apply Nat.add_le_add
  · rw [card_filter]; apply sum_le_sum; intro i _
    by_cases h : T.tip₂ i = v <;> simp only [dst_last,node_last,part,ordinary,atPort,h,↓reduceIte,le_refl]
  · apply le_trans _ (sum_hit L v)
    apply sum_le_sum; intro j _
    rw [node_cast,dst_cast]
    exact charge L j _ _ _ (hit_depart L j)

/-- Endpoint occurrences within one cluster. In particular, two equal
endpoints of the same ordinary request are counted twice. -/
theorem group_load (L : Links R) (T : EndpointAssignment D) (ht : 400 ≤ t) (c : Finset V) (v : V) :
    (∑ j ∈ group R c, (atPort (srcAt L T j) v + atPort (dstAt L T j) v)) ≤ t^970 := by
  rw [group,sum_filter]
  calc
    _ ≤ ∑ j : Gap R, (part (nodeAt R j) (srcAt L T j) v + part (nodeAt R j) (dstAt L T j) v) := by
      apply sum_le_sum; intro j _
      by_cases hc : nodeAt R j = .inl c
      · simp [hc,part,ordinary]
      · simp [hc]
    _ ≤ _ := by
      rw [sum_add_distrib]
      have := sum_src L T v
      have := sum_dst L T v
      have := T.tip_load v
      have := Nat.pow_le_pow_right (by omega : 1 ≤ t) (by decide : 50 ≤ 930)
      have := Router.scale_le (by omega : 1 ≤ t) (by omega : 3 ≤ t) (by decide : 930+1 ≤ 970)
      omega

end
end EG184.Returning
