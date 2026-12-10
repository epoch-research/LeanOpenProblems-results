import Submission.E713.SavingReverse
import Submission.E713.MildRegular
import Submission.E713.Interface

/-! # A dense suborder from the reversed family

We count closed four-walks. Backtracking is harmless in this version: after an
oriented edge is fixed, each walk gives a distinct ordered opposite edge.
-/
namespace E713.SavingProof
open Finset SimpleGraph MixedLink MildProof
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma code_sum (I : SimpleGraph Y) (u v : Y) : code I.Adj (u,v) =
    ∑ q ∈ nbr I.Adj u, if I.Adj v q then 1 else 0 := by simp only [code,both,nbr,card_filter,sum_filter,ite_and]

private lemma cycle_row (I : SimpleGraph Y) (u : Y) :
    ∑ v, code I.Adj (u,v)^2 = ∑ p ∈ nbr I.Adj u, box I (nbr I.Adj p) (nbr I.Adj u) := by
  have h (v) : code I.Adj (u,v)^2 = ∑ p ∈ nbr I.Adj u, if I.Adj v p then code I.Adj (u,v) else 0 := by
    rw [sq,code_sum I u v, sum_mul]; simp only [ite_mul,one_mul,zero_mul]
  simp_rw [h]; rw [sum_comm]; apply sum_congr rfl; intro p _
  unfold MildProof.box; rw [nbr,sum_filter]; simp only [code_sum]; apply sum_congr rfl; intro v _
  rw [I.adj_comm p v]

omit [Fintype Y] in
private lemma box_mono (I : SimpleGraph Y) {s t s' t' : Finset Y} (hs : s ⊆ s') (ht : t ⊆ t') :
    box I s t ≤ box I s' t' := by
  unfold MildProof.box
  exact (sum_le_sum (fun x _ ↦ sum_le_sum_of_subset_of_nonneg ht (by simp) : ∀ x ∈ s, _)).trans (sum_le_sum_of_subset_of_nonneg hs (by simp))

/-- Select the union of the two neighborhoods of an `I`-edge. -/
theorem cycle_spot (R : X → Y → Prop) {D k c : ℕ} (dx : ∀ x, deg R x ≤ D)
    (dy : ∀ y, deg (tr R) y ≤ D) {W' : Finset (Pair Y)}
    (hc : ∀ P ∈ W', c ≤ code (layer (tr R) k).Adj P) :
    let I := layer (tr R) k
    ∃ Z : Finset Y, k*Z.card ≤ 2*D^2 ∧ W'.card*c^2 ≤ (pool (tr R) k).card * box I Z Z := by
  let I := layer (tr R) k
  let ps := pool (tr R) k
  let f := fun P : Pair Y ↦ box I (nbr I.Adj P.2) (nbr I.Adj P.1)
  have count : W'.card*c^2 ≤ ∑ P ∈ ps, f P := calc
    _ ≤ ∑ P ∈ W', code I.Adj P^2 := by simpa using sum_le_sum (s := W') fun P hP ↦ Nat.pow_le_pow_left (hc P hP) 2
    _ ≤ ∑ P, code I.Adj P^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = _ := by rw [← sum_ite_mem_eq ps,Fintype.sum_prod_type,Fintype.sum_prod_type]; simp only [cycle_row,nbr,sum_filter]; congr! 3
  by_cases h : ps.Nonempty
  · obtain ⟨P,hP,hm⟩ := exists_max_image ps f h
    let Z := nbr I.Adj P.1 ∪ nbr I.Adj P.2
    refine ⟨Z,?_,count.trans ((sum_le_card_nsmul ps _ _ hm).trans (Nat.mul_le_mul_left _ (box_mono I subset_union_right subset_union_left)))⟩
    calc
      _ ≤ k*((nbr I.Adj P.1).card + (nbr I.Adj P.2).card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ ≤ _ := by rw [mul_add,two_mul]; exact Nat.add_le_add (layer_degree R dx dy _) (layer_degree R dx dy _)
  · refine ⟨∅,by simp,?_⟩; change _ ≤ ps.card * _; simp_all [not_nonempty_iff_eq_empty.mp h]

def dz (R : X → Y → Prop) (Z : Finset Y) (x : X) := (Z.filter (R x)).card

def area (R : X → Y → Prop) (P : Finset X) (Z : Finset Y) := ∑ x ∈ P, dz R Z x

omit [Fintype X] in
lemma dz_le (R : X → Y → Prop) (Z : Finset Y) (x : X) : dz R Z x ≤ deg R x :=
  card_le_card (filter_subset_filter _ (subset_univ _))

omit [Fintype Y] in
lemma column_sum (R : X → Y → Prop) (Z : Finset Y) : ∑ x, dz R Z x = ∑ y ∈ Z, deg (tr R) y :=
  sum_card_filter_swap ..

omit [Fintype Y] in
lemma square_sum (R : X → Y → Prop) (Z : Finset Y) :
    ∑ x, dz R Z x ^ 2 = ∑ u ∈ Z, ∑ v ∈ Z, code (tr R) (u,v) := by
  have e (x : X) : dz R Z x^2 = ∑ u ∈ Z, ∑ v ∈ Z, if R x u ∧ R x v then 1 else 0 := by
    rw [dz,sq,card_filter,sum_mul]; apply sum_congr rfl; intro u _; split_ifs with hu <;> simp only [hu,true_and,false_and,if_false,one_mul,zero_mul,sum_const_zero]
  simp_rw [e]; rw [sum_comm]; apply sum_congr rfl; intro u _; rw [sum_comm]; simp only [code,both,card_filter,tr]

/-- Dyadically retain the row degree into `Z`; no lower bound on the number
of vertices of `P` is needed for the dense-spot contradiction. -/
theorem dense_selection (R : X → Y → Prop) {n D k : ℕ} (hn : 0 < n)
    (hy : Fintype.card Y ≤ n) (dx : ∀ x, deg R x ≤ D) (dy : ∀ y, deg (tr R) y ≤ D) (Z : Finset Y) :
    ∃ d : ℕ, ∃ P : Finset X, 0 < d ∧ d ≤ n ∧
      k*box (layer (tr R) k) Z Z ≤ levels n*(2*d)*area R P Z ∧
      d*P.card ≤ area R P Z ∧ area R P Z ≤ Z.card*D ∧ area R P Z ≤ P.card*D := by
  obtain ⟨d,hd,hdn,hs⟩ := select_band univ (dz R Z) (fun x ↦ dz R Z x^2) hn
    (fun x _ ↦ (card_le_card (filter_subset ..)).trans ((card_le_univ _).trans hy)) (fun x _ h ↦ by simp [h])
  let P := univ.filter fun x ↦ band d (dz R Z x)
  refine ⟨d,P,hd,hdn,?_,?_,?_,?_⟩
  · calc
      _ ≤ ∑ u ∈ Z, ∑ v ∈ Z, code (tr R) (u,v) := by
        simp only [MildProof.box,mul_sum]; gcongr with u _ v _
        split_ifs with h
        · simpa using (mem_pool.mp h).2.1
        · simp
      _ ≤ _ := (square_sum R Z).symm.le.trans hs
      _ ≤ levels n * ∑ x ∈ P, (2*d)*dz R Z x := by
        simp only [sq]; gcongr with x hx; exact (mem_filter.mp hx).2.2.le
      _ = _ := by rw [← mul_sum,← mul_assoc]; rfl
  · simpa [area,mul_comm d] using sum_le_sum (s := P) fun x hx ↦ (mem_filter.mp hx).2.1
  · calc
      _ ≤ ∑ x, dz R Z x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
      _ = _ := column_sum R Z
      _ ≤ _ := sum_le_card_nsmul _ _ _ (fun y _ ↦ dy y)
  · exact sum_le_card_nsmul _ _ _ (fun x _ ↦ (dz_le ..).trans (dx x))

/-- The hereditary edge bound on disjoint subtypes, in a division-free form. -/
theorem hereditary (hb : Bdd32) : ∃ C : ℕ, ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, J.Free G →
    ∀ (s t : Finset (Fin n)) (P : Finset s) (Z : Finset t),
      area (cutRel G s t) P Z ^ 2 ≤ C * (P.card+Z.card)^3 := by
  obtain ⟨c,hc,h⟩ := hb
  refine ⟨⌈2*c⌉₊^2,?_⟩
  intro n G hf s t P Z
  let P' := P.map (Function.Embedding.subtype _)
  let Z' := Z.map (Function.Embedding.subtype _)
  have he : area (cutRel G s t) P Z = box G P' Z' := by simp only [P',Z',MildProof.box,area,dz,card_filter,cutRel,sum_map,Function.Embedding.subtype_apply]; congr!
  have hu := (box_mono G (s := P') (t := Z') (s' := P' ∪ Z') (t' := P' ∪ Z') subset_union_left subset_union_right).trans (box_square_le_extremal hf _)
  have hz : (P' ∪ Z').card ≤ P.card + Z.card := by simpa [P',Z'] using card_union_le P' Z'
  rw [he]; have hu' : (box G P' Z' : ℝ) ≤ 2*(extremalNumber (P' ∪ Z').card J : ℝ) := by exact_mod_cast hu
  have he' : (box G P' Z' : ℝ) ≤ (⌈2*c⌉₊ : ℝ)*(P.card+Z.card : ℕ)^((3:ℝ)/2) := calc
    _ ≤ _ := hu'
    _ ≤ 2*(c*(((P' ∪ Z').card : ℝ)^((3:ℝ)/2))) := by gcongr; apply h
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact Nat.le_ceil _
  have hh := pow_le_pow_left₀ (by positivity) he' 2
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at hh
  norm_num at hh; exact_mod_cast hh

end
end E713.SavingProof
