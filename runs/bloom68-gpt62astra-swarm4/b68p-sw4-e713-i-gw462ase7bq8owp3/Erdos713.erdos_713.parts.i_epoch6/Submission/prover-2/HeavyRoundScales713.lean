import Submission.HeavyRoundBlocks713

/-! Scalar normalization on the exact scales `n=s*q²`, `D=s*q`.
Every tolerance appearing below is dimensionless. -/
namespace HeavyTag713.Rounding
open Finset
open scoped Classical
variable {V C : Type*} [Fintype V] [Fintype C]

theorem scale_sq (s q : ℕ) : (s*q)^2 = s*(s*q^2) := by ring

/-- Size of the class type, not of the support of the pruned graph. -/
theorem class_order (P : C → Finset V) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {δ s q : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (half : δ ≤ 1/2) (hn : (Fintype.card V:ℝ) = s*q^2)
    (hsize : ∀ i, (1-δ)*s ≤ (P i).card ∧ ((P i).card:ℝ) ≤ (1+δ)*s)
    (hcov : (1-δ)*(Fintype.card V:ℝ) ≤ (univ.biUnion P).card) :
    (Fintype.card C:ℝ) ≤ 2*q^2 ∧ |(Fintype.card C:ℝ)-q^2| ≤ 3*δ*q^2 := by
  let m : ℝ := Fintype.card C
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have lo := sum_le_sum (s := (univ : Finset C)) fun i _ => (hsize i).1
  have hi := sum_le_sum (s := (univ : Finset C)) fun i _ => (hsize i).2
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_sizes P hd] at lo hi
  have hU : ((univ.biUnion P).card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have l : (1-δ)*m ≤ q^2 := (mul_le_mul_iff_of_pos_left hs).mp (by dsimp [m]; linarith only [lo,hU,hn])
  rw [hn] at hcov
  have r : (1-δ)*q^2 ≤ (1+δ)*m := (mul_le_mul_iff_of_pos_left hs).mp (by dsimp [m]; linarith only [hcov,hi])
  have m2 : m ≤ 2*q^2 := by linarith only [l,mul_le_mul_of_nonneg_right half m0]
  have dm := mul_le_mul_of_nonneg_left m2 hδ
  refine ⟨m2,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [dm,l,r,mul_nonneg hδ (sq_nonneg q)]

/-- Arithmetic after the physical edge account and an isolation pruning
losing at most `412*m` undirected edges. No relation between `q` and `s`
is needed beyond `1 ≤ τ*q`. -/
theorem pruned_edge_scale {s q n u m A E F δ τ : ℝ}
    (hs : 0 < s) (hq : 0 ≤ q) (ht : 0 < τ) (ht' : τ ≤ 1/16) (hbig : 1 ≤ τ*q)
    (d0 : 0 ≤ δ) (d2 : δ ≤ τ^2) (hn : n = s*q^2) (hm : m ≤ 2*q^2) (hu : (1-δ)*n ≤ u)
    (hA : (1-δ)*n*(s*q) ≤ A)
    (hE : A ≤ ((1+δ)*s)^2*E + 2*s*n + 32/τ*(δ*(s*q))*n + 2*(n-u)*(2*(s*q)))
    (hF : E ≤ F + 824*m) : (1-2000*τ)*q^3 ≤ F := by
  have n0 : 0 ≤ n := hn ▸ mul_nonneg hs.le (sq_nonneg _)
  have dt : δ ≤ τ := by nlinarith only [d2,mul_nonneg ht.le (show 0 ≤ 1-τ by linarith)]
  have d1 : δ ≤ 1 := by linarith
  have coef : 32/τ*δ ≤ 32*τ := calc
    _ ≤ 32/τ*τ^2 := mul_le_mul_of_nonneg_left d2 (by positivity)
    _ = _ := by field_simp
  have swap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coef (mul_nonneg hs.le hq)) n0
  have out := mul_le_mul_of_nonneg_right (show n-u ≤ δ*n by linarith only [hu]) (show 0 ≤ 4*(s*q) by positivity)
  rw [hn] at hA hE swap out
  have scaled : (1-5*δ-32*τ)*q^3 ≤ (1+δ)^2*E + 2*q^2 :=
    (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hs)).mp (by linarith only [hA,hE,swap,out])
  have qq : q^2 ≤ τ*q^3 := by linarith only [mul_le_mul_of_nonneg_right hbig (sq_nonneg q)]
  have core : (1-39*τ)*q^3 ≤ (1+δ)^2*E := by
    linarith only [scaled,qq,mul_le_mul_of_nonneg_right dt (show 0 ≤ q^3 by positivity)]
  have dil : (1+δ)^2 ≤ 1+3*τ := by nlinarith only [dt,mul_le_mul_of_nonneg_left d1 d0]
  have dil' : 1 ≤ (1+δ)^2 := by nlinarith only [sq_nonneg δ,d0]
  have inv : (1+δ)^2*(1-50*τ) ≤ 1-39*τ := by
    linarith only [dil,mul_le_mul_of_nonneg_right dil' (show 0 ≤ 50*τ by positivity),ht]
  have eq : (1-50*τ)*q^3 ≤ E := (mul_le_mul_iff_of_pos_left (show 0 < (1+δ)^2 by positivity)).mp
    (by linarith only [mul_le_mul_of_nonneg_right inv (show 0 ≤ q^3 by positivity),core])
  linarith only [eq,hF,hm,qq,mul_nonneg ht.le (show 0 ≤ q^3 by positivity)]

/-- Divide the physical first-moment charge by `s³/8`, on the exact order. -/
theorem excess_scale {s q n δ T : ℝ} (hs : 0 < s) (hn : n = s*q^2)
    (h : s^3/8*T ≤ δ*s*n^2) : T ≤ 8*δ*q^4 := by
  apply (mul_le_mul_iff_of_pos_left (show 0 < s^3 by positivity)).mp
  rw [hn] at h
  linarith only [h]

end HeavyTag713.Rounding
