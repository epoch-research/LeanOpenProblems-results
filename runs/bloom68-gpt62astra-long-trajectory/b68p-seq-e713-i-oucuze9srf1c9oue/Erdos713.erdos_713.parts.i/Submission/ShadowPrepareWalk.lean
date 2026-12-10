import Submission.ShadowSupportBasic

/-! Count ordinary three-walks by their oriented middle edge. The difference
from the simple-path count costs at most three bounded-degree choices per
dart. Reciprocal endpoint weights will allow isolated vertices throughout. -/

namespace Shadow713.Prepare
open Finset SimpleGraph Support
noncomputable section
variable {V : Type*} [Fintype V]

def walkMass (G : SimpleGraph V) : ℝ := ∑ e ∈ darts G, (deg G e.1 : ℝ)*deg G e.2

def pathMass (G : SimpleGraph V) : ℝ := ∑ a, ∑ b, (P3 G a b : ℝ)

open Classical in
private def outer (G : SimpleGraph V) (e : V × V) := univ.filter fun p : V × V ↦ Path3 G p.1 e.1 e.2 p.2

private theorem sum_outer (G : SimpleGraph V) : ∑ e, ((outer G e).card : ℝ) = pathMass G := by
  classical
  rw [pathMass]; simp only [P3,paths3,outer,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]; rw [Fintype.sum_prod_type]

private theorem middle_count (G : SimpleGraph V) (i j : V) (hij : G.Adj i j) :
    deg G i * deg G j ≤ (outer G (i,j)).card + (deg G i + deg G j + deg G i) := by
  classical
  let I := nb G i
  let J := nb G j
  let A := ({j} : Finset V) ×ˢ J
  let B := I ×ˢ ({i} : Finset V)
  let C := I.image (fun a ↦ (a,a))
  have cover : I ×ˢ J ⊆ outer G (i,j) ∪ (A ∪ B ∪ C) := by
    rintro ⟨a,b⟩ hp
    have ⟨ha,hb⟩ := mem_product.mp hp
    by_cases haj : a = j
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr haj,hb⟩)))
    by_cases hbi : i = b
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨ha,mem_singleton.mpr hbi.symm⟩)))
    by_cases hab : a = b
    · subst b; exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_nb.mp ha).symm,hij,mem_nb.mp hb,hab,haj,hbi⟩)
  have hA : A.card = deg G j := by simp [A,J]
  have hB : B.card = deg G i := by simp [B,I]
  have hC : C.card ≤ deg G i := card_image_le
  have h := (card_le_card cover).trans (card_union_le ..)
  have h' := card_union_le (A ∪ B) C
  have h'' := card_union_le A B
  rw [card_product] at h; change deg G i * deg G j ≤ _ at h; omega

theorem walk_le_paths (G : SimpleGraph V) {L : ℝ} (hL : 0 ≤ L) (hd : ∀ v, (deg G v : ℝ) ≤ L) :
    walkMass G ≤ pathMass G + 3*(Fintype.card V : ℝ)*L^2 := by
  have per (e : V × V) (he : e ∈ darts G) : (deg G e.1 : ℝ)*deg G e.2 ≤ (outer G e).card + 3*L := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (middle_count G _ _ (mem_darts.mp he))
    push_cast at hh; linarith [hd e.1,hd e.2]
  have hs := sum_le_sum per
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have ho : ∑ e ∈ darts G, ((outer G e).card : ℝ) ≤ pathMass G := by
    rw [← sum_outer]; exact sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  have he : ((darts G).card : ℝ) ≤ Fintype.card V * L := by
    rw [card_darts,Nat.cast_sum]; simpa using (sum_le_sum (s := univ) (fun x _ ↦ hd x))
  unfold walkMass; linarith only [hs,ho,mul_le_mul_of_nonneg_right he (show 0 ≤ 3*L by positivity)]

theorem paths_le_tail (G : SimpleGraph V) (s : ℕ) :
    pathMass G ≤ (s:ℝ)*(Fintype.card V : ℝ)^2 + tail3 G s := by
  have pc (a b : V) : P3 G a b ≤ s + (if s < P3 G a b then P3 G a b else 0) := by split_ifs <;> omega
  have h := sum_le_sum (s := univ) (fun a _ ↦ sum_le_sum (s := univ) (fun b _ ↦ pc a b))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  unfold pathMass
  exact_mod_cast (show (∑ a, ∑ b, P3 G a b) ≤ s*(Fintype.card V)^2 + tail3 G s by unfold tail3; linarith only [h])

theorem paths_le_excess (G : SimpleGraph V) : pathMass G ≤ (Fintype.card V : ℝ)^2 + excess3 G := by
  have pc (a b : V) : P3 G a b ≤ 1 + (P3 G a b - 1) := by omega
  have h := sum_le_sum (s := univ) (fun a _ ↦ sum_le_sum (s := univ) (fun b _ ↦ pc a b))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold pathMass
  exact_mod_cast (show (∑ a, ∑ b, P3 G a b) ≤ (Fintype.card V)^2 + excess3 G by unfold excess3; linarith only [h])

/-- The first marginal of counting measure on the darts. -/
theorem sum_source (G : SimpleGraph V) (f : V → ℝ) :
    ∑ e ∈ darts G, f e.1 = ∑ i, (deg G i : ℝ)*f i := by
  classical
  simp only [darts,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  rw [← sum_filter]; simp [deg]

theorem sum_target (G : SimpleGraph V) (f : V → ℝ) :
    ∑ e ∈ darts G, f e.2 = ∑ i, (deg G i : ℝ)*f i := by
  classical
  simp only [darts,sum_filter,Fintype.sum_prod_type]; rw [sum_comm]
  apply sum_congr rfl; intro i _
  simp_rw [show ∀ j, G.Adj j i ↔ G.Adj i j from fun j ↦ G.adj_comm j i]; rw [← sum_filter]; simp [deg]

/-- Reciprocal weights cancel the degree marginal, with isolates contributing zero. -/
theorem reciprocal_le (G : SimpleGraph V) {k : ℝ} (hk : 0 ≤ k) :
    ∑ i, (deg G i : ℝ)*(k/deg G i) ≤ Fintype.card V * k := by
  have h (i : V) : (deg G i : ℝ)*(k/deg G i) ≤ k := by
    by_cases hi : (deg G i : ℝ) = 0
    · simpa only [hi,zero_mul] using hk
    · field_simp; rfl
  simpa using sum_le_sum (s := univ) (fun i _ ↦ h i)

end
end Shadow713.Prepare
