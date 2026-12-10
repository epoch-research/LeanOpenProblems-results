import Submission.RoundCharge

/-! # Counting the exceptional two-paths

Endpoint pairs and flags are ordered throughout, and diagonal endpoint pairs
are included (important for the local uniqueness test).
-/
namespace E713.Round
open Finset SimpleGraph Capture Normalize
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def pathSum (G : SimpleGraph V) (f : V → V → V → ℝ) : ℝ :=
  ∑ a ∈ arcs G, ∑ x ∈ N G a.2, f a.1 x a.2

lemma pathSum_end (G : SimpleGraph V) (f : V → V → V → ℝ) :
    pathSum G f = ∑ u, ∑ x, ∑ v ∈ common G u x, f u x v := by
  have row (v : V) : N G v = univ.filter fun x => G.Adj x v := by ext; simp [G.adj_comm (v := v)]
  rw [pathSum, arcs_rows G (fun u v => ∑ x ∈ N G v, f u x v)]
  apply sum_congr rfl; intro u _
  have inner (v : V) : (∑ x ∈ N G v, f u x v) = ∑ x, if G.Adj x v then f u x v else 0 := by
    rw [row,sum_filter]
  simp_rw [inner]; rw [sum_comm]; apply sum_congr rfl; intro x _
  rw [← sum_filter]; congr 1; ext; simp


lemma pathSum_mid (G : SimpleGraph V) (f : V → V → V → ℝ) :
    pathSum G f = ∑ v, ∑ u ∈ N G v, ∑ x ∈ N G v, f u x v := by
  rw [pathSum, arcs_flip G (fun v u => ∑ x ∈ N G v, f u x v), arcs_rows G (fun v u => ∑ x ∈ N G v, f u x v)]

lemma pathSum_pred (G : SimpleGraph V) (p : V → V → Prop) [DecidableRel p] :
    pathSum G (fun u x _ => if p u x then 1 else 0) =
    ∑ u, ∑ x, if p u x then (cg G u x : ℝ) else 0 := by
  rw [pathSum_end]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro x _
  by_cases h : p u x <;> simp [h,common_card]

lemma pathSum_mono {G : SimpleGraph V} {f g : V → V → V → ℝ}
    (h : ∀ u x v, G.Adj u v → G.Adj x v → f u x v ≤ g u x v) : pathSum G f ≤ pathSum G g :=
  sum_le_sum fun _ ha => sum_le_sum fun _ hx => h _ _ _ (mem_arcs.mp ha) (memN.mp hx).symm

lemma pathSum_add (G : SimpleGraph V) (f g : V → V → V → ℝ) :
    pathSum G (fun u x v => f u x v + g u x v) = pathSum G f + pathSum G g := by
  simp only [pathSum,sum_add_distrib]

def outside {G : SimpleGraph V} (L : Layout G) (u x v : V) : Prop := ¬ common G u x ⊆ L.chunk u v

lemma err_paths {G : SimpleGraph V} (L : Layout G) :
    pathSum G (fun u x v => if outside L u x v then 1 else 0) = layoutErr L := by
  rw [pathSum_end]
  have fiber (u x : V) : common G u x = univ.filter fun v => G.Adj u v ∧ G.Adj x v := by ext; simp
  have out (u x v : V) : outside L u x v ↔ ∃ w, G.Adj u w ∧ G.Adj x w ∧ w ∉ L.chunk u v := by
    simp only [outside, Finset.not_subset, memCommon]; grind
  simp only [layoutErr, card_filter, Fintype.sum_prod_type, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, fiber, sum_filter, out]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro v _
  by_cases hu : G.Adj u v <;> by_cases hx : G.Adj x v <;> simp [hu,hx]

def nonFour (G : SimpleGraph V) : ℕ := ∑ u, ∑ x, if cg G u x ≠ 4 then cg G u x else 0

lemma tail_paths (G : SimpleGraph V) :
    pathSum G (fun u x _ => if 4 < cg G u x then 1 else 0) = tailMass G 4 := by
  simpa only [tailMass,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using pathSum_pred G (fun u x => 4 < cg G u x)

lemma ne_paths (G : SimpleGraph V) :
    pathSum G (fun u x _ => if cg G u x ≠ 4 then 1 else 0) = nonFour G := by
  simpa only [nonFour,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using pathSum_pred G (fun u x => cg G u x ≠ 4)

/-- A path with more than four witnesses either fails the layout test or
uses an exceptional flag; the latter flags cost at most the trim each. -/
theorem tail_le {G : SimpleGraph V} (L : Layout G) {D : ℝ} (trim : DegTrim D G) :
    (tailMass G 4 : ℝ) ≤ layoutErr L + ((offSize L).card : ℝ) * (D * rt V) := by
  let f (u x v : V) : ℝ := if outside L u x v then 1 else 0
  let g (u _ v : V) : ℝ := if (L.chunk u v).card ≠ 4 ∨ (L.chunk v u).card ≠ 4 then 1 else 0
  have pay (u x v : V) : (if 4 < cg G u x then (1:ℝ) else 0) ≤ f u x v + g u x v := by
    have h (a : 4 < cg G u x) (b : (L.chunk u v).card = 4) : outside L u x v := by
      intro sub; have c := card_le_card sub; rw [common_card, b] at c; omega
    dsimp only [f,g]
    split_ifs <;> grind
  have hs := pathSum_mono (G := G) (f := fun u x (_ : V) => if 4 < cg G u x then 1 else 0)
    (fun u x v _ _ => pay u x v)
  rw [tail_paths, pathSum_add G f g, show pathSum G f = layoutErr L from err_paths L] at hs
  apply hs.trans; apply add_le_add_right
  calc pathSum G g = ∑ a ∈ offSize L, (G.degree a.2 : ℝ) := by
         simp only [pathSum,g,offSize,sum_filter,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]
         apply sum_congr rfl; intro a _; split <;> simp
       _ ≤ ∑ _a ∈ offSize L, D * rt V := sum_le_sum fun a _ => trim a.2
       _ = _ := by simp

lemma sum_codegrees (G : SimpleGraph V) :
    (∑ u, ∑ x, (cg G u x : ℝ)) = ∑ v, (G.degree v : ℝ)^2 := by
  have e := (pathSum_end G (fun _ _ _ => 1)).symm.trans (pathSum_mid G (fun _ _ _ => 1))
  simpa only [sum_const,nsmul_eq_mul,common_card,card_neighborFinset_eq_degree,mul_one,sq] using e

/-- Below four, the mass is at most three times the deficit. Above four,
the entire mass is already controlled, including that on the diagonal. -/
theorem nonFour_le (G : SimpleGraph V) :
    (nonFour G : ℝ) ≤ 24 * ((Fintype.card V : ℝ)^2 - rt V * ec G) + 4 * tailMass G 4 := by
  have num (c : ℕ) : (if c ≠ 4 then (c:ℝ) else 0) + 3*c ≤ 12 + 4*(if 4 < c then (c:ℝ) else 0) := by
    by_cases h : 4 < c
    · simp [h, Nat.ne_of_gt h]; linarith
    by_cases e : c = 4
    · simp [e]; norm_num
    have b : (c:ℝ) ≤ 3 := by exact_mod_cast (by omega : c ≤ 3)
    simp [e,h]; linarith
  have total := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun x _ => num (cg G u x)
  simp only [sum_add_distrib, ← mul_sum, sum_const,card_univ,nsmul_eq_mul] at total
  simp only [tailMass,nonFour,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  rw [sum_codegrees] at total
  linarith only [total,variance_eq G,variance_nonneg G]

/-- Failed endpoint choices for a particular flag. -/
def misses {G : SimpleGraph V} (L : Layout G) (u v : V) : Finset V :=
  (N G v).filter fun x => cg G u x ≠ 4 ∨ outside L u x v

lemma misses_total {G : SimpleGraph V} (L : Layout G) :
    (∑ a ∈ arcs G, ((misses L a.1 a.2).card : ℝ)) ≤ nonFour G + (layoutErr L : ℝ) := by
  let f (u x _ : V) : ℝ := if cg G u x ≠ 4 then 1 else 0
  let g (u x v : V) : ℝ := if outside L u x v then 1 else 0
  have pay (u x v : V) : (if cg G u x ≠ 4 ∨ outside L u x v then (1:ℝ) else 0) ≤ f u x v + g u x v := by
    by_cases a : cg G u x = 4 <;> by_cases b : outside L u x v <;> simp [a,b,f,g]
  have total := pathSum_mono (G := G) (fun u x v _ _ => pay u x v)
  rw [pathSum_add G f g, show pathSum G f = nonFour G from ne_paths G,
    show pathSum G g = layoutErr L from err_paths L] at total
  simpa only [misses,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,pathSum] using total

lemma sees_chunk {G : SimpleGraph V} {L : Layout G} {u v x : V}
    (p : (L.chunk u v).card = 4) (hx : x ∈ N G v) (ok : x ∉ misses L u v) : L.chunk u v ⊆ N G x := by
  have h : ¬ (cg G u x ≠ 4 ∨ outside L u x v) := fun h => ok (mem_filter.mpr ⟨hx,h⟩)
  have sub : common G u x ⊆ L.chunk u v := not_not.mp (not_or.mp h).2
  have eq := eq_of_subset_of_card_le sub (by rw [p, common_card, not_not.mp (not_or.mp h).1])
  exact eq ▸ (inter_subset_right : common G u x ⊆ N G x)

end
end E713.Round
