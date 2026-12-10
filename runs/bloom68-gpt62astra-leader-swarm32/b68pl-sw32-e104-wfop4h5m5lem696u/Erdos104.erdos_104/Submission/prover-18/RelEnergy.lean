import FormalConjecturesUtil

/-! Incidence energy for a family of bounded-degree finite correspondences (prover-14). -/
open Finset Filter Asymptotics
namespace Erdos104.RelEnergy
variable {α β κ : Type*}

def triples (A : Finset α) (P : Finset κ) (F : κ → α → Finset β) : ℕ := ∑ s ∈ A, ∑ p ∈ P, (F p s).card

def traceTotal [DecidableEq κ] (P : Finset κ) (T : κ × κ → Finset (β × β)) : ℕ := ∑ u ∈ P.offDiag, (T u).card

lemma pair_energy [DecidableEq β] (A : Finset α) (U V : α → Finset β) (T : Finset (β × β)) (K : ℕ)
    (hcol : ∀ x : β, (A.filter (x ∈ U ·)).card ≤ K) (hT : ∀ s ∈ A, U s ×ˢ V s ⊆ T) :
    ∑ s ∈ A, (U s).card * (V s).card ≤ K * T.card := by
  classical
  let r (s : α) (u : β × β) := u ∈ U s ×ˢ V s
  have ha (s : α) (hs : s ∈ A) : T.bipartiteAbove r s = U s ×ˢ V s := by
    ext u; exact ⟨fun h ↦ (mem_bipartiteAbove r).mp h |>.2,fun h ↦ (mem_bipartiteAbove r).mpr ⟨hT s hs h,h⟩⟩
  have hb (u : β × β) : A.bipartiteBelow r u ⊆ A.filter (u.1 ∈ U ·) := by
    intro s hs; obtain ⟨hs,hsu⟩ := (mem_bipartiteBelow r).mp hs; exact mem_filter.mpr ⟨hs,(mem_product.mp hsu).1⟩
  calc
    _ = ∑ s ∈ A, (T.bipartiteAbove r s).card := by apply sum_congr rfl; intro s hs; rw [ha s hs, card_product]
    _ = ∑ u ∈ T, (A.bipartiteBelow r u).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _u ∈ T, K := sum_le_sum fun u _ ↦ (card_le_card (hb u)).trans (hcol u.1)
    _ = _ := by simp [mul_comm]

theorem sq_triples_le [DecidableEq β] [DecidableEq κ] (A : Finset α) (P : Finset κ)
    (F : κ → α → Finset β) (T : κ × κ → Finset (β × β)) (D K : ℕ)
    (hrow : ∀ p ∈ P, ∀ s ∈ A, (F p s).card ≤ D) (hcol : ∀ p ∈ P, ∀ x : β, (A.filter (x ∈ F p ·)).card ≤ K)
    (hT : ∀ u ∈ P.offDiag, ∀ s ∈ A, F u.1 s ×ˢ F u.2 s ⊆ T u) :
    (triples A P F)^2 ≤ A.card * (P.card * A.card * D^2 + K * traceTotal P T) := by
  classical
  let g (u : κ × κ) (s : α) := (F u.1 s).card * (F u.2 s).card
  have he : ∑ s ∈ A, (∑ p ∈ P, (F p s).card)^2 = ∑ u ∈ P ×ˢ P, ∑ s ∈ A, g u s := by
    rw [sum_comm]; apply sum_congr rfl; intro s _; simp only [sq,sum_mul,mul_sum,sum_product,g]; exact sum_comm
  have hd : ∑ u ∈ P.diag, ∑ s ∈ A, g u s ≤ P.card * A.card * D^2 := by
    calc
      _ ≤ ∑ _u ∈ P.diag, ∑ _s ∈ A, D^2 := by
        apply sum_le_sum; intro u hu; apply sum_le_sum; intro s hs
        obtain ⟨hp,h⟩ := mem_diag.mp hu; have hq : u.2 ∈ P := h ▸ hp
        exact (Nat.mul_le_mul (hrow _ hp _ hs) (hrow _ hq _ hs)).trans_eq (sq D).symm
      _ = _ := by simp [mul_assoc]
  have ho : ∑ u ∈ P.offDiag, ∑ s ∈ A, g u s ≤ K * traceTotal P T := by
    rw [traceTotal,mul_sum]; apply sum_le_sum; intro u hu
    exact pair_energy A (F u.1) (F u.2) (T u) K (hcol _ (mem_offDiag.mp hu).1) (hT u hu)
  calc
    _ ≤ A.card * ∑ s ∈ A, (∑ p ∈ P, (F p s).card)^2 := by
      exact_mod_cast (sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun s ↦ ∑ p ∈ P, (F p s).card))
    _ ≤ _ := by rw [he, ← P.diag_union_offDiag, sum_union P.disjoint_diag_offDiag]; exact Nat.mul_le_mul_left _ (Nat.add_le_add hd ho)

theorem card_edges_eq_triples (A : Finset α) (P : Finset κ) (B : Finset β)
    (r : α → κ → β → Prop) [∀ s p x, Decidable (r s p x)] :
    ((A ×ˢ P ×ˢ B).filter (fun t ↦ r t.1 t.2.1 t.2.2)).card = triples A P (fun p s ↦ B.filter (r s p)) := by
  simp only [triples, card_filter, sum_product]

theorem isLittleO_of_sq_energy (M I : ℕ → ℕ) (D K : ℕ) (h : ∀ n, (M n)^2 ≤ n * (D * n^2 + K * I n))
    (hI : (fun n ↦ (I n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n:ℝ)^3)) :
    (fun n ↦ (M n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) := by
  have hbase : (fun n : ℕ ↦ (n:ℝ)^2) =o[atTop] (fun n : ℕ ↦ (n:ℝ)^3) :=
    (isLittleO_pow_pow_atTop_of_lt (𝕜:=ℝ) (by decide : 2 < 3)).natCast_atTop
  have hs := (hbase.const_mul_left (D:ℝ)).add (hI.const_mul_left (K:ℝ))
  apply IsLittleO.of_bound; intro ε hε
  filter_upwards [isLittleO_iff.mp hs (c:=ε^2) (by positivity)] with n hn
  change ‖(D:ℝ)*(n:ℝ)^2+(K:ℝ)*(I n:ℝ)‖ ≤ ε^2 * ‖(n:ℝ)^3‖ at hn
  rw [Real.norm_of_nonneg (by positivity),norm_pow,Real.norm_natCast] at hn
  simp only [norm_pow,Real.norm_natCast]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  calc
    (M n:ℝ)^2 ≤ (n:ℝ) * ((D:ℝ)*(n:ℝ)^2 + (K:ℝ)*(I n:ℝ)) := by exact_mod_cast h n
    _ ≤ (n:ℝ)*(ε^2*(n:ℝ)^3) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

theorem triples_isLittleO [DecidableEq κ] [DecidableEq β] (A : ℕ → Finset α) (P : ℕ → Finset κ)
    (F : ℕ → κ → α → Finset β) (T : ℕ → κ × κ → Finset (β × β)) (D K : ℕ)
    (hA : ∀ n, (A n).card ≤ n) (hP : ∀ n, (P n).card ≤ n)
    (hrow : ∀ n, ∀ p ∈ P n, ∀ s ∈ A n, (F n p s).card ≤ D)
    (hcol : ∀ n, ∀ p ∈ P n, ∀ x : β, ((A n).filter (x ∈ F n p ·)).card ≤ K)
    (hT : ∀ n, ∀ u ∈ (P n).offDiag, ∀ s ∈ A n, F n u.1 s ×ˢ F n u.2 s ⊆ T n u)
    (htiny : (fun n ↦ (traceTotal (P n) (T n) : ℝ)) =o[atTop] (fun n : ℕ ↦ (n:ℝ)^3)) :
    (fun n ↦ (triples (A n) (P n) (F n) : ℝ)) =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) := by
  apply isLittleO_of_sq_energy _ _ (D^2) K _ htiny
  intro n; apply (sq_triples_le (A n) (P n) (F n) (T n) D K (hrow n) (hcol n) (hT n)).trans
  rw [mul_comm (D^2) (n^2), sq n]; gcongr <;> first | exact hA n | exact hP n

end Erdos104.RelEnergy
