import Submission.PathCapFamily
import Submission.PathCapRoute

/-! # Comparing raw ample observations with an endpoint-closed heavy part

It is not valid simply to declare a raw ample pair heavy in the admissible
population. At a light admissible tuple with more than `2*M` raw paths,
at least half its raw fibre is *inadmissible*. Charge to those paths.
-/
namespace E571.PathCap
open Finset SimpleGraph
noncomputable section
variable {n j : ℕ} {H : Host n}

open scoped Classical in
def allPaths (H : Host n) (j : ℕ) : Finset (Path H j) := univ

@[simp] lemma mem_allPaths (p : Path H j) : p ∈ allPaths H j := by classical simp [allPaths]

/-- Blocking the label at position one in every path would hit the entire
fibre, which is impossible at an ample ordered pair. -/
lemma ample_card {m : ℕ} {x z : Fin n} (hj : 2 ≤ j) (amp : Ample H j m x z) :
    m < #(fiber (allPaths H j) Path.ends (x,z)) := by
  classical
  let T := fiber (allPaths H j) Path.ends (x,z)
  by_contra! small
  obtain ⟨q,hq₁,hq₂,avoid⟩ := amp (T.image (·.pt 1)) (card_image_le.trans small)
  exact avoid 1 (by omega) (by omega) (mem_image_of_mem _ (mem_fiber.mpr ⟨mem_allPaths _,Prod.ext hq₁ hq₂⟩))

private lemma fiber_mono {α β : Type*} {S F : Finset α} (h : S ⊆ F) (key : α → β) (v : β) :
    fiber S key v ⊆ fiber F key v := by intro p hp; exact mem_fiber.mpr ⟨h (mem_fiber.mp hp).1,(mem_fiber.mp hp).2⟩

private lemma sum_fiber_le {α β : Type*} (F : Finset α) (key : α → β) (V : Finset β) :
    ∑ v ∈ V, #(fiber F key v) ≤ #F := by
  classical
  have h := (sum_card_fiberwise_eq_card_filter F V key).le.trans (card_filter_le ..)
  apply le_trans _ h; apply sum_le_sum; intro v _; apply card_le_card
  intro p hp; exact mem_filter.mpr (mem_fiber.mp hp)

open scoped Classical in
private lemma compare_aux (adm O : Finset (Path H j)) {M q c : ℕ} (hc : 1 ≤ c)
    (charge : ∀ u a b : ℕ, q < u → b+a = u → a ≤ M → u ≤ c*b)
    (large : ∀ p ∈ O, q < #(fiber (allPaths H j) Path.ends p.ends)) :
    #O ≤ #(heavyPart adm M) + c*#(allPaths H j \ adm) := by
  classical
  let keys := O.image Path.ends
  let raw := allPaths H j
  let bad := raw \ adm
  let good := heavyPart adm M
  have sub (F : Finset (Path H j)) : F ⊆ raw := fun _ _ => mem_allPaths _
  have sizes (v) : #(fiber bad Path.ends v) + #(fiber adm Path.ends v) = #(fiber raw Path.ends v) := by
    have eqn : fiber bad Path.ends v = fiber raw Path.ends v \ fiber adm Path.ends v := by
      ext p; simp [bad]; tauto
    rw [eqn]; apply card_sdiff_add_card_eq_card; exact fiber_mono (sub _) ..
  have bound (v) (hv : v ∈ keys) : #(fiber O Path.ends v) ≤ #(fiber good Path.ends v) + c*#(fiber bad Path.ends v) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    have rawLarge := large p hp
    have sz := sizes p.ends
    have hO := card_le_card (fiber_mono (sub O) Path.ends p.ends)
    by_cases he : M < #(fiber adm Path.ends p.ends)
    · have high : fiber adm Path.ends p.ends ⊆ fiber good Path.ends p.ends := by
        intro q hq; obtain ⟨ha,eqn⟩ := mem_fiber.mp hq; exact mem_fiber.mpr ⟨mem_filter.mpr ⟨ha,eqn ▸ he⟩,eqn⟩
      have := card_le_card high
      have hb : #(fiber bad Path.ends p.ends) ≤ c*#(fiber bad Path.ends p.ends) := by simpa using Nat.mul_le_mul_right (#(fiber bad Path.ends p.ends)) hc
      omega
    · exact hO.trans ((charge _ _ _ rawLarge sz (by omega)).trans (Nat.le_add_left ..))
  calc
    #O = ∑ v ∈ keys, #(fiber O Path.ends v) := by
      conv_lhs => rw [card_eq_sum_card_image Path.ends O]
      apply sum_congr (by ext; simp [keys]); intro v _; congr 1; ext p; simp
    _ ≤ _ := sum_le_sum bound
    _ = (∑ v ∈ keys, #(fiber good Path.ends v)) + c*(∑ v ∈ keys, #(fiber bad Path.ends v)) := by rw [sum_add_distrib,mul_sum]
    _ ≤ _ := Nat.add_le_add (sum_fiber_le good Path.ends keys) (Nat.mul_le_mul_left c (sum_fiber_le bad Path.ends keys))

open scoped Classical in
/-- Weight-free finite comparison, for *any* set of observed raw paths.
The bad paths used for charging need not themselves be in the observations. -/
theorem raw_comparison (adm O : Finset (Path H j)) {M : ℕ} (large : ∀ p ∈ O, 2*M < #(fiber (allPaths H j) Path.ends p.ends)) :
    #O ≤ #(heavyPart adm M) + 2*#(allPaths H j \ adm) :=
  compare_aux adm O (by decide) (fun _ _ _ _ _ _ => by omega) large

open scoped Classical in
/-- Same threshold for raw and admissible multiplicities. A light tuple
can cost up to `M+1` times its inadmissible population in this variant. -/
theorem raw_comparison_exact (adm O : Finset (Path H j)) {M : ℕ} (large : ∀ p ∈ O, M < #(fiber (allPaths H j) Path.ends p.ends)) :
    #O ≤ #(heavyPart adm M) + (M+1)*#(allPaths H j \ adm) := by
  apply compare_aux adm O (by omega) _ large
  intro u a b hq eqn hm
  have hb : 1 ≤ b := by omega
  have bound := Nat.mul_le_mul_left M hb
  nlinarith only [bound,eqn,hm]

end
end E571.PathCap
