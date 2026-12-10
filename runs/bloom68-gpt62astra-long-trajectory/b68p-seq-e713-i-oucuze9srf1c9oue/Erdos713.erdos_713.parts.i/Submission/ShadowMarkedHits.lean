import Submission.ShadowMarkedBoard
import Submission.ShadowMarkedRamsey

/-! Charging only eligible blue triples hit in the seven specified Fano rows. -/
namespace Shadow713.Marked
open Finset Function SimpleGraph LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def Test (b : ℕ) := ∀ c : Finset (Fin b) → Bool, ∃ (f : Fin 7 ↪ Fin b) (p : Bool),
    ∀ u ⊆ univ.image f, u.card = 3 → c u = p

namespace Board
variable {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph V} {R : Finset (V × V)} (A : Board G R X)

private theorem local_hits {b T : ℕ} (hb : Test b) (z : V) (D : Finset (Finset X)) (hD : D ⊆ A.blue T)
    (hhit : ∀ x ∈ blueCopies rows (A.blue T), ∃ i, tripleSet (x ∘ rows i) ∈ D)
    (hno : ¬ ∃ f : ClosedLift G, (f.role 6,f.role 13) ∈ R) :
    ((A.S z).card : ℝ)^3 ≤ (b:ℝ)^2 * (A.bad T z).card * (A.S z).card +
      27*(b:ℝ)^3 * (D.filter fun u ↦ z ∈ A.pool T u).card := by
  apply sample_cubic _ _ _ (fun u hu ↦ (A.mem_blue.mp (hD (mem_filter.mp hu).1)).1.le)
  intro f; by_cases h : ∃ i j, i ≠ j ∧ ((f i).val,(f j).val) ∈ A.bad T z
  · exact Or.inl h
  right
  let F (i : Fin b) : X := f i
  have hp {i j : Fin b} (hne : i ≠ j) : A.pass T z (F i) (F j) := by
    by_contra hbad; exact h ⟨i,j,hne,mem_filter.mpr ⟨mem_product.mpr ⟨(f i).2,(f j).2⟩,hbad⟩⟩
  have hG : Injective (A.g ∘ F) := by intro i j he; by_contra hn; exact (hp hn).1 he
  have hF : Injective F := hG.of_comp
  let col (u : Finset (Fin b)) : Bool := decide (limit T ≤ (A.pool T (u.image F)).card)
  obtain ⟨a,k,hk⟩ := hb col
  let x := F ∘ a
  have hx : Injective x := hF.comp a.injective
  let U (i : Fin 7) := tripleSet (a ∘ rows i)
  let Q (i : Fin 7) := tripleSet (x ∘ rows i)
  have hsub (i) : U i ⊆ univ.image a := by
    intro j hj; simp only [U,tripleSet,mem_image] at hj; obtain ⟨l,_,rfl⟩ := hj; exact mem_image_of_mem _ (mem_univ _)
  have he (i) : (U i).image F = Q i := by simp [U,Q,x,tripleSet,image_image,comp_def]
  have color (i) : decide (limit T ≤ (A.pool T (Q i)).card) = k := by
    simpa only [col,he] using hk (U i) (hsub i) (card_tripleSet (a.injective.comp (rows_linear.1 i)))
  have elig (i) : z ∈ A.pool T (Q i) := by
    apply A.mem_pool.mpr; constructor
    · intro u hu; obtain ⟨j,_,rfl⟩ := mem_image.mp hu; apply (f _).2
    · intro u hu v hv huv; obtain ⟨j,_,rfl⟩ := mem_image.mp hu; obtain ⟨l,_,rfl⟩ := mem_image.mp hv
      exact hp fun he ↦ huv (congrArg F he)
  cases k with
  | true => exact (hno (A.red_lift x hx (hG.comp a.injective) (fun i ↦ of_decide_eq_true (color i)))).elim
  | false =>
    have hc : x ∈ blueCopies rows (A.blue T) := mem_blueCopies.mpr ⟨hx,fun i ↦ A.mem_blue.mpr
      ⟨card_tripleSet (hx.comp (rows_linear.1 i)),⟨z,elig i⟩,lt_of_not_ge (of_decide_eq_false (color i))⟩⟩
    obtain ⟨i,hi⟩ := hhit x hc
    let r := a ∘ rows i
    have hr : Injective r := a.injective.comp (rows_linear.1 i)
    exact ⟨Q i,mem_filter.mpr ⟨hi,elig i⟩,r 0,r 1,r 2,hr.ne (by decide),hr.ne (by decide),hr.ne (by decide),
      in_triple (x ∘ rows i) 0,in_triple (x ∘ rows i) 1,in_triple (x ∘ rows i) 2⟩

/-- Uniform in the deletion set. A good sample in each local test needs to
be hit in a Fano row, not in an arbitrary triple of a complete 3-graph. -/
theorem hit_budget {b T s : ℕ} (hb : Test b) (hs : ∀ z, (A.S z).card ≤ s)
    (D : Finset (Finset X)) (hD : D ⊆ A.blue T)
    (hhit : ∀ x ∈ blueCopies rows (A.blue T), ∃ i, tripleSet (x ∘ rows i) ∈ D)
    (hno : ¬ ∃ f : ClosedLift G, (f.role 6,f.role 13) ∈ R) :
    ∑ z, ((A.S z).card : ℝ)^3 ≤ (b:ℝ)^2 * s * ∑ z, ((A.bad T z).card : ℝ) +
      27*(b:ℝ)^3*(limit T)*D.card := by
  have hcount : ∑ z, (D.filter fun u ↦ z ∈ A.pool T u).card ≤ D.card * limit T := by
    calc _ = ∑ u ∈ D, (univ.filter fun z ↦ z ∈ A.pool T u).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
         _ ≤ ∑ _u ∈ D, limit T := sum_le_sum fun u hu ↦ by simpa only [filter_mem_eq_inter,univ_inter] using (A.mem_blue.mp (hD hu)).2.2.le
         _ = _ := by simp
  calc _ ≤ ∑ z, ((b:ℝ)^2*s*(A.bad T z).card + 27*(b:ℝ)^3*(D.filter fun u ↦ z ∈ A.pool T u).card) := by
         apply sum_le_sum; intro z _; refine (A.local_hits hb z D hD hhit hno).trans ?_
         apply add_le_add_left; rw [mul_right_comm]; gcongr; exact_mod_cast hs z
       _ ≤ _ := by
         rw [sum_add_distrib,← mul_sum,← mul_sum]; apply add_le_add_right
         rw [mul_assoc (27*(b:ℝ)^3),mul_comm (limit T : ℝ)]; gcongr; exact_mod_cast hcount

end Board
end
end Shadow713.Marked
