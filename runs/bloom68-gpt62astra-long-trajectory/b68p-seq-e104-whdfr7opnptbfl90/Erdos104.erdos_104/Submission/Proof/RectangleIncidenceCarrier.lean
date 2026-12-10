import Submission.Proof.RectangleIncidence
import Submission.Proof.RectangleIncidenceCount

/-! # Interface to genuine scalar charts of carriers
The geometric no-web assertion belongs to the application. Restoring physical
centers needs a successful scalar assignment and a multiplicity bound; these
are deliberately explicit, not consequences of abstract rectangle rank. -/
namespace Audit104.RectangleIncidence
noncomputable section
open IntermediateField Finset
open scoped Classical
variable {k v : Type} [Field k] [Algebra k ℝ] [Fintype v] {S : ℝ → ℝ → ℝ → Prop}

/-- Compose with §3 using the no-web test only at successful generic **pairs**. -/
theorem Presentation.rank_of_no_form [Algebra k ℂ] [IsScalarTower k ℝ ℂ] (P : Presentation k v S) (hp : FinitePairs S)
    (K : IntermediateField k ℂ) [Algebra.IsAlgebraic k K]
    (hn : ∀ x y z : ℝ, AlgebraicIndependent k ![x,y] → S x y z → ¬LocalSeparated K (x:ℂ) (y:ℂ) (z:ℂ)) :
    RankFour k S := fun _ _ _ hi hs ↦ P.rank_four hp K hi hs (hn _ _ _ (independent_corner hi 0 0) (hs 0 0))

/-- A bounded number of *distinct objects* assigned to each genuine scalar
triple. No independence condition is imposed on their actual assigned labels. -/
theorem assigned_bound {γ : Type*} {T : Finset γ} {X Y Z : Finset ℝ} (x y z : γ → ℝ)
    (hs : ∀ t ∈ T, x t ∈ X ∧ y t ∈ Y ∧ z t ∈ Z ∧ S (x t) (y t) (z t)) {M : ℕ}
    (hm : ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z, (T.filter fun t ↦ x t=a ∧ y t=b ∧ z t=c).card ≤ M) :
    T.card ≤ tripleCount S X Y Z*M := by
  rw [card_eq_sum_card_fiberwise (f := z) (fun t h ↦ (hs t h).2.2.1),tripleCount,sum_mul]
  apply sum_le_sum; intro c hc
  apply bucket_bound (fun t ↦ (x t,y t))
  · intro t ht; obtain ⟨h,e⟩ := mem_filter.mp ht; obtain ⟨ha,hb,_,H⟩ := hs t h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,e ▸ H⟩
  · intro p hp; obtain ⟨hp,_⟩ := mem_filter.mp hp; obtain ⟨ha,hb⟩ := mem_product.mp hp
    apply le_trans (card_le_card ?_) (hm p.1 ha p.2 hb c hc)
    intro t ht; obtain ⟨h,e⟩ := mem_filter.mp ht; obtain ⟨h,hz⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h,congrArg Prod.fst e,congrArg Prod.snd e,hz⟩

theorem Presentation.carrier_count [Countable k] (P : Presentation k v S) (hf : FinitePairs S) (hr : RankFour k S)
    {V A : ℕ} (hV : Fintype.card v ≤ V) (hA : P.tests.card ≤ A) (d : ℕ) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d)
    {X Y Z : Finset ℝ} {n : ℕ} (hx : X.card ≤ n) (hy : Y.card ≤ n) (hz : Z.card ≤ n)
    {γ : Type*} (T : Finset γ) (x y z : γ → ℝ) (hs : ∀ t ∈ T, x t ∈ X ∧ y t ∈ Y ∧ z t ∈ Z ∧ S (x t) (y t) (z t))
    {M : ℕ} (hm : ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z, (T.filter fun t ↦ x t=a ∧ y t=b ∧ z t=c).card ≤ M) :
    (T.card : ℝ) ≤ (M * (formatPrice V A d+1) : ℕ) * (n:ℝ)^((11:ℝ)/6) := by
  have h := P.three_list_count hf hr hV hA d hd X Y Z n hx hy hz
  have ht : (T.card:ℝ) ≤ (tripleCount S X Y Z : ℝ)*M := by exact_mod_cast assigned_bound x y z hs hm
  exact ht.trans ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg M)).trans (by push_cast; ring_nf; exact le_rfl))

end
end Audit104.RectangleIncidence
