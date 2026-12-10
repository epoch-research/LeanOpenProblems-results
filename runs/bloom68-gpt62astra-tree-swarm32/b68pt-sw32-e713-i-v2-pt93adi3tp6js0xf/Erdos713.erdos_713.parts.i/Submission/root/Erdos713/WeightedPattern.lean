import Submission.Erdos713.HubTemplate

/-! # Lower and upper bounds for finite weighted bipartite patterns

The complete bipartite lower estimate uses non-injective maps. This is intentional: the clean-up
of collisions in the configuration occurs later, under the path weights.
-/
namespace E713.Weight
open Fintype Finset
open scoped BigOperators Classical

lemma jensen {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0≤f x) (m : ℕ) :
    (𝔼 x, f x)^m ≤ 𝔼 x, f x^m := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [Fintype.expect_eq_sum_div_card, div_pow, pow_succ (Fintype.card X:ℝ), ←div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (pow_sum_div_card_le_sum_pow (s:=univ) (fun x _ => hf x) m)

lemma avg_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  simpa only [univ_product_univ] using expect_product univ univ f

lemma avg_pow {X : Type*} [Fintype X] (f : X → ℝ) (m : ℕ) :
    (𝔼 x, f x)^m = 𝔼 p : Fin m → X, ∏ i, f (p i) := by
  simpa using expect_pow univ f m

lemma bipartite_lower {V W : Type*} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    (A : V → W → ℝ) (hA : ∀ v w, 0 ≤ A v w) (l r : ℕ) :
    (𝔼 v, 𝔼 w, A v w)^(l*r) ≤ 𝔼 x : Fin l → V, 𝔼 y : Fin r → W, ∏ i, ∏ j, A (x i) (y j) := by
  have hh := jensen (fun w => 𝔼 v, A v w) (fun w => expect_nonneg (fun v _ => hA v w)) l
  rw [expect_comm univ univ (fun (w : W) v => A v w)] at hh
  calc
    _ = ((𝔼 v, 𝔼 w, A v w)^l)^r := pow_mul _ _ _
    _ ≤ (𝔼 w, (𝔼 v, A v w)^l)^r := by
      exact pow_le_pow_left₀ (pow_nonneg (expect_nonneg fun v _ => expect_nonneg fun w _ => hA v w) _) hh _
    _ = (𝔼 x : Fin l → V, 𝔼 w, ∏ i, A (x i) w)^r := by
      simp_rw [avg_pow (fun v => A v _) l]; rw [expect_comm]
    _ ≤ 𝔼 x : Fin l → V, (𝔼 w, ∏ i, A (x i) w)^r :=
      jensen _ (fun _ => expect_nonneg fun _ _ => prod_nonneg fun _ _ => hA _ _) r
    _ = _ := by
      apply expect_congr rfl
      intro x _
      rw [avg_pow]
      apply expect_congr rfl
      intro y _
      rw [Finset.prod_comm]

/-- Average over the joint placement of all roles equals the iterated average on the two parts. -/
lemma avg_roles {V : Type*} [Fintype V] (F : Pattern) (g : (F.Role → V) → ℝ) :
    (𝔼 a, g a) = 𝔼 x : Fin F.leftSize → V, 𝔼 y : Fin F.rightSize → V, g (Sum.elim x y) := by
  rw [← avg_prod (fun z : (Fin F.leftSize → V) × (Fin F.rightSize → V) => g (Sum.elim z.1 z.2))]
  apply Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow _ _ V)
  intro f; congr 1; funext z; cases z <;> rfl

/-- The normalized weight of `F` in a bounded dense kernel is bounded below by a positive real
depending only on `F` and the two kernel bounds. No simplicity condition on `F` is needed. -/
lemma pattern_lower {V : Type*} [Fintype V] [Nonempty V] (F : Pattern) (K : V → V → ℝ)
    {p C : ℝ} (hp : 0 ≤ p) (hC : 1 ≤ C) (hK : ∀ a b, 0 ≤ K a b ∧ K a b ≤ C)
    (hd : p ≤ 𝔼 a, 𝔼 b, K a b) :
    (p/C)^((F.leftSize*F.rightSize)*F.edgeCount) ≤ 𝔼 a : F.Role → V,
      ∏ e, K (a (.inl (F.left e))) (a (.inr (F.right e))) := by
  let A (a b : V) := K a b/C
  have hc := zero_lt_one.trans_le hC
  have hA (a b : V) : 0 ≤ A a b ∧ A a b ≤ 1 :=
    ⟨div_nonneg (hK _ _).1 hc.le, (div_le_one hc).mpr (hK _ _).2⟩
  have hd' : p/C ≤ 𝔼 a, 𝔼 b, A a b := by
    dsimp only [A]; simp_rw [← expect_div]; exact div_le_div_of_nonneg_right hd hc.le
  let P (a : F.Role → V) := ∏ i : Fin F.leftSize, ∏ j : Fin F.rightSize, A (a (.inl i)) (a (.inr j))
  have hn a : 0 ≤ P a := prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hA _ _).1
  have hP : (p/C)^(F.leftSize*F.rightSize) ≤ 𝔼 a, P a := by
    apply (pow_le_pow_left₀ (div_nonneg hp hc.le) hd' _).trans
    rw [avg_roles F]; exact bipartite_lower A (fun _ _ => (hA _ _).1) _ _
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (div_nonneg hp hc.le) _) hP _).trans ((jensen P hn _).trans ?_)
  apply expect_le_expect; intro a _
  calc _ = ∏ _ : Fin F.edgeCount, P a := by simp
       _ ≤ _ := by
         refine prod_le_prod (fun e _ => hn a) (fun e _ => ?_)
         let i := F.left e; let j := F.right e
         let W u v := A (a (.inl u)) (a (.inr v))
         have h1 : P a ≤ ∏ v, W i v := by
           simpa [P,W] using (prod_le_prod_of_subset_of_le_one (f:=fun u => ∏ v, W u v)
             (singleton_subset_iff.mpr (mem_univ i))
             (fun u _ => prod_nonneg (fun _ _ => (hA _ _).1))
             (fun _ _ _ => prod_le_one (fun _ _ => (hA _ _).1) (fun _ _ => (hA _ _).2)))
         have h2 : (∏ v, W i v) ≤ W i j := by
           simpa using (prod_le_prod_of_subset_of_le_one (f:=W i) (singleton_subset_iff.mpr (mem_univ j))
             (fun _ _ => (hA _ _).1) (fun _ _ _ => (hA _ _).2))
         exact h1.trans (h2.trans (div_le_self (hK _ _).1 hC))

/-- Marginalizing unused iid uniform vertex labels. -/
lemma avg_restrict {V J : Type*} [Fintype V] [Nonempty V] [Fintype J] (s : Finset J)
    (g : (s → V) → ℝ) : (𝔼 a : J → V, g (fun j => a j.val)) = 𝔼 b, g b := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (·∈s) (fun _ => V)
  calc _ = 𝔼 p : (s → V) × ({j // j ∉ s} → V), g p.1 := Fintype.expect_equiv e _ _ fun _ => rfl
       _ = _ := by rw [avg_prod]; simp only [Fintype.expect_const]

lemma drop_factors {J : Type*} [Fintype J] (s : Finset J) (k : J → ℝ) {C : ℝ}
    (hk : ∀ i, 0 ≤ k i) (hk' : ∀ i ∉ s, k i ≤ C) :
    (∏ i, k i) ≤ C ^ (univ \ s).card * ∏ i ∈ s, k i := by
  classical
  rw [←prod_sdiff (f:=k) (subset_univ s)]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => hk _)
  grw [Finset.prod_le_prod (g:=fun _ => C) (fun i _ => hk i) (fun i h => hk' i (mem_sdiff.mp h).2)]
  simp
end E713.Weight

namespace E713.Pattern
/-- No repeated incidence: two distinct pattern edges form a forest. -/
def SimpleEdges (F : E713.Pattern) : Prop := Function.Injective fun e => (F.left e, F.right e)
end E713.Pattern
