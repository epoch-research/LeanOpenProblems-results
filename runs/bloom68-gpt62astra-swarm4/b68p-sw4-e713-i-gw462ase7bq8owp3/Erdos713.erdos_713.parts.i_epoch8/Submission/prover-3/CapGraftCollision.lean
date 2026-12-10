import Submission.CapPreparationDefs
import Mathlib.Algebra.Order.BigOperators.Expect

/-! A product-space collision bound. Only atoms *outside the slot's own private list*
need be bounded. The lists themselves may be arbitrarily large. -/
namespace Cap713.Sample
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Expose all coordinates except `a`. A comparison against any other coordinate
uses the one-coordinate bound, with no restriction on that other distribution. -/
private lemma split_expect_le {B : Type*} [Fintype B] {D : B → Type*}
    [∀ b, Fintype (D b)] [∀ b, Nonempty (D b)] {a b : B} (hne : b ≠ a)
    (T : D a → D b → ℝ) {δ : ℝ} (h : ∀ y, 𝔼 x, T x y ≤ δ) :
    𝔼 f : (∀ i, D i), T (f a) (f b) ≤ δ := by
  classical
  let B' := {i : B // i ≠ a}
  let b' : B' := ⟨b,hne⟩
  let F := ∀ i : B', D i.val
  calc
    _ = 𝔼 p : D a × F, T p.1 (p.2 b') :=
      Fintype.expect_equiv (Equiv.piSplitAt a D) _ _ (fun _ => rfl)
    _ = 𝔼 x : D a, 𝔼 f : F, T x (f b') := by
      simpa only [univ_product_univ] using expect_product' (univ : Finset (D a)) (univ : Finset F) (fun x f => T x (f b'))
    _ = 𝔼 f : F, 𝔼 x : D a, T x (f b') := expect_comm _ _ _
    _ ≤ _ := expect_le univ_nonempty (fun f _ => h (f b'))

set_option maxHeartbeats 1200000 in
/-- Independent injective maps have a simultaneous injective realization if the off-list
point masses are less than one over the square of the total number of slots. The union
bound counts *ordered* pairs: a collision is charged to a slot outside its own list. -/
theorem choose_collision_free {B V : Type*} [Fintype B] [DecidableEq V]
    {S D : B → Type*} [∀ b, Fintype (S b)] [∀ b, Fintype (D b)] [∀ b, Nonempty (D b)]
    (lab : ∀ b, D b → (S b ↪ V)) (home : B → Finset V)
    (sep : ∀ a b, a ≠ b → Disjoint (home a) (home b)) (δ : ℝ) (hδ : 0 ≤ δ)
    (small : (Fintype.card (Sigma S) : ℝ)^2 * δ < 1)
    (atom : ∀ b (i : S b) z, z ∉ home b →
      ((univ.filter fun x : D b => lab b x i = z).card : ℝ) ≤ δ * Fintype.card (D b)) :
    ∃ f : ∀ b, D b, Function.Injective (fun i : Sigma S => lab i.1 (f i.1) i.2) := by
  classical
  let bad (i j : Sigma S) (x : D i.1) (y : D j.1) : ℝ :=
    if i.1 ≠ j.1 ∧ lab i.1 x i.2 = lab j.1 y j.2 ∧ lab j.1 y j.2 ∉ home i.1 then 1 else 0
  have mean (i j : Sigma S) : 𝔼 f : (∀ b, D b), bad i j (f i.1) (f j.1) ≤ δ := by
    by_cases hb : j.1 = i.1
    · simpa [bad,hb] using hδ
    apply split_expect_le hb
    intro y
    by_cases hz : lab j.1 y j.2 ∈ home i.1
    · simpa [bad,hz] using hδ
    have hz' (x : D i.1) : bad i j x y = if lab i.1 x i.2 = lab j.1 y j.2 then 1 else 0 := by
      unfold bad; split_ifs <;> tauto
    simp only [hz',Fintype.expect_eq_sum_div_card,sum_boole]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos))).mpr (atom _ _ _ hz)
  let count (f : ∀ b, D b) := ∑ ij : Sigma S × Sigma S, bad ij.1 ij.2 (f ij.1.1) (f ij.2.1)
  have avg : 𝔼 f, count f < 1 := by
    dsimp only [count]; rw [expect_sum_comm]
    calc
      _ ≤ ∑ _ij : Sigma S × Sigma S, δ := sum_le_sum (fun ij _ => mean ij.1 ij.2)
      _ < 1 := by simpa [Fintype.card_prod,pow_two,mul_assoc] using small
  obtain ⟨f,_,hf⟩ := exists_lt_of_expect_lt univ_nonempty avg
  have safe (i j : Sigma S) (hne : i.1 ≠ j.1) (he : lab i.1 (f i.1) i.2 = lab j.1 (f j.1) j.2) :
      lab j.1 (f j.1) j.2 ∈ home i.1 := by
    by_contra ho
    have hc := single_le_sum (f := fun ij : Sigma S × Sigma S => bad ij.1 ij.2 (f ij.1.1) (f ij.2.1))
      (fun ij _ => by dsimp only [bad]; split <;> norm_num) (mem_univ (i,j))
    change bad i j (f i.1) (f j.1) ≤ count f at hc
    unfold bad at hc; rw [if_pos ⟨hne,he,ho⟩] at hc
    exact hf.not_ge hc
  refine ⟨f,?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  by_cases hb : a = b
  · subst b; exact congrArg (Sigma.mk a) ((lab a (f a)).injective he)
  change lab a (f a) i = lab b (f b) j at he
  have ha := safe ⟨a,i⟩ ⟨b,j⟩ hb he
  have hb' := safe ⟨b,j⟩ ⟨a,i⟩ (Ne.symm hb) he.symm
  exact (Finset.disjoint_left.mp (sep a b hb) ha (he ▸ hb')).elim

end
end Cap713.Sample
