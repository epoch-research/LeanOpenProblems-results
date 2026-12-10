import Submission.RouteCopy
import Submission.RouteLayout
import Submission.RouteBank

/-! ### The local routing obstruction for the split-quadrangle fan -/
namespace Erdos713.Routing
open Erdos713.Fan Finset Filter SimpleGraph
set_option backward.isDefEq.respectTransparency false
set_option linter.style.existsImplication false

private lemma leaky_card_le {W : Type*} [Fintype W] (H : SimpleGraph W) (T : W → Finset W) (k : ℕ) (x : W) :
    (leaky H T k x).card ≤ ((Nbh H x) ×ˢ (Nbh H x)).card := by
  classical exact card_filter_le ..

/-- A positive total of leaky paths forces row banks, a global clean rectangle, and then the
literal forbidden graph. The cutoff parameter is independent of the order. -/
theorem negligible_leaky {r : ℕ} (hr : m₀ r ≤ m r) (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (T : W → Finset W),
        d^2 ≤ Fintype.card W → Fintype.card W ≤ 4*d^2 → (∀ x, (Nbh H x).card ≤ A*d) →
        (∀ x z, z ∉ T x → q * (Nbh H x ∩ Nbh H z).card ≤ d) → (G r).Free H →
        B * (∑ x, (leaky H T (m r) x).card) ≤ (Fintype.card W)^2 := by
  classical
  obtain ⟨c,q,hc,hq,banks⟩ := exists_many_banks_uniform.{0} (width r) (m r) (budget r) A (2*B)
    (by positivity) hA
  let C := c + 2*B*A^2
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨q,hq,?_⟩
  filter_upwards [exists_layout.{0,0,0} Row (Col ⊕ Line) A C hC, eventually_ge_atTop q] with d launch hd
  intro W _ _ H T hlo hhi hdeg ht hfree
  let n := Fintype.card W
  have hn : 0 < n := lt_of_lt_of_le (pow_pos (hq.trans_le hd) 2) hlo
  let f (x : W) := (leaky H T (m r) x).card
  let X := univ.filter fun x ↦ d^2 ≤ 2*B*f x
  have memX (x : W) : x ∈ X ↔ d^2 ≤ 2*B*f x := by simp [X]
  by_contra! hmass
  change n^2 < B * ∑ x, f x at hmass
  have hrow (x : W) : f x ≤ A^2*n := calc
    _ ≤ ((Nbh H x) ×ˢ (Nbh H x)).card := leaky_card_le ..
    _ = ((Nbh H x).card)^2 := by rw [card_product, sq]
    _ ≤ (A*d)^2 := Nat.pow_le_pow_left (hdeg _) _
    _ ≤ A^2*n := by rw [mul_pow]; gcongr
  have hpt (x : W) : 2*B*f x ≤ n + (if x ∈ X then 2*B*A^2*n else 0) := by
    split_ifs with h
    · have h := Nat.mul_le_mul_left (2*B) (hrow x); simpa [mul_assoc] using h.trans (Nat.le_add_left _ n)
    · have h' := (memX x).not.mp h; omega
  have hs := sum_le_sum (s:=univ) (fun i _ ↦ hpt i)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_mem, univ_inter] at hs
  change 2*B*(∑ x, f x) ≤ n*n + 2*B*A^2*(X.card*n) at hs
  have hxsize : n ≤ 2*B*A^2*X.card := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    nlinarith only [hs, hmass]
  have hnt : n ≤ C*X.card := hxsize.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have bx (x : W) : ∃ P : Finset W, x∈X → d ≤ C*P.card ∧ P⊆Nbh H x ∧ ∀ p∈P,
      ∃ U : Finset W, d≤C*U.card ∧ U⊆Nbh H x ∧ p∉U ∧ ∀ b∈U, Bank H (width r) (m r) (budget r) x p b := by
    by_cases hx : x∈X
    · obtain ⟨P,hP,hPn,hu⟩ := banks d hd H x (T x) (hdeg x) ((memX x).mp hx) (ht x)
      refine ⟨P,fun _ ↦ ⟨hP.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),hPn,?_⟩⟩
      intro p hp
      obtain ⟨U,hu1,hu2,hu3,hu4⟩ := hu p hp
      exact ⟨U,hu3.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),hu1,hu2,hu4⟩
    · exact ⟨∅,fun h ↦ (hx h).elim⟩
  choose P hP using bx
  have bu (x p : W) : ∃ U : Finset W, x∈X → p∈P x → d≤C*U.card ∧ U⊆Nbh H x ∧ p∉U ∧
      ∀ b∈U, Bank H (width r) (m r) (budget r) x p b := by
    by_cases hx : x∈X ∧ p∈P x
    · obtain ⟨U,hu⟩ := (hP x hx.1).2.2 p hx.2
      exact ⟨U, fun _ _ ↦ hu⟩
    · exact ⟨∅,fun h₁ h₂ ↦ (hx ⟨h₁,h₂⟩).elim⟩
  choose U hU using bu
  obtain ⟨p,hp,⟨lay⟩⟩ := launch H X P U hlo hhi hnt hdeg fun x hx ↦ ⟨(hP x hx).1,(hP x hx).2.1,
    fun j hj ↦ ⟨(hU x j hx hj).1,(hU x j hx hj).2.1,(hU x j hx hj).2.2.1⟩⟩
  exact hfree (contained_of_layout hr lay (fun x hx ↦ (hU x (p x) hx (hp x hx)).2.1)
    (fun x hx ↦ (hU x (p x) hx (hp x hx)).2.2.2))

end Erdos713.Routing
