import Submission.E101.Additive.SamplerBox

/-! # Counting dense slices and complete bipartite starts (with repetitions) -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace E101.Terminal.Sampler

/-- At scale `D` there are many slices with a fixed positive share of `A`
points. `D` need not be the actual number of slices. -/
theorem popular {α : Type*} (S : Finset α) (f : α → ℕ) {C D A K : ℕ}
    (hA : 0 < A) (hC : 0 < C) (size : S.card ≤ C*D) (cap : ∀ s ∈ S, f s ≤ A)
    (mass : D*A ≤ K*S.sum f) :
    ∃ H ⊆ S, D ≤ (2*K)*H.card ∧ ∀ s ∈ H, A ≤ (2*K*C)*f s := by
  let p s := A ≤ (2*K*C)*f s
  let H := S.filter p
  let J := S.filter (fun x => ¬p x)
  have bad : (2*K*C)*J.sum f ≤ (C*D)*A := calc
    _ = ∑ s ∈ J, (2*K*C)*f s := mul_sum ..
    _ ≤ ∑ _ ∈ J, A := sum_le_sum fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le
    _ ≤ _ := by simpa using Nat.mul_le_mul_right A ((card_filter_le ..).trans size)
  have e : H.sum f + J.sum f = S.sum f := sum_filter_add_sum_filter_not S p f
  have big : C*(D*A)+C*(D*A) ≤ (2*K*C)*(H.sum f)+(2*K*C)*(J.sum f) := by
    calc _ = (C+C)*(D*A) := by ring
         _ ≤ (C+C)*(K*S.sum f) := Nat.mul_le_mul_left _ mass
         _ = _ := by rw [←e]; ring
  have aux : C*(D*A) ≤ (2*K*C)*H.sum f := by rw [mul_assoc C D A] at bad; omega
  have hgood : D*A ≤ (2*K)*H.sum f := by
    rw [mul_comm (2*K) C,mul_assoc] at aux; exact Nat.le_of_mul_le_mul_left aux hC
  have top : H.sum f ≤ H.card*A := calc
    _ ≤ ∑ _ ∈ H, A := sum_le_sum fun s hs => cap s ((mem_filter.mp hs).1)
    _ = _ := by simp
  refine ⟨H,filter_subset ..,Nat.le_of_mul_le_mul_right (c := A) ?_ hA,fun _ h => (mem_filter.mp h).2⟩
  exact hgood.trans ((Nat.mul_le_mul_left _ top).trans_eq (by ring))

/-- Tuple box, in actual scalar coordinates. -/
def cube {α : Type*} (B : Finset α) (r : ℕ) : Finset (Fin r → α) := piFinset fun _ => B

theorem mem_cube {α : Type*} {B : Finset α} {r : ℕ} {x : Fin r → α} : x ∈ cube B r ↔ ∀ i, x i ∈ B := mem_piFinset

@[simp] theorem card_cube {α : Type*} (B : Finset α) (r : ℕ) : (cube B r).card = B.card^r := card_piFinset_const ..

/-- Clone the right vertex `r` times on all-passing pairs. -/
private theorem clone {α β : Type*} (X : Finset α) (Y : Finset β) (r : ℕ) (R : α → β → Prop)
    [∀ x y, Decidable (R x y)] {K : ℕ} (hy : 0 < Y.card)
    (mass : X.card*Y.card ≤ K*((X ×ˢ Y).filter (fun w => R w.1 w.2)).card) :
    X.card*Y.card^r ≤ (2*K)^(r+1)*((X ×ˢ cube Y r).filter (fun w => ∀ i, R w.1 (w.2 i))).card := by
  let f x := (Y.filter (R x)).card
  have e : ((X ×ˢ Y).filter (fun w => R w.1 w.2)).card = X.sum f := by
    simp only [f,card_eq_sum_ones,sum_filter,sum_product]
  obtain ⟨H,sub,sz,rich⟩ := popular X f hy (by decide : 0 < 1) (by simp) (fun _ _ => card_filter_le ..) (e ▸ mass)
  have into : ∀ x ∈ X, (cube Y r).filter (fun w => ∀ i, R x (w i)) = cube (Y.filter (R x)) r := by
    intro x _; ext w; simp only [mem_filter,mem_cube,forall_and]
  have et : ((X ×ˢ cube Y r).filter (fun w => ∀ i, R w.1 (w.2 i))).card = ∑ x ∈ X, (f x)^r := by
    calc _ = ∑ x ∈ X, ((cube Y r).filter (fun w => ∀ i, R x (w i))).card := by
           simp only [card_eq_sum_ones,sum_product,sum_filter]
         _ = _ := sum_congr rfl fun x hx => by rw [into x hx,card_cube]
  calc _ ≤ ((2*K)*H.card)*Y.card^r := Nat.mul_le_mul_right _ sz
       _ = (2*K)*∑ _ ∈ H, Y.card^r := by simp [mul_assoc]
       _ ≤ (2*K)*∑ x ∈ H, ((2*K)*f x)^r := Nat.mul_le_mul_left _ (sum_le_sum fun x hx =>
            Nat.pow_le_pow_left (by simpa using rich x hx) r)
       _ ≤ (2*K)*∑ x ∈ X, ((2*K)*f x)^r := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)
       _ = _ := by rw [et,pow_succ']; simp_rw [mul_pow,←mul_sum,mul_assoc]

def completeCost (K r : ℕ) := (2*(2*K)^(r+1))^(r+1)

/-- A positive density of *variable* starts for every left/right pair, before
installing any of the measuring factors. The loss depends only on `K,r`. -/
theorem complete_starts {α : Type*} (B : Finset α) (r : ℕ) (E : Finset (α × α)) {K : ℕ}
    (hB : 0 < B.card) (sub : E ⊆ B ×ˢ B) (mass : B.card^2 ≤ K*E.card) :
    let A := (cube B (r+r)).filter fun s => ∀ i j : Fin r, (s (i.castAdd r),s (Fin.natAdd r j)) ∈ E
    B.card^(r+r) ≤ completeCost K r * A.card := by
  let R (y x : α) := (x,y) ∈ E
  have e : ((B ×ˢ B).filter fun w => R w.1 w.2).card = E.card := by
    apply card_equiv (Equiv.prodComm _ _)
    intro w; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨by simpa [and_comm] using mem_product.mp (sub h),h⟩⟩
  have m := clone B B r R hB (K := K) (by rw [e,←pow_two]; exact mass)
  let S (s : Fin r → α) (y : α) := ∀ i, (s i,y) ∈ E
  have es : ((cube B r ×ˢ B).filter fun w => S w.1 w.2).card =
      ((B ×ˢ cube B r).filter (fun w => ∀ i, R w.1 (w.2 i))).card := by
    apply card_equiv (Equiv.prodComm _ _); intro w; simp [S,R,and_comm]
  have m' := clone (cube B r) B r S hB (K := (2*K)^(r+1)) (by rw [es,card_cube,mul_comm]; exact m)
  let A := (cube B (r+r)).filter fun s => ∀ i j : Fin r, (s (i.castAdd r),s (Fin.natAdd r j)) ∈ E
  have le : ((cube B r ×ˢ cube B r).filter (fun w => ∀ i, S w.1 (w.2 i))).card ≤ A.card := by
    apply card_le_card_of_injOn (Fin.appendEquiv r r)
    · rintro ⟨s,t⟩ h; obtain ⟨hst,hs⟩ := mem_filter.mp h; obtain ⟨hl,hr⟩ := mem_product.mp hst
      apply mem_filter.mpr; constructor
      · apply mem_cube.mpr; apply Fin.addCases
        · intro i; simpa only [Fin.appendEquiv_apply,Fin.append_left] using mem_cube.mp hl i
        · intro j; simpa only [Fin.appendEquiv_apply,Fin.append_right] using mem_cube.mp hr j
      · intro i j; simpa only [Fin.appendEquiv_apply,Fin.append_left,Fin.append_right] using hs j i
    · exact (Fin.appendEquiv r r).injective.injOn
  rw [card_cube,←pow_add] at m'
  exact m'.trans (Nat.mul_le_mul_left _ le)

end E101.Terminal.Sampler
