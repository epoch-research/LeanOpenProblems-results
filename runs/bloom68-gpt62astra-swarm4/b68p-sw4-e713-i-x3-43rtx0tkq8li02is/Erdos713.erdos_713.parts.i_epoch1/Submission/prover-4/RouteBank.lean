import Submission.RouteBankPatch

/-! Many bank pairs at a leaky center. The codegree parameter `q` is chosen once,
independently of the scale `d`; the only largeness restriction on `d` is `q ≤ d`. -/
namespace Erdos713.Routing
open BankProof
set_option backward.isDefEq.respectTransparency false
universe u

/-- Uniform version: a single cap parameter works for every `d ≥ q` and every host. -/
theorem exists_many_banks_uniform (M m K A B : ℕ) (hB : 0 < B) (hA : 0 < A) :
    ∃ c q : ℕ, 0 < c ∧ 0 < q ∧ ∀ d ≥ q,
      ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (x : W) (T : Finset W),
        (Nbh H x).card ≤ A*d → d^2 ≤ B * (leaky H (fun _ ↦ T) m x).card →
        (∀ z ∉ T, q * (Nbh H x ∩ Nbh H z).card ≤ d) →
        ∃ P : Finset W, d ≤ c*P.card ∧ P ⊆ Nbh H x ∧ ∀ p ∈ P, ∃ U : Finset W,
          U ⊆ Nbh H x ∧ p ∉ U ∧ d ≤ c*U.card ∧ ∀ b ∈ U, Bank H M m K x p b := by
  let n := M+K
  let R := degDen A B
  let C₁ := 2*(2*R)
  let C₂ := startDen A B * stepDen A R ^ (n+1)
  let c := C₁ + C₂
  let q₁ := 2*((1+n)*(m+1))*(2*R)
  let q₂ := 2*(K+(M+1)*((1+n)*m+1))*(2*c)
  let q := q₁+q₂+1
  have hc : 0 < c := by dsimp [c,C₁,R,degDen]; positivity
  have hq : 0 < q := by dsimp [q]; omega
  have h₁ : q₁ ≤ q := by dsimp [q]; omega
  have h₂ : q₂ ≤ q := by dsimp [q]; omega
  refine ⟨c,q,hc,hq,?_⟩
  intro d hd W _ _ H x T hsize hedge hcap
  let D : Env W m := ⟨H,x,T⟩
  have h : D.Bounds A q d := ⟨hA,hq,hd,hsize,hcap⟩
  obtain ⟨P,hPN,hP,pools⟩ := D.many_pools h hedge n h₁
  refine ⟨P,hP.trans (Nat.mul_le_mul_right _ (Nat.le_add_right C₁ C₂)),hPN,?_⟩
  intro p hp
  obtain ⟨S,U,hpS,hScard,hU,st⟩ := pools p hp
  have hu : d ≤ c*U.card := hU.trans (Nat.mul_le_mul_right _ (Nat.le_add_left C₂ C₁))
  refine ⟨U,st.cols,fun hpU ↦ (D.rel_iff.mp ((st.clean p hpU).edge p hpS)).2.1 rfl,hu,?_⟩
  intro b hb
  exact D.bank_of_pool h st hpS hb hScard.ge hu (by rw [hScard]; exact h₂)

/-- The eventual interface, using the constant `q` from `exists_many_banks_uniform`. -/
theorem exists_many_banks (M m K A B : ℕ) (hB : 0 < B) (hA : 0 < A) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ d : ℕ in Filter.atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (x : W) (T : Finset W),
        (Nbh H x).card ≤ A*d → d^2 ≤ B * (leaky H (fun _ ↦ T) m x).card →
        (∀ z ∉ T, q * (Nbh H x ∩ Nbh H z).card ≤ d) →
        ∃ P : Finset W, d ≤ c*P.card ∧ P ⊆ Nbh H x ∧ ∀ p ∈ P, ∃ U : Finset W,
          U ⊆ Nbh H x ∧ p ∉ U ∧ d ≤ c*U.card ∧ ∀ b ∈ U, Bank H M m K x p b := by
  obtain ⟨c,q,hc,hq,h⟩ := exists_many_banks_uniform.{u} M m K A B hB hA
  exact ⟨c,hc,Filter.eventually_atTop.mpr ⟨q,fun d hd ↦ ⟨q,hq,fun H x T ↦ h d hd H x T⟩⟩⟩

end Erdos713.Routing
