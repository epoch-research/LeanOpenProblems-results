import Submission.Proof.SingleWeakRedundant
import Submission.Proof.WeakPhysical

/-! The redundant-middle lemma yields an actual globally fresh physical block.
In the fallback, image 1 has outer-port role 2, NOT middle-list role 3. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
variable {V : Type*}

/-- A,B,C,bA,bC, with the nine actual physical edges. -/
def BlockCertificate (K : SimpleGraph V) (X : Set V) (p q r : V) (v : Fin 5 → V) : Prop :=
  K.Adj p (v 0) ∧ K.Adj q (v 0) ∧ K.Adj p (v 1) ∧ K.Adj p (v 2) ∧ K.Adj r (v 2) ∧
  K.Adj (v 3) (v 0) ∧ K.Adj (v 3) (v 1) ∧
  K.Adj (v 4) (v 1) ∧ K.Adj (v 4) (v 2) ∧ v 3 ∈ X ∧ v 4 ∈ X

lemma five_injective (role : V → Fin 4) (A B C x y : V)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hxy : x ≠ y)
    (hA : role A = 2) (hB : role B = 2 ∨ role B = 3) (hC : role C = 2)
    (hx : role x = 1) (hy : role y = 1) :
    Function.Injective (![A,B,C,x,y] : Fin 5 → V) := by
  rcases hB with hB | hB <;>
    intro i j he <;> fin_cases i <;> fin_cases j <;> simp_all

/-- This is Lemma 3.1 itself, not an assumed heavy-case interface. -/
theorem fresh_two_port_block (K : SimpleGraph V) (X : Set V) (role : V → Fin 4)
    (p q r : V) (f t : ℕ) (ht : 3*f+2 ≤ t) (U V' W : Finset V)
    (hW : W.card ≤ f) (hU : f+2+t.choose 2 ≤ U.card) (hV : f+2+t.choose 2 ≤ V'.card)
    (B : Fin t → V) (g : V → Fin t → V) (hB : Function.Injective B)
    (hBdata : ∀ i, role (B i) = 3 ∧ K.Adj p (B i))
    (hdata : ∀ A ∈ U ∪ V', role A = 2 ∧ K.Adj p A ∧ Function.Injective (g A) ∧
      ∀ i, role (g A i) = 1 ∧ g A i ∈ X ∧ K.Adj (g A i) A ∧ K.Adj (g A i) (B i))
    (hq : ∀ A ∈ U, K.Adj q A) (hr : ∀ C ∈ V', K.Adj r C) :
    ∃ v : Fin 5 → V, Function.Injective v ∧ (∀ i, v i ∉ W) ∧ BlockCertificate K X p q r v := by
  obtain ⟨A,hAU,hAW,hcase⟩ := redundant_middle_dichotomy f t ht U V' W hW hU hV B g hB
    (fun A hA => (hdata A hA).2.2.1)
  have hA := hdata A (mem_union_left _ hAU)
  rcases hcase with ⟨C,hCV,hCW,hCA,i,hBi,hAi,hCi,hACi⟩ |
    ⟨C₀,h₀,C₁,h₁,h₀W,h₁W,h₀A,h₁A,h₀₁,i,j,hij,hiW,hjW,he₀i,he₀j,he₁i,he₁j⟩
  · have hC := hdata C (mem_union_right _ hCV)
    have ha := hA.2.2.2 i
    have hc := hC.2.2.2 i
    have hAB : A ≠ B i := by intro h; have hh := congrArg role h; rw [hA.1,(hBdata i).1] at hh; cases hh
    have hBC : B i ≠ C := by intro h; have hh := congrArg role h; rw [(hBdata i).1,hC.1] at hh; cases hh
    refine ⟨![A,B i,C,g A i,g C i],
      five_injective role A (B i) C (g A i) (g C i) hAB hCA.symm hBC hACi hA.1
        (Or.inr (hBdata i).1) hC.1 ha.1 hc.1,?_,?_⟩
    · intro k; fin_cases k <;> simp_all
    · exact ⟨hA.2.1,hq A hAU,(hBdata i).2,hC.2.1,hr C hCV,
        ha.2.2.1,ha.2.2.2,hc.2.2.2,hc.2.2.1,ha.2.1,hc.2.1⟩
  · have hC₀ := hdata C₀ (mem_union_right _ h₀)
    have hC₁ := hdata C₁ (mem_union_right _ h₁)
    have ha := hA.2.2.2 i
    have ha' := hA.2.2.2 j
    have hxy : g A i ≠ g A j := hA.2.2.1.ne hij
    refine ⟨![A,C₁,C₀,g A i,g A j],
      five_injective role A C₁ C₀ (g A i) (g A j) h₁A.symm h₀A.symm h₀₁.symm hxy
        hA.1 (Or.inl hC₁.1) hC₀.1 ha.1 ha'.1,?_,?_⟩
    · intro k; fin_cases k <;> simp_all
    · refine ⟨hA.2.1,hq A hAU,hC₁.2.1,hC₀.2.1,hr C₀ h₀,ha.2.2.1,?_,?_,?_,ha.2.1,ha'.2.1⟩
      · change K.Adj (g A i) C₁
        simpa only [he₁i] using (hC₁.2.2.2 i).2.2.1
      · change K.Adj (g A j) C₁
        simpa only [he₁j] using (hC₁.2.2.2 j).2.2.1
      · change K.Adj (g A j) C₀
        simpa only [he₀j] using (hC₀.2.2.2 j).2.2.1

end SingleWeak
