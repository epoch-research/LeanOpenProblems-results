import Submission.ThreePhysical
import Submission.ScalarPacketPower
import Submission.ThreeCutoff
import Submission.ThreeOrderLaw
namespace Erdos104.ThreePort
open Finset MvPolynomial ScalarPacketRanks ScalarPacketPower
attribute [local instance low] Classical.propDecidable
def RectLaw (d : ℕ) := ∃ t > 0, ∀ H, Foldable H → H.totalDegree ≤ d →
    ¬ Nonempty (Rectangle t (2*d*d) (OnPoly H))
private lemma scale_power (a j h : ℕ) : (a*j+1)^h ≤ (a+1)^h*(j+1)^h := by
  rw [← mul_pow]; apply Nat.pow_le_pow_left; nlinarith
private lemma linear_bill {n j A : ℕ} (hn : n^2 ≤ A*j*(n+1)) : n ≤ (2*A+1)*(j+1) := by
  by_cases h : n = 0
  · simp [h]
  have hx : n*n ≤ (2*A*j)*n := calc
    _ = n^2 := by ring
    _ ≤ _ := hn
    _ ≤ (A*j)*(n+n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hh := Nat.le_of_mul_le_mul_right hx (by omega : 0 < n)
  nlinarith
private lemma chart_bill {n j q C m : ℕ} (hg : q ≤ C*(n+1+m)) (hd : n^2 ≤ j*q) :
    n ≤ (2*(2*C)+1)*(j+1) ∨ n^2 ≤ (2*C*j)*m := by
  have h0 := hd.trans (Nat.mul_le_mul_left j hg)
  by_cases hm : m ≤ n+1
  · left
    apply linear_bill
    calc n^2 ≤ _ := h0
         _ ≤ j*(C*((n+1)+(n+1))) := by gcongr
         _ = _ := by ring
  · right
    calc n^2 ≤ _ := h0
         _ ≤ j*(C*(m+m)) := by gcongr; omega
         _ = _ := by ring
private lemma pack_bill (A B c h : ℕ) : ∃ b k : ℕ, ∀ n j : ℕ,
    (n ≤ A*(j+1) ∨ n ≤ B*(c*j+1)^h) → n ≤ b*(j+1)^k := by
  refine ⟨max A (B*(c+1)^h), max 1 h, ?_⟩
  intro n j hn
  rcases hn with hn | hn
  · exact hn.trans (Nat.mul_le_mul (le_max_left ..) ((pow_one (j+1)).ge.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left 1 h))))
  · have hx : B*(c*j+1)^h ≤ (B*(c+1)^h)*(j+1)^h := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left B (scale_power ..)
    exact (hn.trans hx).trans (Nat.mul_le_mul (le_max_right ..)
      (Nat.pow_le_pow_right (by omega) (le_max_right 1 h)))
theorem of_ports {D d C A : ℕ} (chart : ChartLaw D d C) (order : OrderLaw d A)
    (rect : RectLaw d) : ∃ B h, Cutoff D B h := by
  obtain ⟨t,ht,ex⟩ := rect
  let k := 2*d*d
  obtain ⟨B₁,h₁,p₁⟩ := pack_bill (6*d*2) (B k t) (4*A*2) (ScalarPacketPower.p k t)
  obtain ⟨B₂,h₂,p₂⟩ := pack_bill (2*(2*C)+1) B₁ (2*C) h₁
  refine ⟨B₂,h₂,?_⟩
  intro Q p F n j cap inj unit fgood zero dens
  apply p₂
  obtain small | ⟨Z,hZ⟩ := chart Q p F n cap inj unit fgood zero
  · left
    apply linear_bill
    calc n^2 ≤ _ := dens
         _ ≤ j*(C*(n+1)) := Nat.mul_le_mul_left j small
         _ ≤ (2*C)*j*(n+1) := by nlinarith
  · obtain sm | hd := chart_bill hZ dens
    · exact Or.inl sm
    right
    let J := 2*C*j
    apply p₁ n J
    let a := Z.role 2
    let b := Z.role 1
    let c := Z.role 0
    have ha := Z.role_card cap 2
    have hb := Z.role_card cap 1
    have hc := Z.role_card cap 0
    have ab : PairCap Z.marks a b 2 := Z.pair_cap unit inj (by decide)
    have ac : PairCap Z.marks a c 2 := Z.pair_cap unit inj (by decide)
    have bc : PairCap Z.marks b c 2 := Z.pair_cap unit inj (by decide)
    obtain sm | ⟨T,rev,rows,dense⟩ := order Z.H Z.folded.1.ne_zero Z.degree Z.marks a b c n J
      ha hb hc ab ac Z.eval_roles hd
    · exact Or.inl (sm.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    · exact Or.inr (power_bound ht (ex Z.H Z.folded Z.degree) rows.sub ha hb hc rows.order
        (ab.mono rows.sub) (ac.mono rows.sub) (bc.mono rows.sub)
        (fun e he => Z.eval_roles e (rows.sub he)) dense)
end Erdos104.ThreePort
