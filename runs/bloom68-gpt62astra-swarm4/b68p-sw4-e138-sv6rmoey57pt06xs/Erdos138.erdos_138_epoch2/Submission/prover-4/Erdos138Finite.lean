import Submission.Erdos138Radix
import Submission.Erdos138Track

/-! # Finite conditional growth theorem after installing the digit construction -/

namespace Erdos138.Tier
open Finset
/-- Given a choice of numerical parameters satisfying the explicit union bounds, color the
entire radix interval `[0, b^m)` without a monochrome `k`-progression. -/
theorem radix_coloring (k m b A R V K Pmax W0 W1 r0 r1 bbad u2 u3 : ℕ)
    (hk : 2 ≤ k) (hM : 1 ≤ m) (hb : Radix.weight k < b)
    (hA : (m*b*(Radix.weight k)^m+1)^2 * ((10*(k+1))^12)^m ≤ A)
    (hR : (b^m)^2 ≤ R) (hV : m*b^2 = V) (hK : 10*(k+1)^2*m*b^2 = K)
    (hW1 : 0 < W1) (hW : W1 ≤ W0) (h0 : k ≤ r0*W0) (h1 : k ≤ r1*W1)
    (palette : Finset ℕ) (hn : palette.Nonempty) (hpal : ∀ q ∈ palette, q.Prime ∧ k < q ∧ q ≤ Pmax)
    (δ e1 e2 : ℝ) (hδ : 0 ≤ δ) (he1 : 0 < e1) (he1' : e1 ≤ 1/2) (he2 : 0 < e2) (he2' : e2 ≤ 1/2)
    (hbad : ∀ u ∈ Icc 1 V, (((palette.filter (· ∣ u)).card:ℕ):ℝ) ≤ δ * palette.card)
    (hsmallbad : ((bbad * W0 : ℕ):ℝ) ≤ (k:ℝ)/1000)
    (hus2 : (u2:ℝ) ≤ (k:ℝ)/200) (hus3 : (u3:ℝ) ≤ e1*k/100)
    (hh : ((A:ℝ)*V) * ((k:ℝ)*δ)^bbad < 1)
    (hl : 2 * (A:ℝ) * Real.exp (-((1/2:ℝ) * ((k:ℝ)/3) / (4*W1))) < 1)
    (hm : 2 * ((A * (Pmax^3)^r1:ℕ):ℝ) * Real.exp (-(e1*((k:ℝ)/10)/4)) + (R:ℝ)*(2:ℝ)^k*e1^u2 < 1)
    (hf : 2 * ((A * ((k+1)*(V+1)*((2*K+1)^2)^r0):ℕ):ℝ) * Real.exp (-(e2*((k:ℝ)/10)/4)) +
      (R:ℝ)*(2:ℝ)^k*e2^u3 < 1) :
    ∃ c : ℕ → Bool, ∀ a d : ℕ, 0 < d → (∀ i : Fin k, a+i.val*d < b^m) →
      ∀ v : Bool, ∃ i : Fin k, c (a+i.val*d) = v := by
  classical
  obtain ⟨F,G,T,hT,hAP⟩ := Radix.signatures k m b hk hM hb
  subst V K
  let E (w : Track k) : Prop := ∃ (H U : ℕ) (B C : ℕ → ℤ), 0 < H ∧ H ≤ k ∧ 0 < U ∧ U ≤ m*b^2 ∧
    (∀ s, |B s| ≤ ((10*(k+1)^2*m*b^2 : ℕ):ℤ)) ∧ (∀ s, |C s| ≤ ((10*(k+1)^2*m*b^2 : ℕ):ℤ)) ∧
    Quadratic.Equation (first w) (second w) H U B C
  obtain ⟨P,hF,hRaw,hQ,hMem⟩ := trackCover hk F G T E hAP
  obtain ⟨c,hc⟩ := exists_coloring P A R _ _ Pmax W0 W1 r0 r1 bbad u2 u3 (by omega) hW1 hW h0 h1
    (hF.trans (hT.trans hA)) (hRaw.trans hR) hQ palette hn hpal δ e1 e2 hδ he1 he1' he2 he2'
    hbad hsmallbad hus2 hus3 hh hl hm hf
  exact ⟨fun n => c (F n,G n), fun a d hd he v => hc _ (hMem a d hd he) v⟩

end Erdos138.Tier