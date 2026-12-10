import Submission.PencilAtlas31
import Submission.ABBA
import Submission.TileBudget

/-! # Complete local tile supply for the rolling Erdős construction -/

open Filter Finset
namespace Erdos66.LocalSupply

/-- Put the ratio constraint into the orientation used for the pencil's light gate. -/
theorem hash_of_equalChords
    (H : ∀ (M : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ h : ℕ, ∃ f : ZMod p → Fin h, (h : ℝ) ≤ (p : ℝ)^δ ∧
        ∀ a b : ℕ, 0 < a → a ≤ M → 0 < b → b ≤ M → a ≠ b →
        ∀ x y z w : ZMod p, x+y=z+w → (a:ZMod p)*(x-y)=-((b:ZMod p)*(z-w)) →
          f x=f y → f z=f w → x=y) : PrimeHashSupply := by
  intro M η hη
  have grow : Tendsto (fun p : ℕ ↦ Real.log (p:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [H M (η/2) (by positivity), eventually_gt_atTop (max M 2),
    (tendsto_atTop.mp grow) (2*Real.log 2/η)] with p hp hM hbig hprime
  obtain ⟨h,f,H',hh⟩ := @hp hprime
  have hpos : 0<h := Fin.pos (f 0)
  have hnz q (hq : 0<q) (hqp:q<p) : (q:ZMod p) ≠ 0 := fun h0 ↦
    hqp.not_ge (Nat.le_of_dvd hq ((ZMod.natCast_eq_zero_iff ..).mp h0))
  refine ⟨h,f,?_,?_⟩
  · have h₁ := Real.log_le_log (by exact_mod_cast hpos) H'
    rw [Real.log_rpow (by exact_mod_cast hprime.out.pos)] at h₁
    have h₂ : Real.log (h+1:ℕ) ≤ Real.log (2*(h:ℝ)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show h+1 ≤ 2*h by omega)
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hpos.ne')] at h₂
    nlinarith [(div_le_iff₀ hη).mp hbig]
  · intro a ha b hb hab m d hd h1 h2
    have h20 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hnz 2 (by decide) (by omega)
    have hb0 : (b : ZMod p) ≠ 0 := hnz _ (mem_Icc.mp hb).1 (by grind)
    have he := hh a b (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hb).1 (mem_Icc.mp hb).2
      hab (m+d) (m-d) (m-(a:ZMod p)/b*d) (m+(a:ZMod p)/b*d) (by ring) (by field_simp; ring) h1 h2.symm
    have h2d : (2:ZMod p)*d=0 := by linear_combination he
    exact hd ((mul_eq_zero.mp h2d).resolve_left h20)

/-- The bounded-height ABBA colouring exists for arbitrarily small entropy exponents. -/
theorem primeHash : PrimeHashSupply := hash_of_equalChords ABBA.exists_coloring

end Erdos66.LocalSupply

namespace Erdos66.Roll

/-- Arbitrarily flat, sparse-labelled tiles in every sufficiently large log window,
with one common raw-label cap across all choices of the entropy exponent. -/
theorem hasFixedRawSupply : FixedRawSupply :=
  Erdos66.LocalSupply.fixedRawSupply Erdos66.LocalSupply.primeHash Erdos66.LocalSupply.primeAtlas

end Erdos66.Roll
