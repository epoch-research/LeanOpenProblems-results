import Submission.Proof.Work.RadicalClaim22
import Submission.Proof.Work.WittReduced24
import Submission.Proof.Work.PolarOuterCalls19

/-! # Root precharge for singular bare Witt inputs

A red line killing the radical descends to the quotient. Such a line is
forbidden at the weak signature boundary, so a nonempty killing sector has
strict Witt slack, including on the quotient. This makes precisely a *smaller
nominal-budget* call, never a same-budget recursive call. Separately, the blue
lines in the radical are one directly capped flat. Only transversals vs.
off-center lines remain, at the original radius and in their original space.
-/
namespace Erdos1083.WittSector24

open PolarClaims5 PolarOuter19 PolarForest32 Finset
open QuadraticMap (associated)
open Module (finrank)
open scoped Classical
noncomputable section

variable {a B : ℕ}
abbrev Input (a B : ℕ) := TermInput RealCanon .witt a B 0 0

def transverse (i : Input a B) : Finset (Space (Dual i.A.V)) :=
  i.X.filter (fun U => ¬ U ≤ i.A.Q.radical.dualAnnihilator)

def offCenter (i : Input a B) : Finset (Space i.A.V) :=
  i.Y.filter (fun S => ¬ S ≤ i.A.Q.radical)

/-- Actual edges that the matrix charts need not see. -/
def removed (i : Input a B) := flags Annihilates i.X i.Y \ flags Annihilates (transverse i) (offCenter i)

/-- The canonical residual is still an admissible input at the *same* radius. -/
theorem residual_good (i : Input a B) :
    Good LinearCarrier a 0 i.R (transverse i) ∧ Good (RealCanon (associated i.A.Q)) B 0 i.R (offCenter i) ∧
    Admissible .witt a B i.A.Q (transverse i) ∧
    (∀ U ∈ transverse i, ¬ U ≤ i.A.Q.radical.dualAnnihilator) ∧ (∀ S ∈ offCenter i, ¬ S ≤ i.A.Q.radical) := by
  have ht : ∀ U ∈ transverse i, ¬ U ≤ i.A.Q.radical.dualAnnihilator := fun _ hu => (mem_filter.mp hu).2
  exact ⟨i.hX.mono (filter_subset ..),i.hY.mono (filter_subset ..),⟨i.hadm.1,Or.inr ht⟩,ht,
    fun _ hs => (mem_filter.mp hs).2⟩

private theorem sub_removed (i : Input a B) :
    removed i ⊆ flags Annihilates (inside i.X i.A.Q.radical.dualAnnihilator) i.Y ∪
      (i.X ×ˢ inside i.Y i.A.Q.radical) := by
  intro z h
  obtain ⟨he,hnot⟩ := mem_sdiff.mp h
  obtain ⟨hx,hy,hann⟩ := mem_flags.mp he
  by_cases hu : z.1 ≤ i.A.Q.radical.dualAnnihilator
  · exact mem_union_left _ (mem_flags.mpr ⟨mem_inside.mpr ⟨hx,hu⟩,hy,hann⟩)
  · by_cases hv : z.2 ≤ i.A.Q.radical
    · exact mem_union_right _ (mem_product.mpr ⟨hx,mem_inside.mpr ⟨hy,hv⟩⟩)
    · exact (hnot (mem_flags.mpr ⟨mem_filter.mpr ⟨hx,hu⟩,mem_filter.mpr ⟨hy,hv⟩,hann⟩)).elim

private theorem center_price {ε : ℝ} (ha : 2 ≤ a) (hε : 0 ≤ ε) (i : Input a B) :
    ((i.X.card * (inside i.Y i.A.Q.radical).card : ℕ):ℝ) ≤ price a B i.R ε := by
  let K := i.A.Q.radical
  let π := K.mkQ
  let r := finrank ℝ K
  have hstrict : r < B := (WittReduced24.weak_budget i.A.Q i.hdim i.hadm.1).2.2.2 ha
  have hr := hstrict.le
  have hB : (B-r) + r = B := Nat.sub_add_cancel hr
  have hB' : (B-r)+finrank ℝ π.ker = B := by rw [show π.ker=K from K.ker_mkQ];exact hB
  have hc := RadicalWeights22.inside_kernel_card π K.mkQ_surjective (WittReduced24.associated_reduced i.A.Q)
    (b := B-r) (R := i.R) (Y := i.Y) (by rw [hB'];exact i.hY)
  rw [show π.ker=K from K.ker_mkQ] at hc
  have hnt : i.X.card * (inside i.Y K).card ≤ i.R^(a+B-1) := calc
    _ ≤ i.R^a * i.R^(r-1) := Nat.mul_le_mul (by simpa only [Nat.sub_zero] using i.hX.size) hc
    _ = i.R^(a+(r-1)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right i.R_one (by omega)
  calc
    _ ≤ ((i.R^(a+B-1):ℕ):ℝ) := by exact_mod_cast hnt
    _ ≤ _ := by rw [Nat.cast_pow,← Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast i.R_one) (le_add_of_nonneg_right hε)

/-- The two blue budgets `b` and `B` in this hypothesis are rigorously different. -/
abbrev Lower (a B : ℕ) (ε : ℝ) := ∀ b, a ≤ b → b < B → TermClaim RealCanon .witt a b 0 0 ε

private theorem killing_uniform {ε : ℝ} (ha : 2 ≤ a) (hε : 0 ≤ ε) (lower : Lower a B ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Input a B, 0 < finrank ℝ i.A.Q.radical →
      ((flags Annihilates (inside i.X i.A.Q.radical.dualAnnihilator) i.Y).card:ℝ) ≤ C * price a B i.R ε := by
  let J := { b : Fin B // a ≤ b.val }
  have H (t : J) := RadicalClaim22.collapse_bound (r:=B-t.val.val) .witt (by omega : 0<a)
    (by have ht := t.property;omega : 0<t.val.val) hε (lower t.val.val t.property t.val.isLt)
  choose C hpos run using H
  let A := ∑ t, C t
  have hA : 0 ≤ A := sum_nonneg fun t _ => (hpos t).le
  refine ⟨A,hA,?_⟩
  intro i hrpos
  let Q := i.A.Q
  let K := Q.radical
  let r := finrank ℝ K
  let b := B-r
  let π := K.mkQ
  let Q' := Q.lift K le_rfl
  let Xk := inside i.X K.dualAnnihilator
  have hpr : 0 ≤ price a B i.R ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases i.hadm.2 with slack | hkill
  · obtain ⟨hbud,hab,_⟩ := WittReduced24.strict_budget Q i.hdim slack
    change a+r<B at hbud
    change a≤b at hab
    have hbr : b+r=B := Nat.sub_add_cancel (by omega : r≤B)
    have hrlt : b<B := by dsimp only [b,r,K,Q]; omega
    let t : J := ⟨⟨b,hrlt⟩,hab⟩
    have hconst : C t ≤ A := single_le_sum (fun j _ => (hpos j).le) (mem_univ _)
    have hsub : B-b=r := by omega
    have hker : π.ker = K := K.ker_mkQ
    have hrank : finrank ℝ π.ker = B-t.val.val := by rw [hker];exact hsub.symm
    have hdim : finrank ℝ (i.A.V ⧸ K) = a + b + 1 := by
      have H' := WittReduced24.finrank_reduced_add_radical Q
      change finrank ℝ (i.A.V ⧸ K) + r = finrank ℝ i.A.V at H'
      rw [i.hdim] at H';omega
    have hX : Good LinearCarrier a 0 i.R Xk := i.hX.mono (filter_subset ..)
    have hT : b+(B-b)=B := by omega
    have hY : Good (RealCanon (associated Q)) (b+(B-b)) 0 i.R i.Y := by rw [hT];exact i.hY
    have hXk : ∀ U ∈ Xk, U ≤ π.ker.dualAnnihilator := by
      intro U hU;rw [hker];exact (mem_inside.mp hU).2
    have hsig : a < min (sigPos Q') (sigNeg Q') := by
      rw [(WittReduced24.signature_reduced Q).1, (WittReduced24.signature_reduced Q).2];exact slack
    have pc := run t i.A.V (i.A.V ⧸ K) π K.mkQ_surjective hrank (associated Q) Q'
      (WittReduced24.associated_reduced Q) hdim i.R i.R_one Xk i.Y hX hY hXk ⟨hsig.le,.inl hsig⟩
    change ((flags Annihilates Xk i.Y).card:ℝ) ≤ C t * price (a-0) (b+(B-b)) i.R ε at pc
    rw [Nat.sub_zero,hT] at pc
    exact pc.trans (mul_le_mul_of_nonneg_right hconst hpr)
  · have hem : Xk = ∅ := eq_empty_iff_forall_notMem.mpr fun U hU =>
      hkill U (mem_inside.mp hU).1 (mem_inside.mp hU).2
    change ((flags Annihilates Xk i.Y).card:ℝ) ≤ _
    rw [hem];simpa only [flags,empty_product,filter_empty,card_empty,Nat.cast_zero] using mul_nonneg hA hpr

/-- Exact direct edge mask for the singular root, with one constant chosen before
the varying form, radius and rank of its radical. No positive-order or promoted call. -/
theorem removed_price {ε : ℝ} (ha : 2 ≤ a) (hε : 0 ≤ ε) (lower : Lower a B ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Input a B, 0 < finrank ℝ i.A.Q.radical →
      ((removed i).card:ℝ) ≤ C * price a B i.R ε := by
  obtain ⟨C,hC,kill⟩ := killing_uniform ha hε lower
  refine ⟨C+1,by positivity,fun i hr => ?_⟩
  let p := price a B i.R ε
  have hh := (card_le_card (sub_removed i)).trans (card_union_le ..)
  rw [card_product] at hh
  calc
    _ ≤ (((flags Annihilates (inside i.X i.A.Q.radical.dualAnnihilator) i.Y).card:ℝ) +
      ((i.X.card*(inside i.Y i.A.Q.radical).card:ℕ):ℝ)) := by exact_mod_cast hh
    _ ≤ C * p + p := add_le_add (kill i hr) (center_price ha hε i)
    _ = _ := by dsimp [p]; ring

theorem root_price {ε : ℝ} (ha : 2 ≤ a) (hε : 0 ≤ ε) (lower : Lower a B ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Input a B, 0 < finrank ℝ i.A.Q.radical →
      ((flags Annihilates i.X i.Y).card:ℝ) ≤ C * price a B i.R ε +
        (flags Annihilates (transverse i) (offCenter i)).card := by
  obtain ⟨C,hC,run⟩ := removed_price ha hε lower
  refine ⟨C,hC,fun i hr => ?_⟩
  have hsub : flags Annihilates (transverse i) (offCenter i) ⊆ flags Annihilates i.X i.Y := by
    intro z hz
    obtain ⟨hx,hy,ht⟩ := mem_flags.mp hz
    exact mem_flags.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,ht⟩
  have eq : (removed i).card + (flags Annihilates (transverse i) (offCenter i)).card = _ :=
    card_sdiff_add_card_eq_card hsub
  have eq' := congrArg (Nat.cast (R:=ℝ)) eq
  rw [Nat.cast_add] at eq'
  exact eq'.symm.le.trans (add_le_add (run i hr) le_rfl)

/-- Standard f678 forward-induction adapter. -/
theorem lower_of_calls {ε : ℝ} (ha : 2 ≤ a) (hε : 0 < ε) (calls : TermCalls .witt a B 0 0) :
    Lower a B ε := fun b hab hb => calls.smaller a b 0 0 hab (by omega) (by omega) (by omega) ε hε

end
end Erdos1083.WittSector24
