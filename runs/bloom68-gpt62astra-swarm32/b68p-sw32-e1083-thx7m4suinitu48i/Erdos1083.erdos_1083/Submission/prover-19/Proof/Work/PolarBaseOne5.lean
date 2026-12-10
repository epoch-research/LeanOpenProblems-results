import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.CanonicalPromote

/-! # The compressed polar estimate with one red degree of freedom

At effective red budget one, the common kernel of each red carrier is a nonnull space
of vector dimension `B+1`. Its blue neighbors can therefore be priced using at most
two canonical containers of order strictly less than `B`.
-/

noncomputable section
namespace Erdos1083.PolarClaims5
open Module Submodule QuadraticMap
open QuadricCore (Carrier TotallyNull)

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- In either admissible mode the common kernel of a rank-`P` red carrier is nonnull.
In the borderline Witt case, adjoining the radical to a hypothetical null kernel
would not increase its rank. This would force every red covector in the carrier to
kill the radical, contrary to transversality. -/
theorem coannihilator_of_admissible_rank_eq {m : Mode} {P B : ℕ} {Q : QuadraticForm ℝ V}
    {X : Finset (Space (Dual V))} {U : Space (Dual V)} (hPB : P ≤ B)
    (hdim : finrank ℝ V = P+B+1) (hA : Admissible m P B Q X) (hU : U ∈ X)
    (hP : finrank ℝ U = P) :
    finrank ℝ U.dualCoannihilator = B+1 ∧ ¬ TotallyNull (associated Q) U.dualCoannihilator := by
  have hd : finrank ℝ U.dualCoannihilator = B+1 := by
    have hsum : finrank ℝ U + finrank ℝ U.dualCoannihilator = finrank ℝ V :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq U
    omega
  refine ⟨hd, fun hn ↦ ?_⟩
  have hz (x) (hx : x ∈ U.dualCoannihilator) : Q x = 0 :=
    (associated_eq_self_apply ℝ Q x).symm.trans (hn x hx x hx)
  cases m with
  | witt =>
    obtain ⟨hw, hsur | htr⟩ := hA
    · have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos (fun x hx ↦ (hz x hx).le)
      have hp := hsur.trans_le (min_le_left ..)
      omega
    · have hsup : ∀ x ∈ U.dualCoannihilator ⊔ Q.radical, Q x ≤ 0 := by
        intro x hx
        obtain ⟨u, hu, z, hzrad, rfl⟩ := mem_sup.mp hx
        rw [add_comm, (mem_radical_iff'.mp hzrad).2, hz u hu]
      have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos hsup
      have hp := hw.trans (min_le_left ..)
      have heq : U.dualCoannihilator = U.dualCoannihilator ⊔ Q.radical :=
        Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
      exact htr U hU (le_dualAnnihilator_iff_le_dualCoannihilator.mpr (heq ▸ le_sup_right))
  | neg =>
    have hneg : ∀ x ∈ U.dualCoannihilator, (-Q) x ≤ 0 := fun x hx ↦ by simp [hz x hx]
    have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos hneg
    rw [sigPos_neg, hA.2.1] at h
    omega

/-- A nonnull kernel of rank `B+1` contains at most a two-piece cap's worth of
blue carriers. Promotion is applied to *whole* members of `inside Y H`, not to
points chosen on them. -/
theorem inside_nonnull_kernel_le {D : LinearMap.BilinForm ℝ V} {B f R : ℕ}
    {Y : Finset (Space V)} {H : Space V} (hs : D.IsSymm) (hf : f < B) (hR : 1 ≤ R)
    (hY : Good (RealCanon D) B f R Y) (hd : finrank ℝ H = B+1) (hn : ¬ TotallyNull D H) :
    (inside Y H).card ≤ 2 * R^(B-1-f) := by
  classical
  let Z := inside Y H
  change Z.card ≤ _
  by_cases hbig : 2 < Z.card
  · let J := Z.sup id
    have hJ : J ≤ H := Finset.sup_le fun S hS ↦ (mem_inside.mp hS).2
    have hc (S) (hS : S ∈ Z) : Carrier D f S := hY.mem_carrier S (mem_inside.mp hS).1
    obtain ⟨horder, T, hT, hL, hcov⟩ := QuadricCore.promote_block hs Z hbig hc
    have hlt : QuadricCore.geomOrder D J < B := by
      by_cases hnull : TotallyNull D J
      · have hproper : J < H := lt_of_le_of_ne hJ (fun heq ↦ hn (heq ▸ hnull))
        have := Submodule.finrank_lt_finrank_of_lt hproper
        simp only [QuadricCore.geomOrder, if_pos hnull]
        omega
      · have := Submodule.finrank_mono hJ
        simp only [QuadricCore.geomOrder, if_neg hnull]
        omega
    have hsub : Z ⊆ T.biUnion (inside Y) := by
      intro S hS
      obtain ⟨L, hLT, hSL⟩ := hcov S hS
      exact Finset.mem_biUnion.mpr ⟨L, hLT, mem_inside.mpr ⟨(mem_inside.mp hS).1, hSL⟩⟩
    have hcap (L) (hLT : L ∈ T) : (inside Y L).card ≤ R^(B-1-f) :=
      (hY.cap (QuadricCore.geomOrder D J) horder.le hlt L (hL L hLT).2).trans (Nat.pow_le_pow_right hR (by omega))
    calc
      Z.card ≤ (T.biUnion (inside Y)).card := Finset.card_le_card hsub
      _ ≤ ∑ L ∈ T, (inside Y L).card := Finset.card_biUnion_le
      _ ≤ T.card * R^(B-1-f) := by
        simpa using Finset.sum_le_card_nsmul T (fun L ↦ (inside Y L).card) _ hcap
      _ ≤ 2 * R^(B-1-f) := Nat.mul_le_mul_right _ hT
  · have := Nat.one_le_pow (B-1-f) R hR
    omega

/-- The integral, epsilon-free flag bound. Each of the at most `R` red carriers
has at most `2 * R^(B-1-f)` blue neighbors. -/
theorem card_flags_a_one {m : Mode} {P B e f R : ℕ} {Q : QuadraticForm ℝ V}
    {X : Finset (Space (Dual V))} {Y : Finset (Space V)}
    (ha : P-e = 1) (hPB : P ≤ B) (hf : f < B) (hdim : finrank ℝ V = P+B+1)
    (hR : 1 ≤ R) (hX : Good LinearCarrier P e R X) (hY : Good (RealCanon (associated Q)) B f R Y)
    (hA : Admissible m P B Q X) : (flags Annihilates X Y).card ≤ 2 * R^(B-f) := by
  classical
  let row (U : Space (Dual V)) := ({U} : Finset _) ×ˢ inside Y U.dualCoannihilator
  have hcover : flags Annihilates X Y ⊆ X.biUnion row := by
    rintro ⟨U,S⟩ hUS
    obtain ⟨hU,hS,hann⟩ := mem_flags.mp hUS
    exact Finset.mem_biUnion.mpr ⟨U, hU, Finset.mem_product.mpr ⟨by simp,
      mem_inside.mpr ⟨hS, le_dualAnnihilator_iff_le_dualCoannihilator.mp hann⟩⟩⟩
  have hrow (U) (hU : U ∈ X) : (row U).card ≤ 2 * R^(B-1-f) := by
    have hlin : finrank ℝ U = e+1 := hX.mem_carrier U hU
    obtain ⟨hd,hn⟩ := coannihilator_of_admissible_rank_eq hPB hdim hA hU (by omega)
    have hs : LinearMap.BilinForm.IsSymm (associated Q) := ⟨QuadraticMap.associated_isSymm ℝ Q⟩
    simpa [row] using inside_nonnull_kernel_le hs hf hR hY hd hn
  have hsize : X.card ≤ R := by simpa [ha] using hX.size
  calc
    (flags Annihilates X Y).card ≤ (X.biUnion row).card := Finset.card_le_card hcover
    _ ≤ ∑ U ∈ X, (row U).card := Finset.card_biUnion_le
    _ ≤ X.card * (2 * R^(B-1-f)) := by
      simpa using Finset.sum_le_card_nsmul X (fun U ↦ (row U).card) _ hrow
    _ ≤ R * (2 * R^(B-1-f)) := Nat.mul_le_mul_right _ hsize
    _ = 2 * R^(B-f) := by
      rw [show B-f = (B-1-f)+1 by omega, pow_succ]
      ac_rfl

/-- Actual compressed base case of `TermClaim`, valid in both modes, with uniform
constant `2`. Here `P > 0` already follows from `P-e = 1`, and `f` is a natural. -/
theorem termClaim_a_one (m : Mode) {P B e f : ℕ} {ε : ℝ}
    (ha : P-e = 1) (hPB : P ≤ B) (hf : f < B) (hε : 0 < ε) :
    TermClaim RealCanon m P B e f ε := by
  refine ⟨2, by norm_num, ?_⟩
  intro V _ _ _ Q hdim R hR X Y hX hY hA
  have hcard : ((flags Annihilates X Y).card : ℝ) ≤ 2 * (R : ℝ)^(B-f) := by
    exact_mod_cast card_flags_a_one ha hPB hf hdim hR hX hY hA
  refine hcard.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [price, ha, show 1 + (B-f) - 1 = B-f by omega, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (by linarith)

end Erdos1083.PolarClaims5
