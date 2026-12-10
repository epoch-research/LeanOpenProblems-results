import Submission.Proof.GibbsNormalized

/-! Absolute rooted marginals on both endpoint roles, the actual codegree-minus-one
bound, and its conversion to R111's one-step beta using the surviving load floor. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Gibbs713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

-- These maximum and coordinate APIs are the minimal R111 RungWalk definitions.
def max0 {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (Finset.univ : Finset (Option A)).sup' ⟨none, mem_univ _⟩ (fun a => a.elim 0 f)

theorem le_max0 {A : Type*} [Fintype A] (f : A → ℝ) (a : A) : f a ≤ max0 f :=
  Finset.le_sup' (fun a : Option A => a.elim 0 f) (mem_univ (some a))

theorem max0_nonneg {A : Type*} [Fintype A] (f : A → ℝ) : 0 ≤ max0 f :=
  Finset.le_sup' (fun a : Option A => a.elim 0 f) (mem_univ none)

theorem max0_le {A : Type*} [Fintype A] {f : A → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a, f a ≤ b) : max0 f ≤ b := by
  apply Finset.sup'_le
  intro a _
  cases a with
  | none => exact hb
  | some a => exact h a

def coord (r : Rung V) (i : Fin 2) : V := if i = 0 then r.1 else r.2
@[simp] theorem coord_zero (r : Rung V) : coord r 0 = r.1 := by simp [coord]
@[simp] theorem coord_one (r : Rung V) : coord r 1 = r.2 := by simp [coord]

def commonRoots (G : SimpleGraph V) (x z : V) : Finset V :=
  univ.filter (fun v => G.Adj x v ∧ G.Adj z v)

def codegree (G : SimpleGraph V) (x z : V) : ℕ := (commonRoots G x z).card

@[simp] theorem mem_commonRoots (G : SimpleGraph V) (x z v : V) :
    v ∈ commonRoots G x z ↔ G.Adj x v ∧ G.Adj z v := by simp [commonRoots]

theorem codegree_mono {J G : SimpleGraph V} (hJG : J ≤ G) (x z : V) :
    codegree J x z ≤ codegree G x z := by
  apply card_le_card
  intro v hv
  exact mem_commonRoots _ _ _ _ |>.mpr
    ⟨hJG ((mem_commonRoots _ _ _ _).mp hv).1, hJG ((mem_commonRoots _ _ _ _).mp hv).2⟩

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

def stepPin (r : Rung V) (i : Fin 2) (z : V) : ℝ :=
  ∑ s, if coord s i = z then w.transition r s else 0

def beta : ℝ := max0 (fun p : Rung V × Fin 2 × V => w.stepPin p.1 p.2.1 p.2.2)

theorem beta_nonneg : 0 ≤ w.beta := max0_nonneg _
theorem stepPin_le_beta (r : Rung V) (i : Fin 2) (z : V) : w.stepPin r i z ≤ w.beta :=
  le_max0 (fun p : Rung V × Fin 2 × V => w.stepPin p.1 p.2.1 p.2.2) (r,i,z)

def rootMass (r : Rung V) (i : Fin 2) (z : V) : ℝ :=
  ∑ s, if coord s i = z then w.kernel r s else 0

theorem rootMass_nonneg (r : Rung V) (i : Fin 2) (z : V) : 0 ≤ w.rootMass r i z := by
  apply sum_nonneg
  intro s _
  split_ifs <;> first | exact w.kernel_nonneg _ _ | exact le_rfl

theorem stepPin_eq_rootMass_div (r : Rung V) (i : Fin 2) (z : V) :
    w.stepPin r i z = w.rootMass r i z / w.load r := by
  simp only [stepPin, rootMass, transition, sum_div, ite_div, zero_div]

theorem rootMass_first (r : Rung V) (z : V) : w.rootMass r 0 z = ∑ a, w.kernel r (z,a) := by
  rw [rootMass, Fintype.sum_prod_type, sum_comm]
  simp

theorem rootMass_last (r : Rung V) (z : V) : w.rootMass r 1 z = ∑ a, w.kernel r (a,z) := by
  simp [rootMass, Fintype.sum_prod_type]

theorem rootMass_swap (r : Rung V) (z : V) : w.rootMass r 0 z = w.rootMass r.swap 1 z := by
  rw [w.rootMass_first, w.rootMass_last]
  apply sum_congr rfl
  intro a _
  exact (w.kernel_swap r (z,a)).symm

/-- The subtracted root is real: at a positive rooted incidence it belongs to
this actual common-neighbor set. Natural subtraction also handles zero codegree. -/
theorem rootMass_last_le_codegree {b : ℝ} (hb : 0 ≤ b) (hcap : ∀ q, w.weight q ≤ b)
    (x y z : V) : w.rootMass (x,y) 1 z ≤ b * (codegree G x z - 1 : ℕ) := by
  classical
  rw [w.rootMass_last]
  have hi (a : V) (hs : IsSquare G (x,y) (a,z)) :
      a ∈ (commonRoots G x z).erase y := by
    exact mem_erase.mpr ⟨hs.2.2.2.1.symm, mem_commonRoots _ _ _ _ |>.mpr
      ⟨hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1.symm⟩⟩
  by_cases hy : y ∈ commonRoots G x z
  · have hbound : (∑ a, w.kernel (x,y) (a,z)) ≤ ∑ a,
        if a ∈ (commonRoots G x z).erase y then b else 0 := by
      apply sum_le_sum
      intro a _
      by_cases hs : IsSquare G (x,y) (a,z)
      · simpa only [kernel, if_pos hs, if_pos (hi a hs)] using hcap (squareKey (x,y) (a,z))
      · rw [kernel, if_neg hs]
        split_ifs <;> first | exact hb | exact le_rfl
    have heq : (∑ a, if a ∈ (commonRoots G x z).erase y then b else 0) =
        b * (codegree G x z - 1 : ℕ) := by
      rw [← sum_filter]
      have hf : univ.filter (fun a => a ∈ (commonRoots G x z).erase y) =
          (commonRoots G x z).erase y := by ext a; simp
      rw [hf, sum_const, nsmul_eq_mul, card_erase_of_mem hy]
      exact mul_comm _ _
    exact hbound.trans_eq heq
  · have hz : (∑ a, w.kernel (x,y) (a,z)) = 0 := by
      apply sum_eq_zero
      intro a _
      have hs : ¬IsSquare G (x,y) (a,z) := by
        intro hs
        exact hy ((mem_commonRoots _ _ _ _).mpr
          ⟨hs.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2.2.2.symm⟩)
      simp [kernel,hs]
    rw [hz]
    exact mul_nonneg hb (Nat.cast_nonneg _)

theorem rootMass_first_le_codegree {b : ℝ} (hb : 0 ≤ b) (hcap : ∀ q, w.weight q ≤ b)
    (x y z : V) : w.rootMass (x,y) 0 z ≤ b * (codegree G y z - 1 : ℕ) := by
  rw [w.rootMass_swap]
  exact w.rootMass_last_le_codegree hb hcap y x z

theorem rootMass_last_zero_of_forbidden (B : Finset (Sym2 V))
    (h0 : ∀ q, q ∉ allowedSquares G B → w.weight q = 0)
    (x y z : V) (hz : s(x,z) ∈ B) : w.rootMass (x,y) 1 z = 0 := by
  rw [w.rootMass_last]
  apply sum_eq_zero
  intro a _
  by_cases hs : IsSquare G (x,y) (a,z)
  · have hn : squareKey (x,y) (a,z) ∉ allowedSquares G B := by simp [hz]
    simp [kernel,hs,h0 _ hn]
  · simp [kernel,hs]

theorem rootMass_le_allowed_codegree {b : ℝ} (hb : 0 ≤ b) (hcap : ∀ q, w.weight q ≤ b)
    (B : Finset (Sym2 V)) (h0 : ∀ q, q ∉ allowedSquares G B → w.weight q = 0)
    (K : ℕ) (hK : ∀ x z, x ≠ z → s(x,z) ∉ B → codegree G x z ≤ K + 1)
    (r : Rung V) (i : Fin 2) (z : V) : w.rootMass r i z ≤ b * K := by
  have hl (x y : V) : w.rootMass (x,y) 1 z ≤ b*K := by
    by_cases hx : x = z
    · subst x
      have hz : w.rootMass (z,y) 1 z = 0 := by
        rw [w.rootMass_last]
        apply sum_eq_zero
        intro a _
        simp [kernel,IsSquare]
      rw [hz]
      exact mul_nonneg hb (Nat.cast_nonneg _)
    by_cases hz : s(x,z) ∈ B
    · rw [w.rootMass_last_zero_of_forbidden B h0 x y z hz]
      exact mul_nonneg hb (Nat.cast_nonneg _)
    · have hc : codegree G x z - 1 ≤ K := by have := hK x z hx hz; omega
      exact (w.rootMass_last_le_codegree hb hcap x y z).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hb)
  fin_cases i
  · change w.rootMass r 0 z ≤ b * K
    rw [w.rootMass_swap]
    exact hl r.2 r.1
  · exact hl r.1 r.2

/-- The R111 beta interface, with actual absolute marginals and positive-load
floor. Empty and zero-load states cause no division-by-positive assumption. -/
theorem beta_le_ratio {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hload : ∀ r, 0 < w.load r → a ≤ w.load r)
    (hroot : ∀ r i z, w.rootMass r i z ≤ q) : w.beta ≤ q/a := by
  apply max0_le (div_nonneg hq ha.le)
  rintro ⟨r,i,z⟩
  rw [w.stepPin_eq_rootMass_div]
  by_cases hr : w.load r = 0
  · simp only [hr, div_zero]
    exact div_nonneg hq ha.le
  · have hp : 0 < w.load r := lt_of_le_of_ne (w.load_nonneg r) (Ne.symm hr)
    exact (div_le_div_of_nonneg_right (hroot r i z) hp.le).trans
      (div_le_div_of_nonneg_left hq ha (hload r hp))

end SquareWeight

namespace NormalizedResidual
variable {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset (Sym2 V)}
  {b a c : ℝ} {w0 : SquareWeight G} (R : NormalizedResidual G B b w0 a c)

theorem beta_le_codegree (hb : 0 ≤ b) (ha : 0 < a) (K : ℕ)
    (hK : ∀ x z, x ≠ z → s(x,z) ∉ B → codegree G x z ≤ K + 1) : R.pack.beta ≤ b*K/a := by
  apply R.pack.beta_le_ratio ha (mul_nonneg hb (Nat.cast_nonneg _))
  · intro r hr
    simpa only [SquareWeight.edgeLoad_mk] using R.edge_floor s(r.1,r.2)
      (by simpa only [SquareWeight.edgeLoad_mk] using hr)
  · exact R.pack.rootMass_le_allowed_codegree hb R.cap B R.off_family K
      (fun x z hne hxz => (codegree_mono R.host_le x z).trans (hK x z hne hxz))

end NormalizedResidual
end
end Gibbs713
