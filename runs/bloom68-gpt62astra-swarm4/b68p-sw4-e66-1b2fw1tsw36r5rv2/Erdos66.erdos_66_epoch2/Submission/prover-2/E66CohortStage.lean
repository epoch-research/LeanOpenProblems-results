import Submission.E66CohortPalette
import Submission.E66CohortScale
import Submission.E66SignCohort

/-! One finite stage of the infinite plan. Grid, AP, both cutoffs and the
palette constant precede the physical width; the field and its palette do not. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort
open E66DynamicSigns E66SlopeIDs Filter Finset

/-- Optional size knobs, not assumptions. All defaults work simultaneously. -/
structure Requests where
  extraGuard : ℕ → ℕ := fun s => 2^s
  repMin : ℕ → ℕ := fun s => 2^(2^s)
  exponent : ℕ → ℕ := fun s => 2^(s+s/2)
  primeMin : ℕ → ℕ := fun _ => 0
  outerCost : ℕ → ℕ := fun _ => 0

/-- `dlog` is a lookahead on the inner precision clock, NOT the physical round. -/
structure Spec where
  s : ℕ
  dlog : ℕ
  req : Requests

namespace Spec
variable (v : Spec)
def P := 4*2^v.dlog
def R := 2*v.P^2
def Q := 2^(v.s+4)
def guardExp := v.s+4+v.req.extraGuard v.s
def h := 2^v.guardExp
def H := max 1 (v.req.repMin v.s)
def E := v.req.exponent v.s
abbrev Id := Fin v.R × Fin v.Q
abbrev Flat := Fin (v.R*v.Q)
def flatten : v.Id ≃ v.Flat := finProdFinEquiv
lemma P_pos : 0 < v.P := by unfold P; positivity
lemma R_pos : 0 < v.R := by unfold R; exact Nat.mul_pos (by decide) (pow_pos v.P_pos _)
lemma Q_pos : 0 < v.Q := pow_pos (by decide) _
lemma h_pos : 0 < v.h := pow_pos (by decide) _
lemma H_pos : 0 < v.H := le_max_left 1 _

def A (B : ℕ) (f : v.Flat) := grid B v.Q (v.flatten.symm f)
def σ (ω : RowTape) (f : v.Flat) := gridSigns ω (v.flatten.symm f)
@[simp] lemma A_flat (B : ℕ) (i : v.Id) : v.A B (v.flatten i) = grid B v.Q i := by simp [A]
@[simp] lemma σ_flat (ω : RowTape) (i : v.Id) : v.σ ω (v.flatten i) = gridSigns ω i := by simp [σ]
end Spec

/-- The reusable, finite AP resource. The supplied specialization of APGap
satisfies this for all reduced classes (`E66Cohort.gapAPI`). -/
def GapAPI := ∀ M u : ℕ, 0 < M → u.Coprime M → Nonempty (Gap M u)

structure Stage (v : Spec) (ω : RowTape) where
  B : ℕ
  B_pos : 1 ≤ B
  priv : v.Id → ℕ
  privatePrimes : PrimeSigns.PrivatePrimes (grid B v.Q) priv
  M : ℕ
  M_pos : 0<M
  u : ℕ
  cls : PrimeSigns.SignClass (grid B v.Q (R:=v.R)) (gridSigns ω) M u
  gap : Gap M u
  sums : ∀ p : ℕ, 2*(B+v.R*v.Q+1)^v.P < p →
    (∀ i : v.Id, (grid B v.Q i : ZMod p) ≠ 0) ∧
    (∀ i j : v.Id, (grid B v.Q i : ZMod p) + (grid B v.Q j : ZMod p) ≠ 0)
  L : ℕ
  T : ℕ
  library : ∀ p : ℕ, T ≤ p → ∀ [Fact p.Prime], p % 4 = 3 →
    (∀ i, legendreSym p (v.A B i) = v.σ ω i) → Nonempty (Palette (v.A B) (v.σ ω) v.E L p)

/-- Use exactly ONE consecutive grid and one reduced residue for all the reserved
rows and tags. Reindex its private-prime data bijectively for the signed order. -/
theorem Stage.exists_prepared (branch : BranchAPI) (ap : GapAPI) (v : Spec) (ω : RowTape) :
    Nonempty (Stage v ω) := by
  obtain ⟨B,hB,ℓ,hℓ,M,hM,u,hu,hnz⟩ := exists_signed_cohort v.R v.Q v.P v.P_pos ω
  obtain ⟨g⟩ := ap M u hM hu.coprime
  obtain ⟨L,hL⟩ := branch (v.A B) (fun f => ℓ (v.flatten.symm f)) (v.σ ω)
    (fun _ => hℓ.prime _) (fun _ => hℓ.valuation _)
    (fun h => hℓ.exclusive (v.flatten.symm.injective.ne h)) (fun _ => gridSigns_cases ω _) v.E
  obtain ⟨T,hT⟩ := eventually_atTop.1 hL
  exact ⟨⟨B,hB,ℓ,hℓ,M,hM,u,hu,g,hnz,L,T,hT⟩⟩

def Stage.prepare (branch : BranchAPI) (ap : GapAPI) (v : Spec) (ω : RowTape) : Stage v ω :=
  (Stage.exists_prepared branch ap v ω).some

namespace Stage
variable {v : Spec} {ω : RowTape} (S : Stage v ω)

def height := S.B+v.R*v.Q+1
def detCut := 2*S.height^v.P
def lo := max S.detCut (max S.L (max S.T (v.req.primeMin v.s)))
def need := S.gap.need S.lo v.h v.H
/-- Upper bound on coarse and pad labels for a whole pair of layouts. It and any
other desired finite charge can be paid by the same outer clock. -/
def wrappers := ((S.gap.C*v.H+1)*(v.h+1))^(8*v.P)
def cost := v.s + S.need + S.wrappers + v.req.outerCost v.s + 2^v.s

def p (bits : ℕ) := S.gap.primeAt bits S.lo v.h v.H
instance factPrime (bits : ℕ) : Fact (S.p bits).Prime := ⟨(S.gap.primeAt_spec bits S.lo v.h v.H).1⟩
theorem prime_mod (bits : ℕ) : S.p bits ≡ S.u [MOD S.M] := (S.gap.primeAt_spec bits S.lo v.h v.H).2.1
theorem gt_lo (bits : ℕ) : S.lo < S.p bits := S.gap.lt_primeAt ..
theorem gt_det (bits : ℕ) : S.detCut < S.p bits := (le_max_left ..).trans_lt (S.gt_lo bits)
theorem gt_palette (bits : ℕ) : S.L < S.p bits := ((le_max_left ..).trans (le_max_right ..)).trans_lt (S.gt_lo bits)
theorem gt_cut (bits : ℕ) : S.T < S.p bits := by have := S.gt_lo bits; unfold lo at this; omega
theorem gt_requested (bits : ℕ) : v.req.primeMin v.s < S.p bits := by have := S.gt_lo bits; unfold lo at this; omega

theorem signs (bits : ℕ) : S.p bits % 4 = 3 ∧ ∀ i : v.Id,
    legendreSym (S.p bits) (grid S.B v.Q i) = gridSigns ω i :=
  S.cls.prime_values _ (S.factPrime bits).out (S.prime_mod bits)

def palette (bits : ℕ) : Palette (v.A S.B) (v.σ ω) v.E S.L (S.p bits) :=
  (S.library _ (S.gt_cut bits).le (S.signs bits).1 (fun f => (S.signs bits).2 (v.flatten.symm f))).some

theorem size (bits : ℕ) : (S.palette bits).k ^ v.E ≤ (S.p bits)^2 :=
  (S.palette bits).size.trans (by rw [sq]; gcongr; exact (S.gt_palette bits).le)

theorem nonzero (bits : ℕ) :
    (∀ i : v.Id, (grid S.B v.Q i : ZMod (S.p bits)) ≠ 0) ∧
    (∀ i j : v.Id, (grid S.B v.Q i : ZMod (S.p bits)) + (grid S.B v.Q j : ZMod (S.p bits)) ≠ 0) :=
  S.sums _ (S.gt_det bits)

/-- Homogeneous cycles in this physical width, with arbitrary endpoint tags. -/
theorem determinant (bits : ℕ) {I X Y : Type*} [Fintype I] {x : I → X} {y : I → Y}
    (hx : Function.Injective x) (hy : Function.Injective y) (π : Equiv.Perm I)
    (l r : I → v.Id) (hid : ∀ i j, (l i).1 = (r j).1 → (x i,y i) = (x j,y (π j)))
    {i : I} (hi : π i ≠ i) (hI : Fintype.card I ≤ v.P) :
    (∏ j, (grid S.B v.Q (r j) : ZMod (S.p bits))) ≠ (-1 : ZMod (S.p bits))^Fintype.card I *
      ∏ j, (grid S.B v.Q (l j) : ZMod (S.p bits)) :=
  det_of_move S.privatePrimes hx hy π l r hid hi (Nat.succ_pos _) (fun i => (grid_lt i).le.trans (Nat.le_succ _)) hI (S.gt_det bits)

/-- The two *real* endpoints and the two *integer* repeat bounds at the actual
radix. The last (possibly clipped) repeat is included in the ceiling. -/
theorem window {bits : ℕ} (fit : S.need ≤ 2^bits) :
    S.gap.scale bits v.h v.H ≤ S.p bits ∧ (S.p bits:ℝ) ≤ ((2^bits:ℕ):ℝ)/(v.h*v.H : ℕ) :=
  S.gap.prime_window v.h_pos v.H_pos fit

theorem repeats {bits : ℕ} (fit : S.need ≤ 2^bits) :
    v.H ≤ 2^bits / (v.h*S.p bits) ∧ (2^bits) ⌈/⌉ (v.h*S.p bits) ≤ S.gap.C*v.H := by
  have h := S.gap.repeat_bounds v.h_pos v.H_pos fit
  have hhp := Nat.mul_pos v.h_pos (S.factPrime bits).out.pos
  exact ⟨(Nat.le_div_iff_mul_le hhp).mpr (by rw [Nat.mul_comm v.H]; exact h.1),
    (ceilDiv_le_iff_le_mul hhp).mpr h.2⟩

theorem guard_dvd {bits : ℕ} (fit : S.need ≤ 2^bits) : v.h ∣ 2^bits := by
  have h := (S.gap.repeat_bounds v.h_pos v.H_pos fit).1
  have hh : v.h ≤ 2^bits := ((Nat.le_mul_of_pos_right _ (S.factPrime bits).out.pos).trans
    (Nat.le_mul_of_pos_right _ v.H_pos)).trans h
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh)

end Stage
end E66Cohort
