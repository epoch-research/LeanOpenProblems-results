import Submission.Proof.HostCells31
import Submission.Proof.Lite23

/-! # Partitioning the physical retained host sum

The direct component is one signed sum, on a filter of the original occupied
addresses. Only its complement is estimated rectangle by rectangle. The primed
arm may be the original baseline or the same enlarged tagged arm. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HostSum31
open Real Filter Finset HostFreeze29 HostCells31 Dyad27 Volume27 CRT23
open scoped Classical
noncomputable section

/-- All row information is exactly as in `Lite23.Bill`. No assumption is made
about all prime factors being different across the two arms. -/
structure Scene (rad al ah : ℝ) (Y : ℕ) where
  C : Palette
  v : ℕ
  a : ℤ
  c : ℤ
  vp : 0 < v
  den : (v : ℝ) ≤ (Y : ℝ)^(al/1000)
  num : |(a : ℝ)| ≤ (v : ℝ)*(Y : ℝ)^(1+al/1000)
  off : On C.Fᶜ v
  tags : ∀ p ∈ C.T, p ∈ (Lite23.safe Y).primesLE ∧ (Y : ℝ)^al ≤ p ∧ (p : ℝ) ≤ (Y : ℝ)^ah
  mass : (∑ p ∈ C.T, (p : ℝ)⁻¹) ≤ 2
  L : Lift ((HostPay31.upper rad Y)^2) v a c (Lite23.safe Y).primesLE C.F
  data : Data v a c (Lite23.safe Y).primesLE C.F
  flag : Bool

abbrev left (rad al : ℝ) (Y : ℕ) : Arm :=
  Arm.D1 (HostPay31.cut rad Y) (HostPay31.upper rad Y) (Lite23.safe Y)
    ⌊(Y : ℝ)^(al/200)⌋₊ (↑(Lite23.safe Y).primesLE : Set ℕ)

variable {rad al ah : ℝ} {Y : ℕ}

abbrev Scene.right (s : Scene rad al ah Y) : Arm :=
  if s.flag then left rad al Y else
    Arm.D0 (HostPay31.cut rad Y) (HostPay31.upper rad Y) (Lite23.safe Y) (↑(Lite23.safe Y).primesLE : Set ℕ)

lemma Scene.right_fields (s : Scene rad al ah Y) :
    s.right.mLo = HostPay31.cut rad Y ∧ s.right.mHi = HostPay31.upper rad Y ∧
    s.right.allowed = (↑(Lite23.safe Y).primesLE : Set ℕ) := by
  cases hm : s.flag <;> simp [Scene.right,hm,left,Arm.D0,Arm.D1]

abbrev Scene.rects (s : Scene rad al ah Y) := occ rad Y s.v s.C (left rad al Y) s.right

abbrev Scene.kernel (s : Scene rad al ah Y) :=
  fun q ↦ Masked23.clippedErr 1 Y (anchor 1 s.a s.v) q s.L.c

abbrev Scene.charge (s : Scene rad al ah Y) :=
  Dyad27.bill s.C (left rad al Y) s.right (HostPay31.upper rad Y) (mode Y s.v s.C) s.kernel

abbrev Scene.dir (s : Scene rad al ah Y) (J : ℕ) := IsDirect Y J s.v s.a s.C

def Scene.sub (s : Scene rad al ah Y) (J : ℕ) := s.rects.filter (s.dir J)

/-- Uniform numerical inputs at both orientations of every *actual* rectangle. -/
theorem Scene.inputs (s : Scene rad al ah Y) {J τ D : ℕ} (paid : HostPay31.Run rad al Y J τ D)
    (hal : al ≤ ah) (hhi : ah ≤ 1/10000) {x : Rect} (hx : x ∈ s.rects) :
    Inputs Y J τ D s.v s.a s.C al x := by
  have hhi' : ah ≤ 1/5000 := hhi.trans (by norm_num)
  have shelf (p : ℕ) (hp : p ∈ s.C.T) : (Y : ℝ)^al ≤ p ∧ (p : ℝ) ≤ (Y : ℝ)^(1/5000 : ℝ) :=
    ⟨(s.tags p hp).2.1, (s.tags p hp).2.2.trans (rpow_le_rpow_of_exponent_le paid.rad.Y1 hhi')⟩
  exact select paid le_rfl (hal.trans hhi') shelf rfl le_rfl le_rfl s.right_fields.1.ge s.right_fields.2.1.le
    s.vp s.den (s.num.trans_eq (mul_comm ..)) hx

/-- Price any subfamily by the original cutoff and both original index bounds.
This does not replace the opening-index cap by the later direct cofactor ceiling. -/
lemma price_subset {δ : ℝ} {J τ D v : ℕ} {C : Palette} {A B : Arm} (paid : HostPay31.Run rad δ Y J τ D)
    {S : Finset Rect} (hS : S ⊆ occ rad Y v C A B) {f : Rect → ℝ}
    (hf : ∀ x ∈ S, |f x| ≤ (log Y * HostPay31.fee τ D)*x.vol) : |∑ x ∈ S, f x| ≤ Y := by
  have ha b (h : b ∈ S) := (mem_occupied.mp (hS h)).2
  apply paid.prices S (fun b ↦ mode Y v C (shell b)) f
  · exact fun b hb ↦ a_pos_of_mem_active (ha b hb)
  · intro b hb
    have hs := mem_shells.mp (mem_occupied.mp (hS hb)).1
    exact j_le_of_mem_active (ha b hb) (mem_Icc.mp hs.2.1).2 (mem_Icc.mp hs.2.2.1).2
  · exact fun b hb ↦ (parent_bounds_of_mem_active (ha b hb)).1
  · exact fun b hb ↦ (parent_bounds_of_mem_active (ha b hb)).2
  · exact hf

/-- The identity, including the fixed mode, both physical dyadic axes, the full
signed prefactor, the clipped kernel, and the seven true summation indices. -/
theorem Scene.shell_eq (s : Scene rad al ah Y) :
    Lite23.Sum Y rad al s.a s.v s.C s.L.c s.flag = ∑ x ∈ s.rects, s.charge x :=
  shell_cells s.C (left rad al Y) s.right (HostPay31.upper rad Y) (HostPay31.idx rad Y) (HostPay31.idx rad Y)
    (GR rad Y) (mode Y s.v s.C) s.kernel

/-- Only a *single signed sum* is required on the direct subfamily. No absolute
sum or monotonicity of a signed sum under enlargement of that subfamily. -/
theorem Scene.priced (s : Scene rad al ah Y) {J τ D : ℕ} (paid : HostPay31.Run rad al Y J τ D)
    (hn : ∀ x ∈ s.rects, ¬s.dir J x → |s.charge x| ≤ (log Y * HostPay31.fee τ D)*x.vol)
    (hd : |∑ x ∈ s.sub J, s.charge x| ≤ Y) :
    |Lite23.Sum Y rad al s.a s.v s.C s.L.c s.flag| ≤ 2*Y := by
  classical
  let S := s.rects.filter fun x ↦ ¬s.dir J x
  have hs : S ⊆ s.rects := filter_subset ..
  have hx := price_subset paid hs (fun x hx ↦ hn x (hs hx) (mem_filter.mp hx).2)
  have he := sum_filter_add_sum_filter_not s.rects (s.dir J) s.charge
  rw [s.shell_eq, ←he]
  exact (abs_add_le ..).trans ((add_le_add hd hx).trans_eq (two_mul _).symm)

/-- Type of the physical receipt at a fixed scale. `J` is already chosen before
this clock; hence the direct AP theorem can also choose all its fiscal exponents
before letting `Y` vary. No uniformity in `J` is assumed. -/
def Receive (Q : ∀ {rad al ah : ℝ} {Y : ℕ}, Scene rad al ah Y → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ al ah rad : ℝ, 0 < al → al < ah → ah ≤ 1/10000 → 0 < rad →
    ∀ J : ℕ, ∀ᶠ Y : ℕ in atTop, ∀ τ D : ℕ, HostPay31.Run rad al Y J τ D →
      ∀ s : Scene rad al ah Y, Q s J τ D

/-- Exact pointwise receipt needed **only** off the direct subfamily. -/
def NonDirect : Prop := Receive (fun {_ _ _ Y} s J τ D ↦
  ∀ x ∈ s.rects, ¬s.dir J x → |s.charge x| ≤ (log Y * HostPay31.fee τ D)*x.vol)

/-- Exact direct receipt, at ε=1. -/
def Direct : Prop := Receive (fun {_ _ _ Y} s J _ _ ↦ |∑ x ∈ s.sub J, s.charge x| ≤ Y)

/-- The original signed host-bill endpoint, with Ω=2. `Receive`'s `J`-dependent
clocks are joined *after* choosing `J`, not with a fictitious common threshold. -/
theorem bill_of_branches (hn : NonDirect) (hd : Direct) : Lite23.Bill := by
  intro al ah rad hal hah hhi hrad
  obtain ⟨J,_,hJ⟩ := HostPay31.run rad al hrad.le hal
  refine ⟨2,?_⟩
  filter_upwards [hJ,hn al ah rad hal hah hhi hrad J,hd al ah rad hal hah hhi hrad J] with Y hY hn' hd'
  obtain ⟨τ,D,paid⟩ := hY
  intro C v a c hv hvs hnum hoff htags hmass L data flag
  let s : Scene rad al ah Y := ⟨C,v,a,c,hv,hvs,hnum,hoff,htags,hmass,L,data,flag⟩
  exact (le_abs_self _).trans (s.priced paid (hn' τ D paid s) (hd' τ D paid s))

end
end Erdos970.HostSum31
