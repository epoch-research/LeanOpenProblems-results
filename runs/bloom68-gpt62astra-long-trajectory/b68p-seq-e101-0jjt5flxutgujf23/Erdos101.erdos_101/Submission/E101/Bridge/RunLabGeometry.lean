import Submission.E101.Bridge.RunPhysical
import Submission.E101.Additive.PacketCircuit
import Submission.E101.Additive.PacketScale

/-! # Physical columns and caps at a simultaneous metric lift

There is **no four-cap on the limiting velocities or limiting lab rays**.
On a finite true redraw, two different names have different velocities.
Their incidence point tests the entire dual pencil: this also deals with
collinear sets of fewer than two names and with planes at infinity. -/
namespace E101.Bridge.Run.Lab
open Periods Terminal.Packet Terminal Finset Matrix Submodule Module
open scoped Classical
noncomputable section

abbrev vec (a : ℝˣ) (v h : ℝ) : Col := (a:ℝ) • ![1,v,h]

theorem nz (a : ℝˣ) (v h : ℝ) : vec a v h ≠ 0 := fun eqn => a.ne_zero (by simpa [vec] using congrFun eqn 0)

/-- Comparing all three coordinates; the first coordinate recovers the
scalar and the remaining two recover the complete geometric name. -/
theorem data_of_scaled {a b : ℝˣ} {v h v' h' c : ℝ} (eqn : c • vec a v h = vec b v' h') : v = v' ∧ h = h' := by
  have zero : c*(a:ℝ) = (b:ℝ) := by simpa [vec] using congrFun eqn 0
  have aux {x y : ℝ} (e : c*((a:ℝ)*x) = (b:ℝ)*y) : x = y := by rw [← mul_assoc,zero] at e; exact mul_left_cancel₀ b.ne_zero e
  exact ⟨aux (congrFun eqn 1),aux (congrFun eqn 2)⟩

theorem independent {a b : ℝˣ} {v v' h h' : ℝ} (ne : v ≠ v') : LinearIndependent ℝ ![vec a v h,vec b v' h'] :=
  (LinearIndependent.pair_iff' (nz a v h)).mpr fun _ eqn => ne (data_of_scaled eqn).1

def test (p : ℝ × ℝ) : Col →ₗ[ℝ] ℝ := p.2 • LinearMap.proj 0 - p.1 • LinearMap.proj 1 - LinearMap.proj 2

theorem mem_ker {p : ℝ × ℝ} {s : ℝˣ} {v h : ℝ} : vec s v h ∈ (test p).ker ↔ v*p.1+h = p.2 := by
  change p.2*((s:ℝ)*1)-p.1*((s:ℝ)*v)-(s:ℝ)*h=0 ↔ _
  rw [show p.2*((s:ℝ)*1)-p.1*((s:ℝ)*v)-(s:ℝ)*h = (s:ℝ)*(p.2-(v*p.1+h)) by ring,
      mul_eq_zero,or_iff_right s.ne_zero,sub_eq_zero,eq_comm]

private theorem test_ne (p : ℝ × ℝ) : test p ≠ 0 := by
  intro e; have h := LinearMap.congr_fun e ![0,0,1]; change p.2*0-p.1*0-1 = 0 at h; linarith

theorem plane_le {x y : Col} {p : ℝ × ℝ} (hx : x ∈ (test p).ker) (hy : y ∈ (test p).ker) : plane x y ≤ (test p).ker := by
  apply span_le.mpr; rintro _ ⟨i,rfl⟩; fin_cases i <;> assumption

theorem onLine {a b c : Col} {p : ℝ × ℝ} (h₀ : a ∈ (test p).ker) (h₁ : b ∈ (test p).ker) (h₂ : c ∈ (test p).ker) : OnLine a b c := by
  intro ind
  have full := ind.span_eq_top_of_card_eq_finrank' (by simp)
  have le : span ℝ (Set.range ![a,b,c]) ≤ (test p).ker := by apply span_le.mpr; rintro _ ⟨i,rfl⟩; fin_cases i <;> assumption
  exact test_ne _ (LinearMap.ker_eq_top.mp (top_unique (full ▸ le)))

/-- Every bank in the actual finite lift inherits the true cap of its
FourDiagram. Rescaling is independent on different names. -/
theorem bank_cap {W R N : Type*} [Fintype W] [Fintype N] (D : FourDiagram W R) (key : N → W)
    (inj : Function.Injective key) (s : N → ℝˣ) : BankCap (fun i => vec (s i) (D.vel (key i)) (D.off (key i))) := by
  let Y i := vec (s i) (D.vel (key i)) (D.off (key i))
  refine ⟨fun i => nz (s i) _ _,fun {i j} ⟨_,_,eqn⟩ => inj (D.vel_inj (data_of_scaled eqn).1),?_⟩
  intro x y; let S := univ.filter fun i => Y i ∈ plane x y
  change S.card ≤ 4; by_cases tiny : S.card ≤ 1
  · omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge tiny)
  have vi := D.vel_inj.ne (inj.ne ne)
  let u := key i; let v := key j
  let t := (D.off v-D.off u)/(D.vel u-D.vel v); let p := (t,D.vel u*t+D.off u)
  have ker₀ : Y i ∈ (test p).ker := mem_ker.mpr rfl
  have ker₁ : Y j ∈ (test p).ker := by
    apply mem_ker.mpr; change D.vel v*t+D.off v = D.vel u*t+D.off u
    have e : t*(D.vel u-D.vel v) = D.off v-D.off u := div_mul_cancel₀ _ (sub_ne_zero.mpr vi)
    linarith
  have ind : LinearIndependent ℝ ![Y i,Y j] := independent vi
  have sub : plane (Y i) (Y j) ≤ plane x y := by
    apply span_le.mpr; rintro _ ⟨l,rfl⟩; fin_cases l
    · exact (mem_filter.mp hi).2
    · exact (mem_filter.mp hj).2
  have eqn : plane (Y i) (Y j) = plane x y := by
    apply eq_of_le_of_finrank_le sub; change finrank ℝ (plane x y) ≤ finrank ℝ (span ℝ (Set.range ![Y i,Y j]))
    rw [finrank_span_eq_card ind]; exact finrank_range_le_card ![x,y]
  apply le_trans _ (D.cap p.1 p.2); apply card_le_card_of_injOn key _ inj.injOn
  intro n hn; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
  apply (mem_ker (s := s n)).mp; apply plane_le ker₀ ker₁
  rw [eqn]; exact (mem_filter.mp hn).2

end
end E101.Bridge.Run.Lab
