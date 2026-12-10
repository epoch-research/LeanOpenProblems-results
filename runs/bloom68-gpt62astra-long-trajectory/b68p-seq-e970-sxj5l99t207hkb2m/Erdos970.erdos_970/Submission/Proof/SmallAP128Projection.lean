import Submission.Proof.SmallAP128Lift
import Submission.Proof.SmallAP128Bands

/-! Project actual prime measures, leaving the (at most one, jointly over a
window of levels) exceptional mode in the answer. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter
open scoped Classical
noncomputable section

def weakChars (Q q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) := univ.filter (smallAt Q)
def windowBill (Q : ℕ) := powerCost+16*(windowScale Q)^25

theorem weak_card {Q q : ℕ} [NeZero q] (sz : q≤Q) : (weakChars Q q).card ≤ 1 := by
  refine card_le_one.mpr fun χ c ψ d => changeLevel_injective (dvd_mul_right q q) ?_
  exact window_unique sz sz χ ψ (mem_filter.mp c).2 (mem_filter.mp d).2

theorem weak_quadratic {Q q : ℕ} [NeZero q] (sz : q≤Q) {χ : DirichletCharacter ℂ q} (hc : χ ∈ weakChars Q q) : χ^2=1 := by
  let A := windowScale Q
  have ll := log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_le.mpr sz)
  have a : 1000+log q≤A := by dsimp [A,windowScale]; linarith only [ll,log_natCast_nonneg Q]
  have al : 1≤A := by dsimp [A,windowScale]; linarith only [log_natCast_nonneg Q]
  have low : 1/(2*A^23) ≤ 1/(2*(1000+log q)^22) := by apply one_div_le_one_div_of_le (by positivity); gcongr; exact (pow_le_pow_left₀ (by positivity) a 22).trans (pow_le_pow_right₀ al (by decide : 22≤23))
  by_contra nr; exact ((mem_filter.mp hc).2.2.trans_le low).not_ge (nonreal_L_lower χ nr)

theorem window_twist {Q q : ℕ} [NeZero q] (sz : q≤Q) (χ : DirichletCharacter ℂ q) (nt : χ≠1) (ne : χ∉weakChars Q q) (X : ℕ) :
    ‖primeTwist χ X‖ ≤ windowBill Q := by
  let A := windowScale Q; have Ap : 0<A := by dsimp [A,windowScale]; positivity
  have h : 1/(2*A^23)≤ ‖χ.LFunction 1‖ := le_of_not_gt (fun bad => ne (mem_filter.mpr ⟨mem_univ _,nt,bad⟩))
  have u : conductorLog q≤A := by dsimp [conductorLog,A,windowScale]; linarith only [log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_le.mpr sz),log_natCast_nonneg Q]
  apply (primeTwist_bound χ nt X).trans; unfold windowBill; gcongr 1
  calc _ ≤ 8*A^2/(1/(2*A^23)) := div_le_div₀ (by positivity) (by gcongr; linarith only [conductorLog_ge q]) (by positivity) h
       _ = _ := by dsimp [A]; field_simp; ring

def logWeight (n : ℕ) : ℝ := log n/n

def primeBand (l u : ℕ) := Nat.primesLE u \ Nat.primesLE l

def transform {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) := ∑ n∈S,(logWeight n) • χ n

def mass (S : Finset ℕ) := ∑ n∈S,logWeight n

theorem principal_transform {q : ℕ} (S : Finset ℕ) (hu : ∀ p ∈ S, IsUnit (p:ZMod q)) :
    transform (1:DirichletCharacter ℂ q) S=(mass S:ℂ) := by
  simp only [transform,mass,Complex.real_smul,Complex.ofReal_sum]; exact sum_congr rfl fun p hp => by rw [MulChar.one_apply (hu p hp),mul_one]

theorem primeBand_units {q l u p : ℕ} [NeZero q] (qm : q≤l) (hp : p∈primeBand l u) : IsUnit (p:ZMod q) := by
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hp; obtain ⟨_,pr⟩ := Nat.mem_primesLE.mp hu
  exact (ZMod.isUnit_prime_iff_not_dvd pr).mpr (fun dv => hl (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (NeZero.pos q) dv).trans qm,pr⟩))

theorem band_transform {q l u : ℕ} (χ : DirichletCharacter ℂ q) (lu : l≤u) :
    transform χ (primeBand l u)=primeTwist χ u-primeTwist χ l := eq_sub_of_add_eq (sum_sdiff (Nat.primesLE_mono lu))

theorem band_transform_cap {Q q l u : ℕ} [NeZero q] (sz : q≤Q) (lu : l≤u) (χ : DirichletCharacter ℂ q) (nt : χ≠1) (ne : χ∉weakChars Q q) :
    ‖transform χ (primeBand l u)‖ ≤ 2*windowBill Q := by
  rw [band_transform χ lu]; exact (norm_sub_le ..).trans ((add_le_add (window_twist sz χ nt ne u) (window_twist sz χ nt ne l)).trans_eq (two_mul _).symm)

/-- The error after keeping the principal and weak characters. No φ(q) factor
is lost *per retained mode*; the displayed cost is the sum on the rest. -/
theorem project_rest {Q q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) {B : ℝ} (bp : 0≤B)
    (h : ∀ χ : DirichletCharacter ℂ q, χ≠1 → χ ∉ weakChars Q q → ‖f χ‖≤B) :
    ‖(∑ χ, f χ)-f 1-∑ χ ∈ weakChars Q q, f χ‖ ≤ q.totient*B := by
  let S := ({1}ᶜ : Finset (DirichletCharacter ℂ q)); let W := weakChars Q q
  have sub : W ⊆ S := by intro χ hc; simpa [S] using (mem_filter.mp hc).2.1
  have spl := sum_sdiff (f:=f) sub
  rw [Fintype.sum_eq_add_sum_compl 1,add_sub_cancel_left,show (∑ χ ∈ {1}ᶜ, f χ)-(∑ χ∈W,f χ)=∑ χ∈S\W,f χ from (eq_sub_of_add_eq spl).symm]
  have s := norm_sum_le_of_le (f:=f) (n:=fun _ => B) (S\W) (fun χ hc => h χ (by simpa [S] using (mem_sdiff.mp hc).1) (mem_sdiff.mp hc).2)
  simp only [sum_const,nsmul_eq_mul] at s
  apply s.trans; apply mul_le_mul_of_nonneg_right _ bp; apply Nat.cast_le.mpr
  rw [←card_eq_totient_of_hasEnoughRootsOfUnity ℂ q,Nat.card_eq_fintype_card]; exact card_le_univ _

/-- Projection of the actual ordinary prime band: one common primitive exceptional
profile in the entire head; no assertion about the sign of that profile. -/
theorem AP_window {Q q l u : ℕ} [NeZero q] (sz : q≤Q) (ql : q≤l) (lu : l≤u) {a : ZMod q} (ha : IsUnit a) :
    let S := primeBand l u
    ‖(q.totient:ℂ)*(mass (classBand a l u):ℂ)-(mass S:ℂ) -
      ∑ χ ∈ weakChars Q q, χ a⁻¹ * transform χ S‖ ≤ q.totient*(2*windowBill Q) := by
  let S := primeBand l u; let f := fun χ : DirichletCharacter ℂ q => χ a⁻¹*transform χ S
  have eqn : (q.totient:ℂ)*(mass (classBand a l u):ℂ)=∑ χ,f χ := by
    simp only [f,transform,Complex.real_smul,mul_sum]; rw [sum_comm]
    simp only [mass,classBand,S,primeBand,sum_filter,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp_rw [show ∀ χ : DirichletCharacter ℂ q, χ a⁻¹*((logWeight p:ℂ)*χ p)=(logWeight p:ℂ)*(χ a⁻¹*χ p) by intro χ; ring,←mul_sum,sum_char_inv_mul_char_eq ℂ ha]
    by_cases eq : (p:ZMod q)=a
    · simp [eq,mul_comm]
    · simp [eq,Ne.symm eq]
  have au : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit a ha).symm⟩
  have fp : f 1=(mass S:ℂ) := by simp [f,MulChar.one_apply au,principal_transform S (fun p hp => primeBand_units ql hp)]
  dsimp only; rw [eqn,←fp]
  apply project_rest (Q:=Q) f (by dsimp [windowBill,windowScale]; positivity [powerCost_nonneg])
  intro χ nt ne; rw [show f χ=χ a⁻¹*transform χ S by rfl,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (band_transform_cap sz lu χ nt ne)

end
end Erdos970.Research.SmallAP128
