import Submission.Proof.ClassSmooth126
import Submission.Proof.Surplus127Cells

/-! # Physical matched reciprocity

One signed rational frequency, with its *reduced* denominator. The cleared chart
is `F = r + m*β`; neither `F.den` and `m`, nor the prime powers inside the
period, have to be relatively prime.
-/
namespace Erdos970.Research.Short127
open ClassSmooth126
open scoped Classical
noncomputable section

instance denNeZero (q : ℚ) : NeZero q.den := ⟨q.den_nz⟩

/-- Unit-masked extension to *all* integer abscissas. -/
def maskChar {D : ℕ} [NeZero D] (a : ZMod D) (v : ZMod D) : ℂ :=
  if IsUnit v then ZMod.stdAddChar (a*v⁻¹) else 0

theorem mask_unit {D : ℕ} [NeZero D] (a v : ZMod D) : ‖maskChar a v‖ ≤ 1 := by
  unfold maskChar; split_ifs <;> simp [show ∀ x : ZMod D, ‖ZMod.stdAddChar x‖=1 from fun _ => Circle.norm_coe _]

/-- Signed numerator for the modular phase in the positive `mode` convention. -/
def twist (q : ℚ) : ZMod q.den := -(q.num : ZMod q.den)

theorem twist_isUnit (q : ℚ) : IsUnit (twist q) := by
  have eqn := q.isCoprime_num_den.intCast (R:=ZMod q.den)
  simp only [Int.cast_natCast,ZMod.natCast_self,isCoprime_zero_right] at eqn
  exact eqn.neg

/-- The clearing identity without a coprimality shortcut on the fixed core. -/
theorem clear_chart (F β : ℚ) (r : ℤ) (m : ℕ) (h : ℤ) (chart : F = r+m*β) :
    let q := (h:ℚ)*β
    (F.den:ℤ)*m*q.num = q.den*h*(F.num-F.den*r) := by
  let q := (h:ℚ)*β
  have he : (F.den:ℚ)*m*q.num = q.den*h*(F.num-F.den*r) := by
    rw [← Rat.den_mul_eq_num F,← Rat.den_mul_eq_num q,chart]; dsimp only [q]; ring
  exact_mod_cast he

theorem conductor_facts (F β : ℚ) (r : ℤ) (m : ℕ) (h : ℤ) (chart : F = r+m*β) :
    let q := (h:ℚ)*β
    q.den ∣ F.den*m ∧ F.den ∣ h.natAbs*q.den ∧
      ∀ t : ℕ, t.Prime → t ∣ m → ¬(t:ℤ) ∣ h → ¬(t:ℤ) ∣ F.num-F.den*r → t ∣ q.den := by
  let q := (h:ℚ)*β
  have he := clear_chart F β r m h chart; dsimp only at he
  change (F.den:ℤ)*m*q.num = (q.den:ℤ)*h*(F.num-F.den*r) at he
  have hd : (F.den:ℤ)*m ∣ (q.den:ℤ)*h*(F.num-F.den*r) := ⟨_,he.symm⟩
  have eqn : (q.den:ℤ) ∣ (F.den:ℤ)*m*q.num := he ▸ dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have rat := q.isCoprime_num_den.symm.dvd_of_dvd_mul_right eqn
  have cp : IsCoprime (F.den:ℤ) (F.num-F.den*r) := by simpa using F.isCoprime_num_den.symm
  have dv := cp.dvd_of_dvd_mul_right ((dvd_mul_right (F.den:ℤ) (m:ℤ)).trans hd)
  refine ⟨by exact_mod_cast rat,?_,?_⟩
  · have hh := Int.natAbs_dvd_natAbs.mpr dv
    simpa only [Int.natAbs_natCast,Int.natAbs_mul,mul_comm q.den] using hh
  · intro t ht hm hh hn
    have prime : Prime (t:ℤ) := Nat.prime_iff_prime_int.mp ht
    have hm' : (t:ℤ) ∣ (m:ℤ) := by exact_mod_cast hm
    have u := (hm'.trans (dvd_mul_left (m:ℤ) (F.den:ℤ))).trans hd
    exact_mod_cast ((prime.dvd_or_dvd ((prime.dvd_or_dvd u).resolve_right hn)).resolve_right hh)

/-- Exact on physical matches. `v*k ∣ F.den*R - F.num` is a *single* product
match (for distinct matched primes this is just CRT). Outside the matches the
right side is still defined; no claim about physical digits there is needed. -/
theorem matched_phase (F β : ℚ) (R m v k : ℕ) (h : ℤ) (hm : 0 < m) (hv : 0 < v) (hk : 0 < k)
    (chart : F = (R%m:ℕ)+m*β) (cp : (v*k).Coprime (F.den*m))
    (hit : ((v*k:ℕ):ℤ) ∣ F.den*(R:ℤ)-F.num) :
    let q := (h:ℚ)*β
    letI : NeZero (v*m*k) := ⟨(Nat.mul_pos (Nat.mul_pos hv hm) hk).ne'⟩
    ZMod.stdAddChar ((h : ZMod (v*m*k))*(R:ZMod (v*m*k))) =
      maskChar (twist q*(k:ZMod q.den)⁻¹) (v:ZMod q.den) * wave ((h:ℝ)*F/((v:ℝ)*m*k)) := by
  let q := (h:ℚ)*β
  let r := R%m
  have ch : F = ((r:ℤ):ℚ)+m*β := by simpa only [Int.cast_natCast] using chart
  have clear := clear_chart F β r m h ch
  change (F.den:ℤ)*m*q.num = (q.den:ℤ)*h*(F.num-F.den*(r:ℤ)) at clear
  have dq := (conductor_facts F β r m h ch).1
  have cp' : (v*k).Coprime q.den := cp.of_dvd_right dq
  have ⟨cv,ck⟩ := Nat.coprime_mul_iff_left.mp cp'
  let z := h*(R/m:ℕ)
  have rr : (r:ℤ)+m*(R/m:ℕ)=R := by exact_mod_cast Nat.mod_add_div R m
  have eqn : ((F.den*m:ℕ):ℤ)*((q.den:ℤ)*z-q.num) = (q.den:ℤ)*h*(F.den*(R:ℤ)-F.num) := by
    push_cast; dsimp only [z]; linear_combination -clear + (q.den:ℤ)*h*F.den*rr
  have dv : ((v*k:ℕ):ℤ) ∣ (q.den:ℤ)*z-q.num := cp.isCoprime.dvd_of_dvd_mul_left (eqn ▸ dvd_mul_of_dvd_right hit _)
  obtain ⟨a,ae⟩ := dv
  push_cast at ae
  have red := congrArg ((↑) : ℤ → ZMod q.den) ae
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,ZMod.natCast_self,zero_mul,zero_sub] at red
  have repr : twist q * (k:ZMod q.den)⁻¹ * (v:ZMod q.den)⁻¹ = (a:ZMod q.den) := by
    dsimp only [twist]; rw [red]; calc _ = (a:ZMod q.den)*((k:ZMod q.den)*(k:ZMod q.den)⁻¹)*((v:ZMod q.den)*(v:ZMod q.den)⁻¹) := by ring
                                       _ = _ := by rw [ZMod.coe_mul_inv_eq_one _ ck,ZMod.coe_mul_inv_eq_one _ cv]; ring
  let : NeZero (v*m*k) := ⟨(Nat.mul_pos (Nat.mul_pos hv hm) hk).ne'⟩
  change _ = maskChar (twist q*_) _ * _
  rw [maskChar,if_pos ((ZMod.isUnit_iff_coprime ..).mpr cv),repr,char_int,← Int.cast_natCast R,← Int.cast_mul,char_int,← wave_add]; congr 1
  have cross : (h:ℚ)*R*q.den = a*((v:ℚ)*m*k) + (h:ℚ)*F*q.den := by
    have ar : (q.den:ℚ)*(h*(R/m:ℕ))-q.num = (v:ℚ)*k*a := by
      have ar := congrArg ((↑) : ℤ → ℚ) ae
      simpa only [z,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Nat.cast_mul] using ar
    rw [← Rat.den_mul_eq_num q] at ar
    have rt : (r:ℚ)+m*(R/m:ℕ)=R := by exact_mod_cast rr
    rw [ch,Int.cast_natCast]; dsimp only [q] at ar
    linear_combination (m:ℚ)*ar - (h:ℚ)*q.den*rt
  have xr : (h:ℝ)*R*q.den = a*((v:ℝ)*m*k)+(h:ℝ)*F*q.den := by exact_mod_cast cross
  push_cast; field_simp [Nat.cast_ne_zero.mpr (Rat.den_nz q),Nat.cast_ne_zero.mpr hv.ne',Nat.cast_ne_zero.mpr hm.ne',Nat.cast_ne_zero.mpr hk.ne']; linarith only [xr]

end
end Erdos970.Research.Short127
