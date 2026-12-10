import Submission.Proof.ClassSmooth126Owner
import Submission.Proof.ClassSmooth126CRT
import Submission.Proof.ClassSmooth126Scales
import Submission.Proof.ClassSmooth126Raw

/-! # Numerical physical-class expansion for covered124

Use `raw_surplus` for (4), `retained` and `summand_exact` for (5),
`physical_phase` and `common_grid` for (9). This file also normalizes the
numerical pole factors uniformly over the whole finite catalogue, including
ineligible entries. It does not assume or conclude a large group signal.
-/
namespace Erdos970.Research.ClassSmooth126
open Finset
noncomputable section

/-- The two genuine **index** characters, with precisely one physical origin. -/
def localPair (D q n : ℕ) [NeZero q] [NeZero n] (R : ℕ) (h : ℤ) : ℂ :=
  localPhase q h (indexDigit q D (R%D) (R:ZMod q)) n *
  localPhase n h (indexDigit n D (R%D) (R:ZMod n)) q

@[simp] theorem norm_localPair (D q n : ℕ) [NeZero q] [NeZero n] (R : ℕ) (h : ℤ) :
    ‖localPair D q n R h‖ = 1 := by simp [localPair]

/-- The literal summand of the finite expansion at any integer lift of the
physical class. Set `D=p*m`. No origin phase is included in `numerical`. -/
theorem summand_exact {D q n : ℕ} [NeZero D] [NeZero q] [NeZero n] (cp : q.Coprime n)
    (cq : D.Coprime q) (cn : D.Coprime n) (N b k R : ℕ) (h : ℤ) :
    ZMod.stdAddChar ((h:ZMod (D*q*n))*(R:ZMod (D*q*n))) * numerical N b k h (((D*q*n:ℕ):ℝ)⁻¹) =
    wave ((h:ℝ)*((R%D:ℕ):ℝ)/((D:ℝ)*q*n)) * localPair D q n R h * numerical N b k h (((D*q*n:ℕ):ℝ)⁻¹) := by
  rw [physical_phase cp cq cn]; rfl

theorem numerical_unit (N b k : ℕ) {u : ℝ} (hu : 0<u) {h : ℤ} (hn : h≠0)
    (half : 2*|(h:ℝ)*u| ≤ 1) : ‖numerical N b k h u‖ ≤ 1 := by
  apply (numerical_bv _ _ _ hu hn half).trans
  have d : (1:ℝ) ≤ |(h:ℝ)| := by
    have hh : (1:ℝ) ≤ h.natAbs := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hn)
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hh
  exact (div_le_one (by positivity)).mpr (by linarith)

/-- Joint loss from gridding the owner and dropping the origin phase. Only the
index digits in `localPair` are owner-specific in the approximating summand.
The label has `J` possible values and is identical across all tuples `m,q,n`
in the dyad. `half` is automatic on the retained physical signed list. -/
theorem common_grid {p m q n J : ℕ} [NeZero p] [NeZero m] [NeZero q] [NeZero n] [NeZero J]
    (cp : q.Coprime n) (cq : (p*m).Coprime q) (cn : (p*m).Coprime n)
    (N b k R : ℕ) {h : ℤ} (hn : h≠0) {P : ℝ} (hP : 0<P) (lo : P≤p) (hi : (p:ℝ)<2*P)
    (half : 2*|(h:ℝ)*((p*m*q*n:ℕ):ℝ)⁻¹| ≤ 1) :
    let g := label (J := J) ((p:ℝ)/P) ((one_le_div hP).mpr lo) ((div_lt_iff₀ hP).mpr hi)
    let Z := gridded N b (k+1) h P ((m*q*n:ℕ):ℝ) g
    ‖Z‖ ≤ 1/(2*|(h:ℝ)|) ∧
    ‖ZMod.stdAddChar ((h:ZMod (p*m*q*n))*(R:ZMod (p*m*q*n))) * numerical N b (k+1) h ((p*m*q*n:ℕ):ℝ)⁻¹ -
      localPair (p*m) q n R h * Z‖ ≤
      2*Real.pi*|(h:ℝ)|/((q:ℝ)*n) + (16*((width N b (k+1):ℝ)/((b:ℝ)+1)) + 8*(k+1) + 9)/J := by
  let M := ((m*q*n:ℕ):ℝ)
  have hm : 0 < M := Nat.cast_pos.mpr (NeZero.pos _)
  have eqn : ((p*m*q*n:ℕ):ℝ) = (p:ℝ)*M := by dsimp only [M]; push_cast; ring
  have gr := owner_grid N b k (J := J) hP hm lo hi hn (eqn ▸ half)
  dsimp only at gr ⊢
  let g := label (J := J) ((p:ℝ)/P) ((one_le_div hP).mpr lo) ((div_lt_iff₀ hP).mpr hi)
  let Z := gridded N b (k+1) h P M g
  let T := numerical N b (k+1) h ((p*m*q*n:ℕ):ℝ)⁻¹
  let O := wave ((h:ℝ)*((R%(p*m):ℕ):ℝ)/(((p*m:ℕ):ℝ)*q*n))
  let B := localPair (p*m) q n R h
  have ub : ‖B‖ = 1 := norm_localPair ..
  have un : ‖T‖ ≤ 1 := numerical_unit _ _ _ (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))) hn half
  have oe : ‖O-1‖ ≤ 2*Real.pi*|(h:ℝ)|/((q:ℝ)*n) := origin_error _ _
  have ge : ‖T-Z‖ ≤ (16*((width N b (k+1):ℝ)/((b:ℝ)+1)) + 8*(k+1) + 9)/J := by dsimp only [T,Z]; rw [eqn]; exact gr.1
  refine ⟨gr.2,?_⟩
  rw [summand_exact cp cq cn]; change ‖O*B*T-B*Z‖ ≤ _
  rw [show O*B*T-B*Z = B*((O-1)*T+(T-Z)) by ring,norm_mul,ub,one_mul]
  exact (norm_add_le ..).trans (add_le_add (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) un).trans oe) ge)

/-- The size of `a/(a-1)` with harmless total-division conventions at `a≤1`. -/
def pole (a : ℕ) : ℝ := (a:ℝ)/((a-1:ℕ):ℝ)

theorem pole_le (a : ℕ) : pole a ≤ 2 := by
  by_cases h : 1 < a
  · have ha : (0:ℝ) < (a-1:ℕ) := by exact_mod_cast (by omega : 0 < a-1)
    rw [pole,div_le_iff₀ ha]; exact_mod_cast (by omega : a ≤ 2*(a-1))
  · have ha : a-1=0 := by omega
    simp [pole,ha]

/-- Absolute normalization of the pole factors; no selected prime is required
for the bound. `u` contains names only, not digits or trial symbols. -/
def tariff {r : ℕ} (q : ℕ) (u : Fin r → ℕ) : ℝ :=
  (pole q * ∏ j, pole (u j)) / 2^(r+1)

theorem tariff_unit {r : ℕ} (q : ℕ) (u : Fin r → ℕ) : |tariff q u| ≤ 1 := by
  have nn (a : ℕ) : 0 ≤ pole a := by unfold pole; positivity
  rw [tariff, abs_of_nonneg (div_nonneg (mul_nonneg (nn _) (prod_nonneg fun _ _ => nn _)) (by positivity)), div_le_one (by positivity)]
  have hp : (∏ j, pole (u j)) ≤ ∏ _j : Fin r, (2:ℝ) := prod_le_prod (fun _ _ => nn _) (fun _ _ => pole_le _)
  simpa [pow_succ,mul_comm] using mul_le_mul (pole_le q) hp (prod_nonneg fun _ _ => nn _) (by norm_num : (0:ℝ)≤2)

/-- Public, trial-blind numerical weight for any catalogue entry. Invalid
numerical tests (including a noncentered fictitious grid/mode if desired)
are set to zero. Every true retained entry passes the half-circle test at
all grid labels when `2|h| ≤ P*m*q*n` and `P>0`. -/
def packetWeight {r J : ℕ} (N b k : ℕ) (h : ℤ) (P : ℝ) (m : ℕ)
    (ok : ℕ → (Fin r → ℕ) → Prop) (g : Fin J) (q : ℕ) (u : Fin r → ℕ) : ℂ := by
  classical
  let M := ((m*q* ∏ i, u i : ℕ):ℝ)
  let v := (P*ratio J g*M)⁻¹
  exact if ok q u ∧ 0<v ∧ 2*|(h:ℝ)*v| ≤ 1 then
    (tariff q u : ℂ) * gridded N b k h P M g else 0

theorem packetWeight_unit {r J : ℕ} (N b k : ℕ) {h : ℤ} (hn : h≠0) (P : ℝ) (m : ℕ)
    (ok : ℕ → (Fin r → ℕ) → Prop) (g : Fin J) (q : ℕ) (u : Fin r → ℕ) :
    ‖packetWeight N b k h P m ok g q u‖ ≤ 1 := by
  classical
  unfold packetWeight; dsimp only; split_ifs with he
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ (tariff_unit ..) (norm_nonneg _) (numerical_unit _ _ _ he.2.1 hn he.2.2)
  · simp

end
end Erdos970.Research.ClassSmooth126
