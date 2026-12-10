import Submission.Proof.Short127Inputs
import Submission.Proof.Short127Geometry
import Submission.Proof.Short127Pairs
import Submission.Proof.Short127Energy

/-! # Two finite vetoes for one and the same positively supplying group -/
namespace Erdos970.Research.Short127.Group
open Finset ClassSmooth126
open scoped ComplexConjugate Classical
noncomputable section
variable (G : Group)

abbrev V := 2*lip G.N G.b G.l
abbrev Y := rate G.P G.m G.K G.h G.F
abbrev E := err G.V G.Y G.D G.P
abbrev row := entry G.N G.b G.l G.h G.F G.m (twist G.q)

theorem physical_eq {v} (hv : v∈G.H) : G.physical v = ∑ k ∈ G.T, G.coeff k * G.row k v := by
  apply sum_congr rfl; intro k hk; congr 1
  have vp := G.pp.trans_le (mem_Ico.mp (G.box hv)).1
  let : NeZero (v*G.m*k) := ⟨(Nat.mul_pos (Nat.mul_pos vp G.mp) (G.kpos hk)).ne'⟩
  rw [Surplus127.mode_eq,matched_phase G.F G.β G.R G.m v k G.h G.mp vp (G.kpos hk) G.chart (G.coprime v hv k hk) (G.matched v hv k hk)]
  simp only [row,entry,weightAt,Nat.cast_mul,arch]; congr 2; congr 1; ring

theorem signal_cut {M δ : ℝ} (mass : ∑ k ∈ G.T, ‖G.coeff k‖≤M) (signal : G.Signal δ) :
    δ*(|(G.h:ℝ)| *((G.b:ℝ)+1)) ≤ M*(G.C*((G.P:ℝ)*G.m*G.K)) := by
  apply cut_of_signal G.pp G.mp G.hn G.T G.H G.ne G.box G.coeff
    (fun k v => maskChar (twist G.q*(k:ZMod G.D)⁻¹) v*wave (arch G.h G.F G.m k/v))
    (fun k hk => by exact_mod_cast (G.products k hk).2) (fun _ hk => G.kpos hk) (fun _ hk => G.full_half hk) _ mass (Nat.cast_nonneg _)
  · exact signal.trans_eq (sum_congr rfl fun v hv => congrArg norm (G.physical_eq hv))
  · intro k _ v _; simpa only [norm_mul,norm_wave,mul_one] using mask_unit (twist G.q*(k:ZMod G.D)⁻¹) (v:ZMod G.D)

theorem prices {k j} (hk : k∈G.T) (hj : j∈G.T) :
    |freq G.h G.F G.m k j|/G.P ≤ G.Y ∧ G.Y*(k.dist j:ℝ) ≤ |freq G.h G.F G.m k j|/G.P*((G.C:ℝ)^2*G.K) :=
  freq_prices G.pp G.mp G.kp (G.products _ hk).1 (G.products _ hj).1 (Nat.cast_pos.mpr G.cn)
    (by exact_mod_cast (G.products k hk).2) (by exact_mod_cast (G.products j hj).2) _ _

private theorem aggregate {M Z δ B X : ℝ} (dt : 0≤δ) (signal : G.Signal δ) (mass : ∑ k ∈ G.T, ‖G.coeff k‖ ≤ M)
    (sup : ∀ k ∈ G.T, ‖G.coeff k‖≤Z) (bad : ℕ → ℕ → Prop) [DecidableRel bad] (bp : 0≤B) (zp : 0≤Z) (xp : 0≤X)
    (count : ∀ k ∈ G.T, ((G.T.filter (bad k)).card:ℝ) ≤ X)
    (pair : ∀ k ∈ G.T, ∀ j ∈ G.T, ‖∑ i ∈ range G.P, G.row k (G.P+i)*conj (G.row j (G.P+i))‖ ≤
      G.P*(B+if bad k j then 1 else 0)) :
    δ^2 ≤ ((G.P:ℝ)/G.H.card)*M*(M*B+Z*X) := by
  have s := signal.trans_eq (sum_congr rfl fun v hv => congrArg norm (G.physical_eq hv))
  have e := energy G.T G.H G.coeff G.row G.box G.ne dt s _ pair
  have r := charge_rows G.T G.coeff bad mass sup bp zp xp count
  have hh := e.trans (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))
  have hp : (0:ℝ)<G.H.card := Nat.cast_pos.mpr (card_pos.mpr G.ne)
  apply le_of_mul_le_mul_left _ hp; apply hh.trans_eq; field_simp

private theorem pair {k j} (hk : k∈G.T) (hj : j∈G.T) :
    let A := freq G.h G.F G.m k j
    let Z := ‖∑ i ∈ range G.P, G.row k (G.P+i)*conj (G.row j (G.P+i))‖
    Z ≤ G.P*(G.E+1/(order G.D (k.dist j):ℝ)) ∧
      (A≠0 → 2*|A|≤(G.P:ℝ)^2 → Z ≤ G.P*(G.E+24*(1+G.V)*G.P/|A|)) := correlation G.N G.b G.l G.h G.F (twist G.q) (twist_isUnit _) G.pp G.mp
    (G.kpos hk) (G.kpos hj) (G.kunn hk) (G.kunn hj) G.hn (G.full_half hk) (G.full_half hj) (G.prices hk hj).1

/-- (8), keeping the `P/|H|` charge explicit. Sup `Z` is already normalized. -/
theorem modular {M Z δ : ℝ} (dt : 0≤δ) (signal : G.Signal δ) (mass : ∑ k ∈ G.T, ‖G.coeff k‖ ≤ M)
    (zp : 0≤Z) (sup : ∀ k ∈ G.T, ‖G.coeff k‖≤Z) (S : ℕ) (sp : 0<S) :
    δ^2 ≤ ((G.P:ℝ)/G.H.card)*M*(M*(G.E+1/S)+Z*(S+(G.C*G.K+1:ℕ)*(S:ℝ)^2/G.D)) := by
  have en : 0≤G.E := by unfold E err V lip Y rate; positivity
  apply G.aggregate dt signal mass sup (fun k j => order G.D (k.dist j) ≤ S) (by positivity) zp (by positivity)
  · intro k _; exact modular_count (Rat.den_pos _) G.T (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (G.products j hj).2))
  · intro k hk j hj; apply (G.pair hk hj).1.trans; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    let s := order G.D (k.dist j); have spos : 0<s := Nat.div_gcd_pos_of_pos_left _ (Rat.den_pos _)
    split_ifs with e
    · have : 1/(s:ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr spos)).mpr (Nat.one_le_cast.mpr spos)
      change G.E+1/(s:ℝ) ≤ _; linarith [show 0≤1/(S:ℝ) by positivity]
    · change G.E+1/(s:ℝ) ≤ _; rw [add_zero]; gcongr; exact (not_le.mp e).le

/-- Independent real obstruction: the diagonal is counted *including* equal products;
away from it use discrete cancellation, never a derivative times the full period mean. -/
theorem real_bound {M Z δ J B : ℝ} (dt : 0≤δ) (signal : G.Signal δ) (mass : ∑ k ∈ G.T, ‖G.coeff k‖ ≤ M)
    (zp : 0≤Z) (sup : ∀ k ∈ G.T, ‖G.coeff k‖≤Z) (jp : 0≤J) (bp : 0<B) (res : 2*G.Y ≤ G.P)
    (far : B*(G.C:ℝ)^2*G.K ≤ G.Y*J) :
    δ^2 ≤ ((G.P:ℝ)/G.H.card)*M*(M*(G.E+24*(1+G.V)/B)+Z*(2*J+1)) := by
  have vp : 0≤G.V := by unfold V lip; positivity
  have en : 0≤G.E := by unfold E err V lip Y rate; positivity
  apply G.aggregate dt signal mass sup (fun k j => k.dist j≤⌊J⌋₊) (by positivity) zp (by positivity)
  · intro k _; calc _ ≤ ((2*⌊J⌋₊+1:ℕ):ℝ) := by exact_mod_cast close_count G.T k ⌊J⌋₊
                    _ ≤ _ := by push_cast; linarith [Nat.floor_le jp]
  · intro k hk j hj
    let A := freq G.h G.F G.m k j
    obtain ⟨upper,lower⟩ := G.prices hk hj
    have y0 : 0≤G.Y := by unfold Y rate; positivity
    have pp := (Nat.cast_pos.mpr G.pp : (0:ℝ)<G.P)
    by_cases close : k.dist j≤⌊J⌋₊
    · rw [if_pos close]; apply (G.pair hk hj).1.trans; apply mul_le_mul_of_nonneg_left _ pp.le
      have sp := Nat.div_gcd_pos_of_pos_left (k.dist j) (Rat.den_pos G.q)
      have le : 1/(order G.D (k.dist j):ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr sp)).mpr (Nat.one_le_cast.mpr sp)
      linarith [show 0≤24*(1+G.V)/B by positivity]
    · rw [if_neg close,add_zero]; have sep : J < (k.dist j:ℝ) := Nat.floor_lt jp |>.mp (not_le.mp close)
      have be : B ≤ |A|/G.P := by
        apply le_of_mul_le_mul_right _ (mul_pos (pow_pos (Nat.cast_pos.mpr G.cn) _) (Nat.cast_pos.mpr G.kp) : 0<(G.C:ℝ)^2*G.K)
        exact (by simpa only [mul_assoc] using far : B*((G.C:ℝ)^2*G.K) ≤ G.Y*J).trans ((mul_le_mul_of_nonneg_left sep.le y0).trans lower)
      have an : A≠0 := fun h => by rw [h,abs_zero,zero_div] at be; linarith
      have half : 2*|A| ≤ (G.P:ℝ)^2 := by
        have h : 2*(|A|/G.P) ≤ G.P := (mul_le_mul_of_nonneg_left upper (by norm_num)).trans res
        rw [← mul_div_assoc] at h; linarith only [(div_le_iff₀ pp).mp h]
      apply ((G.pair hk hj).2 an half).trans; apply mul_le_mul_of_nonneg_left _ pp.le; apply add_le_add le_rfl
      rw [div_le_div_iff₀ (abs_pos.mpr an) bp]; have hh := (le_div_iff₀ pp).mp be
      linear_combination (24*(1+G.V))*hh

end
end Erdos970.Research.Short127.Group
