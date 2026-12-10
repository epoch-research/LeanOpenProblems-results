import Submission.E773.RawPrune6
import Submission.E773.RawMoments6
import Submission.E773.RawDetect6
import Submission.E773.RawLow6

/-! Independent application of the abstract envelope using all three analytic helpers.
`K^6 ≤ l` suffices here: use the `low_of_le` variant of the restricted estimate. -/
namespace E773.PruneConsumer
open Finset Raw6 RawPrune6
noncomputable section
variable {l K : ℕ} (B : PrimeBand l) (hK : Budget l K) (he : B.enough K) (hl : K^6 ≤ l)
local notation "N" => bigN l
local notation "J" => (K^30 : ℕ)
local notation "L" => (K:ℝ)^100
local notation "τ" => (1 / (K:ℝ)^100000)
variable {s : Bool} {F G x y : RF}
variable (hF : supp (pos (bigN l)) F) (hG : supp (pos (bigN l)) G) (hx : supp (Reflect19.win (bigN l) s) x)
  (hy : supp (Reflect19.win (bigN l) s) y) (eF : l2sq (bigN l) F ≤ 1) (eG : l2sq (bigN l) G ≤ 1)
  (bx : ∀ n, |x n| ≤ 1) (by' : ∀ n, |y n| ≤ 1)
  (hbig : 1/(K:ℝ) < avg B.angles fun a => |form (bigN l) a F G x y|)
include hK he hl hF hG hx hy eF eG bx by' hbig

/-- All the envelope inputs are consequences of actual physical/spectral estimates. -/
theorem inputs : Envelope B J L τ (Reflect19.onPos s x) (Reflect19.onPos s y) F := by
  have hk : 2 ≤ K := hK.1
  have hkR : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < K := by omega
  have hR : 0 < (K:ℝ) := by exact_mod_cast hp
  have h1 : 1 ≤ (K:ℝ) := by linarith
  have hKl := (Nat.le_self_pow (by decide : 6 ≠ 0) K).trans hl
  have hshort : K < short l := hKl.trans_lt (by
    simpa only [short, pow_one] using Nat.pow_lt_pow_right (hk.trans hKl) (by decide : 1<2))
  let M := RawMoments6.canonical B hK he hshort (pow_pos hp 30)
  have cost {c : ℝ} {a b : ℕ} (hc : c ≤ (2:ℝ)^a) (hab : a+b ≤ 100) : c*(K:ℝ)^b ≤ L := calc
    _ ≤ (K:ℝ)^a*(K:ℝ)^b := mul_le_mul_of_nonneg_right (hc.trans (pow_le_pow_left₀ (by norm_num) hkR _)) (by positivity)
    _ = _ := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 hab
  have hgrid : 9*(J:ℝ) ≤ L := by
    simp only [Nat.cast_pow]
    exact cost (a:=4) (by norm_num) (by decide)
  have hfour : 243*(J:ℝ)^2 ≤ L := by
    simp only [Nat.cast_pow, ← pow_mul]
    exact cost (a:=8) (by norm_num) (by decide)
  have hfree : 36*(J:ℝ)*(K:ℝ)^4 ≤ L := by
    simp only [Nat.cast_pow, mul_assoc, ← pow_add]
    exact cost (a:=6) (by norm_num) (by decide)
  have hsmall : (1/(K:ℝ)^300)^24 ≤ 1/L^24 := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ h1 (by decide : 100 ≤ 300)) 24)
  have boundedSlot {z : RF} {c m} (hs : supp (pos N) z) (hb : ∀ n, |z n| ≤ 1)
      (slot : (c = D ∧ m = mD) ∨ (c = U ∧ m = mU)) (H : RawMoments6.BoundedMoments B J z c m) :
      Bounded B J L τ z c m :=
    ⟨fun r hr => (H.grid r hr).trans hgrid, H.fourth.trans hfour,
      (RawLow6.low_of_le B hK he hKl slot hs hb).trans hsmall,
      fun r _ t => (M.unit hs (M.bounded_l2 hs hb) (c r.1*r.2) t).2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (M.freeV hF eF).trans hfree, fun r _ t => (M.unit hF eF (V r.1*r.2) t).2⟩
  · intro r hr
    let A := M.geometry r hr
    exact ⟨A.d_pos,A.natural.pos_u,A.natural.pos_v,A.natural.du,A.natural.dv,A.natural.uv⟩
  · intro r hr
    exact ⟨(M.weights r hr).1, (M.weights r hr).2.trans (div_le_div_of_nonneg_right
      (cost (a:=2) (by norm_num) (by decide)) (Nat.cast_nonneg _))⟩
  · refine M.total_weight.trans ?_
    simpa using cost (b:=0) (a:=2) (c:=3) (by norm_num) (by decide)
  · exact (one_div_le_one_div_of_le (by positivity) (cost (a:=1) (c:=2) (b:=2) (by norm_num) (by decide))).trans
      (RawDetect6.first B hK he hl hF hG hx hy eF eG bx by' hbig)
  · have hs := Reflect19.supp_onPos hx
    have hb := Reflect19.bounded_onPos s bx
    exact boundedSlot hs hb (Or.inl ⟨rfl,rfl⟩) (M.boundedD hs hb)
  · have hs := Reflect19.supp_onPos hy
    have hb := Reflect19.bounded_onPos s by'
    exact boundedSlot hs hb (Or.inr ⟨rfl,rfl⟩) (M.boundedU hs hb)

/-- End-to-end unsigned raw hits, including one common phase and the polynomial density.
No free-sequence pointwise bound, moment estimate, or rich-set premise is assumed. -/
theorem actual : ∃ S ⊆ live B J, (N:ℝ) * (1/(K:ℝ)^400403) ≤ S.card ∧
    ∀ r ∈ S, rich N (Reflect19.onPos s x) (Reflect19.onPos s y) F (1/(K:ℝ)^400403) r := by
  have E := inputs B hK he hl hF hG hx hy eF eG bx by' hbig
  have hN := (B.trim19_hypotheses hK.1 he hl).1
  have h2 : (2:ℝ) ≤ K := by exact_mod_cast hK.1
  have h1 : 1 ≤ (K:ℝ) := by linarith
  have hp : 0 < (K:ℝ) := by linarith
  have hL : 4 ≤ L := (by norm_num : (4:ℝ) ≤ 2^2).trans ((pow_le_pow_left₀ (by norm_num) h2 2).trans
    (pow_le_pow_right₀ h1 (by decide : 2 ≤ 100)))
  apply exists_rich_le B hN hL (by positivity) ((div_le_one (by positivity)).mpr (one_le_pow₀ h1)) E
  exact inv_pow_le_zeta h2 100 100000
end
end E773.PruneConsumer
#print axioms E773.PruneConsumer.inputs
#print axioms E773.PruneConsumer.actual
