import Submission.Corr
import Submission.Correlate
import Submission.PressScale
import Submission.RiskScale
import Submission.RoomScale
/-! Uniform marked cancellation theorem. -/
noncomputable section
namespace E821
open Finset Real Filter

lemma Moments.mono {M N : ℝ} {X Y d e : ℕ} (h : Moments M X d) (hm : M ≤ N) (hy : Y ≤ X) (he : e ≤ d) :
    Moments N Y e where
  pos := h.pos.trans hm
  harm n hn i hi := (h.harm n (hn.trans hy) i (hi.trans he)).trans hm
  sum n hn i hi := (h.sum n (hn.trans hy) i (hi.trans he)).trans (mul_le_mul_of_nonneg_left hm (by positivity))

namespace Band
private lemma corr_error {Z K N y : ℕ} {P : ℝ} (hk : 10000 ≤ K) (hz : 1 ≤ Z)
    (hp : (K:ℝ)^200000 ≤ P) (hn : N ≤ K) (hy : y ≤ 2*Z)
    (hl : 1+log ((2^N*Z:ℕ):ℝ) ≤ K) :
    (Z:ℝ)/P^40 + ((Z:ℝ)/P^38 + 10000 * (1+log ((2^N*Z:ℕ):ℝ)) * y *
      ((N:ℝ) * (4*(1/(K:ℝ)^100100)*((K:ℝ)^5)^3))) ≤ (Z:ℝ)/K^100000 := by
  have hk0 : 0 < K := by omega
  have hp0 : 0 < P := lt_of_lt_of_le (by positivity) hp
  have h2 : (2:ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  have h3 : (3:ℝ) ≤ K := by exact_mod_cast (show 3 ≤ K by omega)
  have h4 : (4:ℝ) ≤ K := by exact_mod_cast (show 4 ≤ K by omega)
  have h1 : (10000:ℝ) ≤ K := by exact_mod_cast hk
  have hn0 : 0 ≤ log ((2^N*Z:ℕ):ℝ) := log_nonneg (by exact_mod_cast (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num : 1 ≤ (2:ℕ))) hz))
  let T := (Z:ℝ)/K^100001
  refine le_trans (b:=T+(T+T)) ?_ ?_
  · have hT : 10000 * (1+log ((2^N*Z:ℕ):ℝ)) * y * ((N:ℝ) * (4*(1/(K:ℝ)^100100)*((K:ℝ)^5)^3)) ≤
        10000 * K * (2*Z:ℕ) * ((K:ℝ) * (4*(1/(K:ℝ)^100100)*((K:ℝ)^5)^3)) := by gcongr
    refine add_le_add ?_ (add_le_add ?_ (hT.trans ?_)) <;> unfold T <;> push_cast <;> grow [hp,h2,h1,h4]
  · rw [show T+(T+T) = 3*T by ring]; unfold T; grow [h3]

theorem uniform (C g : ℕ) (hg : 2 ≤ g) : ∀ᶠ l : ℕ in atTop,
    let k : ℕ := 2^l
    let X : ℕ := 2^(k^200)
    let B : ℕ := 2^(k^2)
    let Y : ℕ := 2^(k^22)
    let K := k^C
    ∀ (b : Band) (J G U : ℕ) (S : Finset ℕ),
      10000 ≤ K → k^202 ≤ K → K^200000 ≤ B → Moments (K:ℝ) (X^8) 500 →
      exp (10*b.L) ≤ K → b.L ≤ k → (∀ p ∈ b.P, 2^(k^19) ≤ p) → (∀ p ∈ b.P, p < Y) →
      2^(k^11) ≤ J → J ≤ 2^(k^13) → S ⊆ dy J → (∀ j ∈ S, j.Prime ∧ b.clean j) →
      X ≤ G^g → 8*Y^(k^8)*J*G ≤ U → b.Corr l X U K (B^20) S := by
  have ht : Tendsto (fun l : ℕ => 2^l : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨n,_,hp⟩ := press_scale (C*100100) C
  filter_upwards [hp,ht.eventually (room_scale g hg),ht.eventually risk_scale,
    ht.eventually (eventually_ge_atTop 100)] with l hpress room risk hk
  intro k X B Y K b J G U S hK hpoly hKB hM hbL hb hmin hmax hJ hJ' hS hj hG hU
  intro Z h x y hX hZ hh hhK hx hxy hy D D' A A' hd hd'
  let P := (2:ℝ)^(k^4)
  have hk : 100 ≤ k := hk
  have hk0 : 0 < k := by omega
  have hK0 : 0 < K := by omega
  have hk2 : 2 ≤ X := by unfold X; exact le_self_pow₀ (by norm_num) (by positivity)
  have hz : 2^(k^199) ≤ Z := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    refine le_trans ?_ hX
    unfold X; rw [← pow_mul, show 200 = 199+1 by rfl,pow_succ k 199]
    gcongr <;> omega
  have hz' : Z ≤ 2^(k^201) := by
    refine hZ.trans ?_
    unfold X; rw [← pow_mul, pow_succ k 200]
    gcongr <;> omega
  have hzm := lt_of_lt_of_le (by positivity) hz
  have htau : Moments ((K:ℝ)^5) (16*Z^2) 500 := by
    refine hM.mono (le_self_pow₀ hM.pos (by decide)) ?_ le_rfl
    calc
      _ ≤ 2^4*(X^2)^2 := by gcongr <;> decide
      _ ≤ X^4*(X^2)^2 := by gcongr
      _ = X^8 := by ring
  have hB : h ≤ B := hhK.trans ((Nat.pow_le_pow_right hK0 (by decide : 20000 ≤ 200000)).trans hKB)
  have hk5 : 2 ≤ (K:ℝ)^5 := by
    exact_mod_cast (show 2 ≤ K^5 from (show 2 ≤ K by omega).trans (Nat.le_pow (by decide)))
  have hKB' : (K:ℝ)^5 ≤ B := by
    exact_mod_cast ((Nat.pow_le_pow_right hK0 (by decide : 5 ≤ 200000)).trans hKB)
  have hbL' : exp (10*b.L) ≤ (k:ℝ)^C := by simpa only [K,Nat.cast_pow] using hbL
  obtain ⟨hm,hc,hs,hp'⟩ := hpress
  have ho := hp' b h Z hbL' hb hmin hmax hh hB hz
  have ok := risk b l h Z hmin hmax hh hB hz hz'
  have o := room b l (n*l) Z J G ((K:ℝ)^5) hc hmin hmax hb hz hZ hJ hJ' hG hk5 hKB' htau
  have hc' : l+n*l ≤ Fintype.card (Fin k) := by simpa
  have hN : 2^(k^25) ≤ Z := le_trans (by gcongr <;> omega) hz
  have hL : Z < 2^(k^202) := hz'.trans_lt (Nat.pow_lt_pow_right (by decide) (by gcongr <;> omega))
  have hLP : ((k^202:ℕ):ℝ) ≤ P := by
    unfold P
    exact_mod_cast hpoly.trans ((Nat.le_pow (by decide : 0 < 200000)).trans (hKB.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hk0 (by decide : 2 ≤ 4)))))
  have basis {D} {A} (ha : b.Admissible K U Z D A) : b.Basis ((K:ℝ)^5) Z J G Y (k^8) D S A := by
    refine ⟨fun d h => ⟨(ha.range d h).1,(ha.range d h).2.1,?_⟩,ha.bound,hS,hj⟩
    rw [show 8*(d*Y^(k^8))*J*G = d*(8*Y^(k^8)*J*G) by ring]
    exact (Nat.mul_le_mul_left _ hU).trans (ha.range d h).2.2
  refine (b.correlate o ok ho hm hc' hs hN hL hLP (basis hd) (basis hd') x y hx hxy hy).trans ?_
  have he : ((2^l:ℕ):ℝ)^(C*100100) = (K:ℝ)^100100 := by rw [pow_mul]; simp only [K,k,Nat.cast_pow]
  rw [he]
  have hP : (K:ℝ)^200000 ≤ P := by
    unfold P
    exact_mod_cast hKB.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hk0 (by decide : 2 ≤ 4)))
  refine corr_error hK hzm hP ((Nat.pow_le_pow_right hk0 (by decide : 25 ≤ 202)).trans hpoly) hy ?_
  have hl : log ((2^(k^25)*Z:ℕ):ℝ) ≤ log ((2^(k^25+k^201):ℕ):ℝ) := by
    rw [pow_add]; gcongr
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hl
  have ht : ((1+(k^25+k^201):ℕ):ℝ) ≤ K := by
    exact_mod_cast le_trans (b:= k^202) (by
      have ht := Nat.pow_le_pow_right hk0 (show 25 ≤ 201 by decide)
      have hh := Nat.pow_pos hk0 (n:=201)
      rw [pow_succ k 201]; nlinarith) hpoly
  rw [Nat.cast_add,Nat.cast_one] at ht
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (k^25+k^201))
    (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])]
end Band
end E821
