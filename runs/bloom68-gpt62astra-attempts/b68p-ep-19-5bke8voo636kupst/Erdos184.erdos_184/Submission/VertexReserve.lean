import Submission.VertexReserveHitting
import Submission.VertexReserveRouting

/-! # A universal vertex reserve in a cut-dense cluster

For `z = n^0.01`, the layers have depth at most `⌈9 z^12⌉`. We greedily
multicover the ordinary and predecessor neighborhoods to multiplicity `⌈z^60⌉`.
No requested pair is used to choose the reserve. -/

namespace EG.VertexReserve
open Finset Filter

private structure Bounds (n s : ℕ) (a : ℝ) (R k K h : ℕ) : Prop where
  cluster : 2 ≤ s
  pos : 0 < a
  le_one : a ≤ 1
  depth : 8 < (R:ℝ) * a^2
  room : (K:ℝ)*k ≤ (a^2/8)*s
  cover : ((s + s*s*R : ℕ) : ℝ) < Real.exp ((a^2/8)*k)
  pos_h : 0 < h
  volume : s*(R+2) ≤ h*h
  slack : h + 2*(2*h+2) < K
  length : R+2 ≤ n

private theorem absorb {z c : ℝ} (hz : 1 ≤ z) (hc : c < z) {i j : ℕ} (hij : i < j) :
    c*z^i < z^j := calc
  _ < z*z^i := mul_lt_mul_of_pos_right hc (pow_pos (zero_lt_one.trans_le hz) _)
  _ = z^(i+1) := (pow_succ' ..).symm
  _ ≤ _ := pow_le_pow_right₀ hz hij

private theorem bounds {n s : ℕ} {z : ℝ} (hz : 4096 ≤ z) (hn : (n:ℝ) = z^100)
    (hlo : z^94 ≤ (s:ℝ)) (hup : s ≤ n) : ∃ R k K h, Bounds n s (1/z^6) R k K h := by
  let a := 1/z^6
  let q := a^2/8
  let R := ⌈9*z^12⌉₊
  let k := ⌈z^16⌉₊
  let K := ⌈z^60⌉₊
  let h := ⌈z^58⌉₊
  have hz1 : 1 ≤ z := by linarith
  have hz0 : 0 < z := zero_lt_one.trans_le hz1
  have hsz : (s:ℝ) ≤ z^100 := (by exact_mod_cast hup : (s:ℝ) ≤ n).trans_eq hn
  have power (i : ℕ) : 1 ≤ z^i := one_le_pow₀ hz1
  have hi (i : ℕ) : (⌈z^i⌉₊ : ℝ) ≤ 2*z^i := by linarith only [Nat.ceil_lt_add_one (pow_nonneg hz0.le i), power i]
  have lo (i : ℕ) : z^i ≤ (⌈z^i⌉₊ : ℝ) := Nat.le_ceil _
  have apos : 0 < a := by dsimp [a]; positivity
  have aone : a ≤ 1 := (div_le_one (pow_pos hz0 _)).mpr (power 6)
  have aid : a^2*z^12 = 1 := by dsimp [a]; field_simp
  have qid : q*(8*z^12) = 1 := by dsimp [q]; linarith only [aid]
  have den : 0 < 8*z^12 := by positivity
  have scale (b : ℝ) : (q*b)*(8*z^12) = b := by linear_combination b*qid
  have rl : 9*z^12 ≤ (R:ℝ) := Nat.le_ceil _
  have ru : (R:ℝ) < 9*z^12+1 := Nat.ceil_lt_add_one (by positivity)
  have depth : 8 < (R:ℝ)*a^2 := by
    linarith only [mul_le_mul_of_nonneg_right rl (sq_nonneg a), aid]
  have Lhi : ((R+2 : ℕ):ℝ) ≤ 12*z^12 := by push_cast; linarith only [ru, power 12]
  have Lmax := Lhi.trans (absorb hz1 (by linarith : 12 < z) (by decide : 12 < 100)).le
  have rmax : (R:ℝ) ≤ z^100 := by push_cast at Lmax; linarith only [Lmax]
  have room : (K:ℝ)*k ≤ q*s := by
    apply le_of_mul_le_mul_right (a := 8*z^12) _ den
    rw [scale]
    calc
      _ ≤ ((2*z^60)*(2*z^16))*(8*z^12) := mul_le_mul_of_nonneg_right
        (mul_le_mul (hi 60) (hi 16) (by positivity) (by positivity)) den.le
      _ = 32*z^88 := by ring
      _ ≤ z^94 := (absorb hz1 (by linarith) (by decide)).le
      _ ≤ _ := hlo
  have stop : ((s + s*s*R : ℕ) : ℝ) < Real.exp (q*k) := by
    have size : (s:ℝ) + s*(s:ℝ)*R ≤ z^100 + z^100*z^100*z^100 := by gcongr
    have size' : (s:ℝ) + s*(s:ℝ)*R ≤ 2*z^300 := by
      linarith only [size, pow_le_pow_right₀ hz1 (by decide : 100 ≤ 300)]
    have expArg : 301*z < q*k := by
      apply lt_of_mul_lt_mul_right (a := 8*z^12) _ den.le
      rw [scale]
      calc
        _ = 2408*z^13 := by ring
        _ < z^16 := absorb hz1 (by linarith) (by decide)
        _ ≤ _ := lo 16
    have hzlog := Real.log_le_sub_one_of_pos hz0
    have he : z^301 < Real.exp (q*k) := Real.lt_exp_of_log_lt (by
      rw [Real.log_pow]; norm_num; linarith only [hzlog, expArg])
    push_cast
    exact size'.trans_lt ((absorb hz1 (by linarith : 2 < z) (by decide : 300 < 301)).trans he)
  have vol' : (s:ℝ)*((R+2:ℕ):ℝ) ≤ (h:ℝ)*h := calc
    _ ≤ z^100*(12*z^12) := mul_le_mul hsz Lhi (by positivity) (by positivity)
    _ = 12*z^112 := by ring
    _ ≤ z^116 := (absorb hz1 (by linarith) (by decide)).le
    _ = z^58*z^58 := by ring
    _ ≤ _ := mul_le_mul (lo _) (lo _) (by positivity) (by positivity)
  have slack : (h:ℝ) + 2*(2*h+2) < K := calc
    _ ≤ 14*z^58 := by linarith only [hi 58, power 58]
    _ < z^60 := absorb hz1 (by linarith) (by decide)
    _ ≤ _ := lo _
  have hs : (2:ℝ) ≤ s := by
    have h' : z^1 ≤ z^94 := pow_le_pow_right₀ hz1 (by decide)
    rw [pow_one] at h'; linarith only [hz, h', hlo]
  have hh : (0:ℝ) < h := (pow_pos hz0 58).trans_le (lo 58)
  refine ⟨R, k, K, h, ⟨by exact_mod_cast hs, apos, aone, depth, room, stop,
    by exact_mod_cast hh, by exact_mod_cast vol', by exact_mod_cast slack, ?_⟩⟩
  rw [← hn] at Lmax
  exact_mod_cast Lmax

end EG.VertexReserve

namespace EG
open Finset Filter VertexReserve

/-- The reserve can be selected before either the terminal pairs or their order
are known. Paths for a given request list are simple and pairwise edge-disjoint. -/
theorem vertex_reserve_proved : VertexReserveClaim := by
  have large : ∀ᶠ x : ℝ in atTop, 4096 ≤ x^(0.01:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).eventually_ge_atTop 4096
  filter_upwards [large.natCast_atTop] with n hz
  intro A E hsmall hlarge dense
  let z := (n:ℝ)^(0.01:ℝ)
  have zp (i : ℕ) : z^i = (n:ℝ)^(0.01*(i:ℝ)) := by
    rw [Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
  have z100 : (n:ℝ) = z^100 := by rw [zp]; norm_num
  have z94 : z^94 = (n:ℝ)^(0.94:ℝ) := by rw [zp]; norm_num
  have za : (n:ℝ)^(-0.06:ℝ) = 1/z^6 := by
    rw [zp, Real.rpow_neg (Nat.cast_nonneg n)]; norm_num [one_div]
  rw [za] at dense ⊢
  let a := 1/z^6
  obtain ⟨R, k, K, h, b⟩ := bounds hz z100 (z94.trans_le hlarge) hsmall
  let F := family E A (width a A) R
  have size (T : Vert) (hT : T ∈ F) : 2*(a^2/8*A.card) ≤ (T.card : ℝ) := by
    have hh := (family_data hT).2
    dsimp only [width] at hh; linarith only [hh]
  have stop : (F.card : ℝ) < Real.exp ((a^2/8)*k) :=
    (by exact_mod_cast family_card E A (width a A) R :
      (F.card:ℝ) ≤ ((A.card+A.card*A.card*R:ℕ):ℝ)).trans_lt b.cover
  have hA : A.Nonempty := card_pos.mp ((by decide : 0 < 2).trans_le b.cluster)
  obtain ⟨U, hU, hcard, hit⟩ := multiHit hA (F := F) (a^2/8) k K
    (fun _ hT => (family_data hT).1) size b.room stop
  have hq : a^2/8 ≤ a := by
    have ha : 0 < a := b.pos
    have hh := mul_le_mul_of_nonneg_left b.le_one ha.le
    change a*a ≤ a*1 at hh
    linarith only [ha, hh]
  refine ⟨U, hU, ?_, ?_⟩
  · have hh : (U.card:ℝ) ≤ (K:ℝ)*k := by exact_mod_cast hcard
    exact (hh.trans b.room).trans ((mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) A.card)).trans_eq (mul_comm ..))
  · intro t u v ht ends occ
    obtain ⟨p, paths, dis⟩ := routeMany hU (fun _ hr => layer_full dense b.pos b.le_one b.cluster hr b.depth)
      (fun _ hx => family_nb dense b.pos b.le_one b.cluster hx) hit b.pos_h b.volume b.slack u v ht ends occ
    refine ⟨p, fun i => ⟨?_, (paths i).2⟩, dis⟩
    exact {(paths i).1 with length_le := (paths i).1.length_le.trans (Nat.add_le_add_right b.length 1)}

end EG
