import Submission.CubeSelect773
import Submission.DenseReturn773

/-! # Unaliasing two simultaneous narrow phase packets

The two packet moduli can both grow. After finding a short denominator for
the difference of packet slopes, the equation between their integer branches
is *exact*. Bézout is therefore applied to integers, never to an error term.
The resulting tube width is the original packet width divided by a modulus.
-/
namespace Erdos773.PacketCRT
open Finset DenseReturn

private theorem combine_relations {z x A B W : ℝ} {d e u t : ℕ} {a b : ℤ}
    (hcancel : t*d = u*e) (ha : |(d:ℝ)*z - x*A - a| ≤ W)
    (hb : |(e:ℝ)*z - x*B - b| ≤ W) :
    |((t:ℝ)*A - u*B)*x + ((t:ℤ)*a - (u:ℤ)*b : ℤ)| ≤ ((t:ℝ)+u)*W := by
  have hc : (t:ℝ)*d = u*e := by exact_mod_cast hcancel
  have heq : ((t:ℝ)*A - u*B)*x + ((t:ℤ)*a - (u:ℤ)*b : ℤ) =
      (u:ℝ)*((e:ℝ)*z-x*B-b) - (t:ℝ)*((d:ℝ)*z-x*A-a) := by
    push_cast
    linear_combination z*hc
  rw [heq]
  calc
    _ ≤ |(u:ℝ)*((e:ℝ)*z-x*B-b)| + |(t:ℝ)*((d:ℝ)*z-x*A-a)| := abs_sub _ _
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)]
      linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) t),
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) u)]

private theorem exact_branch {n k h : ℤ} {s N K : ℕ} {β E : ℝ}
    (hN : 0<N) (hbox : |h| ≤ 4*(N:ℤ)) (hs : s≤16*K) (hK : 0<K)
    (hE : 0 ≤ E) (hsmall : E ≤ 1 / (1024*(K:ℝ)^2))
    (hk : |(s:ℝ)*β-k| ≤ 144*(K:ℝ)^2*E/N) (hr : |β*(h:ℝ)+n| ≤ E) :
    k*h+(s:ℤ)*n = 0 := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hh' : |(h:ℝ)| ≤ 4*N := by exact_mod_cast hbox
  have hs' : (s:ℝ) ≤ 16*K := by exact_mod_cast hs
  have e' : E*(1024*(K:ℝ)^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hsmall
  have hkp : (K:ℝ) ≤ (K:ℝ)^2 := by nlinarith only [hK', sq_nonneg ((K:ℝ)-1)]
  have hn : |((k*h+(s:ℤ)*n : ℤ):ℝ)| < 1 := calc
    _ = |(s:ℝ)*(β*h+n) - ((s:ℝ)*β-k)*h| := by congr 1; push_cast; ring
    _ ≤ |(s:ℝ)*(β*h+n)| + |((s:ℝ)*β-k)*h| := abs_sub _ _
    _ ≤ (16*(K:ℝ))*E + (144*(K:ℝ)^2*E/N)*(4*N) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg s)]
      exact add_le_add (mul_le_mul hs' hr (abs_nonneg _) (by positivity))
        (mul_le_mul hk hh' (abs_nonneg _) (by positivity))
    _ = 16*(K:ℝ)*E + 576*(K:ℝ)^2*E := by field_simp; ring
    _ < 1 := by nlinarith only [e', mul_le_mul_of_nonneg_right hkp hE,
        mul_nonneg (sq_nonneg (K:ℝ)) hE]
  rw [← Int.cast_abs] at hn
  have : |k*h+(s:ℤ)*n| < 1 := by exact_mod_cast hn
  have := abs_lt.mp this
  omega

private theorem branch_factor {k h s a b t u T I : ℤ} (hB : 1=t*T+u*I)
    (he : k*h+s*(t*a-u*b)=0) :
    s*a + T*k*h = u*(I*s*a+T*s*b) := by
  linear_combination s*a*hB + T*he

private theorem move_to_branch {s d g u : ℕ} {a j h T k : ℤ} {A z W : ℝ}
    (hs : 0<s) (hd : 0<d) (hg : 0<g) (hdu : u*g=d)
    (hx : (s:ℤ)*a+T*k*h=(u:ℤ)*j) (hæ : |(d:ℝ)*z-(h:ℝ)*A-a| ≤ W) :
    |z - (h:ℝ)*(A/d - (T:ℝ)*k/((s:ℝ)*d)) - (j:ℝ)/((s:ℝ)*g)| ≤ W/d := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hg' : (g:ℝ) ≠ 0 := by positivity
  have hs' : (s:ℝ) ≠ 0 := by positivity
  have hue : (u:ℝ)*g = d := by exact_mod_cast hdu
  have hx' : (s:ℝ)*a+(T:ℝ)*k*h=(u:ℝ)*j := by exact_mod_cast hx
  have he : z-(h:ℝ)*(A/d-(T:ℝ)*k/((s:ℝ)*d))-(j:ℝ)/((s:ℝ)*g) =
      ((d:ℝ)*z-(h:ℝ)*A-a)/d := by
    field_simp
    linear_combination (g:ℝ)*hx' + (j:ℝ)*hue
  rw [he,abs_div,abs_of_pos hd']
  exact div_le_div_of_nonneg_right hæ hd'.le

/-- Generic simultaneous real-lift version. No approximate data at separate
points are combined. `a` and `b` below come from the same selected lift `z h`.
The width condition controls the intermediate integer equation, not the width
of the final individual branches. -/
theorem two_real {S : Finset ℤ} {N K d e : ℕ} {z : ℤ → ℝ} {A B W : ℝ}
    (hK : 0<K) (hN : 256*K ≤ N) (hd : 0<d) (hW : 0 ≤ W)
    (hroom : ((d:ℝ)+e)*W ≤ 1 / (1024*(K:ℝ)^2))
    (hbox : ∀ h∈S, |h| ≤ 4*(N:ℤ)) (hcard : N ≤ K*S.card)
    (ha : ∀ h∈S, NearInt ((d:ℝ)*z h - (h:ℝ)*A) W)
    (hb : ∀ h∈S, NearInt ((e:ℝ)*z h - (h:ℝ)*B) W) :
    ∃ α b : ℝ, ∃ S' ⊆ S, N ≤ (16*K^2*Nat.gcd d e)*S'.card ∧
      ∀ h∈S', NearInt (z h - (h:ℝ)*α - b) (W/d) := by
  classical
  let g := Nat.gcd d e
  let u := d/g
  let t := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hu : u*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have ht : t*g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have hcancel : t*d=u*e := by calc
    t*d=t*(u*g) := congrArg (t*·) hu.symm
    _=u*(t*g) := by ring
    _=u*e := congrArg (u*·) ht
  have hcop : u.Coprime t := Nat.coprime_div_gcd_div_gcd hg
  let I := Nat.gcdA u t
  let T := Nat.gcdB u t
  have hbez : (1:ℤ)=(t:ℤ)*T+(u:ℤ)*I := by
    dsimp only [T,I]; rw [add_comm,← Nat.gcd_eq_gcd_ab,hcop.gcd_eq_one]; norm_num
  have hN0 : 0<N := by omega
  choose! a hqa using ha
  choose! b hqb using hb
  let β : ℝ := (t:ℝ)*A-u*B
  let E : ℝ := ((t:ℝ)+u)*W
  have hE : 0 ≤ E := by positivity
  have hroom' : E ≤ 1 / (1024*(K:ℝ)^2) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hW) hroom
    dsimp only [t,u]; exact_mod_cast (show e/g+d/g≤d+e by linarith only [Nat.div_le_self e g,Nat.div_le_self d g])
  let bsh := fun h => (t:ℤ)*a h - (u:ℤ)*b h
  have hr (h) (hh : h∈S) : |β*(h:ℝ)+(bsh h:ℝ)| ≤ E :=
    combine_relations hcancel (hqa h hh) (hqb h hh)
  have hr' (h) (hh : h∈S) : NearInt (β*(h:ℝ)+0) E := by
    refine ⟨-(bsh h),?_⟩
    simpa using hr h hh
  obtain ⟨s,hs0,hs,k,hk⟩ := dense_return_packet hK hN hbox hcard hroom' hr'
  let j := fun h => I*(s:ℤ)*a h+T*(s:ℤ)*b h
  have hj h (hh : h ∈ S) : (s:ℤ)*a h+T*k*h=(u:ℤ)*j h :=
    branch_factor hbez (exact_branch hN0 (hbox h hh) hs hK hE hroom' hk (hr h hh))
  let α := A/d - (T:ℝ)*k/((s:ℝ)*d)
  have branch (h) (hh : h ∈ S) : |z h - (h:ℝ)*α-(j h:ℝ)/((s:ℝ)*g)| ≤ W/d :=
    move_to_branch hs0 hd hg hu (hj h hh) (hqa h hh)
  let q : ℤ := (s:ℤ)*g
  have hq : 0<q := by dsimp [q]; positivity
  let f := fun h => j h % q
  obtain ⟨l,_,hls⟩ := CubeSelect.dense_color (M:=N) (K:=K) (L:=s*g) S (Ico 0 q) f hN0 hcard
    (by rw [Int.card_Ico, sub_zero]; change Int.toNat ((s:ℤ)*g) ≤ s*g; norm_cast) (fun h _ => mem_Ico.mpr
      ⟨Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq⟩)
  refine ⟨α,l/(q:ℝ),S.filter (fun h => f h=l), filter_subset ..,?_,?_⟩
  · apply hls.trans; apply Nat.mul_le_mul_right
    calc K*(s*g)≤K*((16*K)*g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
      _=16*K^2*g := by ring
  · intro h hh
    obtain ⟨hh,hL⟩ := mem_filter.mp hh
    refine ⟨j h / q,?_⟩
    have heq : j h = l + q*(j h / q) := by rw [← hL]; exact (Int.emod_add_mul_ediv (j h) q).symm
    have jeq : (j h:ℝ) = (l:ℝ)+(q:ℝ)*(j h/q:ℤ) := by exact_mod_cast heq
    have q' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
    have eq' : z h - (h:ℝ)*α - (l:ℝ)/(q:ℝ) - (j h/q:ℤ) = z h - (h:ℝ)*α - (j h:ℝ)/(q:ℝ) := by
      rw [jeq]; field_simp; ring
    rw [eq']; have eq : (q:ℝ)=(s:ℝ)*g := by dsimp [q]; push_cast; rfl
    rw [eq]; exact branch h hh

private theorem mul_bound {N K M d e : ℕ} (hK : 0<K) (hN : 0<N)
    (hroom : 1000000*K^8*M^4 ≤ N) (hd : d≤K*M^2) (he : e≤K*M^2) :
    ((d:ℝ)+e)*((K:ℝ)*M^2/N) ≤ 1/(1024*(K:ℝ)^2) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  rw [le_div_iff₀ (by positivity),mul_div,mul_comm_div,mul_div_assoc',div_le_one hN']
  have h : (K:ℝ)^(4:ℕ) ≤ (K:ℝ)^8 := pow_le_pow_right₀ (by exact_mod_cast hK) (by decide)
  have h' : (d:ℝ)+e ≤ 2*((K:ℝ)*M^2) := by exact_mod_cast (show d+e≤2*(K*M^2) by omega)
  calc
    _ ≤ 2*((K:ℝ)*M^2)*((K:ℝ)*M^2)*(1024*(K:ℝ)^2) := by gcongr
    _ = 2048*(K:ℝ)^4*M^4 := by ring
    _ ≤ 1000000*(K:ℝ)^8*M^4 := by gcongr; norm_num
    _ ≤ N := by exact_mod_cast hroom

private noncomputable def liftR (x : UnitAddCircle) : ℝ := (AddCircle.eq_coe_Ico x).choose

private theorem coe_lift (x : UnitAddCircle) : (liftR x : UnitAddCircle) = x :=
  (AddCircle.eq_coe_Ico x).choose_spec.2

private theorem coe_nat_mul (d : ℕ) (r : ℝ) : (((d:ℝ)*r : ℝ):UnitAddCircle) = d • (r:UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul]; congr 1; simp

private theorem coe_int_mul (d : ℤ) (r : ℝ) : (((d:ℝ)*r : ℝ):UnitAddCircle) = d • (r:UnitAddCircle) := by
  rw [← AddCircle.coe_zsmul]; congr 1; simp

/-- Literal packet unaliasing for two natural moduli of size `M²` up to `K`,
with common phase `z h` at each actual lag. Exponents in the room condition
are inessential. The returned intercept need not be zero. -/
theorem two_packet {N K M d e : ℕ} {S : Finset ℤ} {z : ℤ → UnitAddCircle}
    {v₁ v₂ : UnitAddCircle}
    (hK : 0<K) (hM : 0<M) (hN : 256*K ≤ N) (hroom : 1000000*K^8*M^4 ≤ N)
    (hd : M^2 ≤ K*d) (_he : M^2 ≤ K*e) (hdl : d≤K*M^2) (hel : e≤K*M^2)
    (hdg : d.gcd e ≤ K) (hbox : ∀ h∈S, |h| ≤ 4*(N:ℤ)) (hcard : N ≤ K*S.card)
    (ha : ∀ h∈S, ‖d • z h - h • v₁‖ ≤ (K:ℝ)*M^2/N)
    (hb : ∀ h∈S, ‖e • z h - h • v₂‖ ≤ (K:ℝ)*M^2/N) :
    ∃ α b : ℝ, ∃ S' ⊆ S, N ≤ (16*K^3)*S'.card ∧
      ∀ h∈S', ‖z h - h • (α:UnitAddCircle) - (b:UnitAddCircle)‖ ≤ (K:ℝ)^2/N := by
  have hd0 : 0<d := Nat.pos_of_mul_pos_left ((pow_pos hM 2).trans_le hd)
  have hN0 : 0<N := by omega
  let W := (K:ℝ)*M^2/N
  have hroom' := mul_bound hK hN0 hroom hdl hel
  have h' {l : ℕ} {v : UnitAddCircle} {h : ℤ} (h' : ‖l • z h - h • v‖ ≤ W) :
      NearInt ((l:ℝ)*liftR (z h) - (h:ℝ)*liftR v) W := by
    apply nearInt_iff_norm.mpr
    simpa only [AddCircle.coe_sub,coe_nat_mul,coe_int_mul,coe_lift] using h'
  obtain ⟨α,b,S',hS',hcard',htube⟩ := two_real hK hN hd0 (show 0 ≤ W by positivity) hroom' hbox hcard
    (fun h hh => h' (ha h hh)) (fun h hh => h' (hb h hh))
  refine ⟨α,b,S',hS',hcard'.trans ?_,?_⟩
  · apply Nat.mul_le_mul_right; calc
      16*K^2*d.gcd e ≤ 16*K^2*K := Nat.mul_le_mul_left _ hdg
      _ = 16*K^3 := by ring
  · intro h hh
    have h := nearInt_iff_norm.mp (htube h hh)
    simp only [AddCircle.coe_sub,coe_int_mul,coe_lift] at h
    apply h.trans
    have hd' : (0:ℝ)<d := by exact_mod_cast hd0
    have hr : (M:ℝ)^2 ≤ (K:ℝ)*d := by exact_mod_cast hd
    dsimp only [W]
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ hd').mpr
    calc
      _ ≤ (K:ℝ)*(K*d) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring

end Erdos773.PacketCRT
