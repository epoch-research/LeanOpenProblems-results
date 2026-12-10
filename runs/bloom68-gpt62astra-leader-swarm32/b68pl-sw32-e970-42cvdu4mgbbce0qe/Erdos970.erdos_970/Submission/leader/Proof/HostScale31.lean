import FormalConjecturesUtil
import Submission.Proof.LargeF31

/-! # Scale selection for a one-sided structured square

Here `p,n,p',t` are the scale lower bounds on the two open arms, or an
actual frozen factor instead of its scale lower bound. All harmless
polylogarithmic factors are included in `L`. The larger, subpower
quantities `v` and `|h|/Y` are bounded only by `b`, not by `L`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


noncomputable section
namespace Erdos970.HostScale31
open Real Filter

structure Box where
  g : ℝ
  r : ℝ
  e : ℝ
  e' : ℝ
  p : ℝ
  n : ℝ
  p' : ℝ
  t : ℝ
  w : ℝ
  v : ℝ
  h : ℝ

namespace Box
variable (C : Box)
def x := C.g*C.r*C.e*C.p*C.n
def x' := C.g*C.r*C.e'*C.p'*C.t
def vol := C.g*C.r^2*C.e*C.e'*C.p*C.n*C.p'*C.t
def q₀ := C.v*C.w
def height (V:ℝ) := |V-C.h|/C.vol
lemma vol_mul : C.vol*C.g = C.x*C.x' := by unfold vol x x'; ring

/-- Natural powers make the tiny exponent budgets transparent: always set
`S=Y^(1/5000)` and `b=Y^(δ/1000)` where `δ` is the tag's lower exponent. -/
structure Paid (Y S b L:ℝ) : Prop where
  base : 64 ≤ L
  slow : L ≤ b
  scale : b^1000 ≤ S
  ambient : Y=S^5000
  gpos : 1≤C.g
  rpos : 1≤C.r
  epos : 1≤C.e
  e'pos : 1≤C.e'
  ppos : 1≤C.p
  npos : 1≤C.n
  p'pos : 1≤C.p'
  tpos : 1≤C.t
  gs : C.g≤L
  rs : C.r≤L
  major : b^1000 ≤ 2*C.p
  pcap : C.p≤S
  p'cap : C.p'≤S
  es : C.e≤b^5
  wl : C.e≤C.w
  wl' : C.e'≤C.w
  wu : C.w≤C.g*C.r^2*C.e*C.e'
  vl : 1≤C.v
  vu : C.v≤b
  num : |C.h|≤b*Y
  -- Each arm occurs in the extension slab, possibly a product of two dyads.
  xl : S^2500 ≤ 4*L*C.x
  xl' : S^2500 ≤ 4*L*C.x'
  xu' : C.x' ≤ S^2500*L

namespace Paid
variable {C:Box} {Y S b L:ℝ} (H : C.Paid Y S b L)
include H
lemma L1 : 1≤L := by linarith only [H.base]
lemma b1 : 1≤b := H.L1.trans H.slow
lemma Sle : b≤S := (le_self_pow₀ H.b1 (by decide : 1000≠0)).trans H.scale
lemma S1 : 1≤S := H.b1.trans H.Sle
lemma Ypos : 0<Y := by rw [H.ambient]; exact pow_pos (zero_lt_one.trans_le H.S1) _
lemma volpos : 0<C.vol := by
  unfold vol
  positivity [zero_lt_one.trans_le H.gpos,zero_lt_one.trans_le H.rpos,zero_lt_one.trans_le H.epos,
    zero_lt_one.trans_le H.e'pos,zero_lt_one.trans_le H.ppos,zero_lt_one.trans_le H.p'pos,
    zero_lt_one.trans_le H.npos,zero_lt_one.trans_le H.tpos]
lemma qpos : 0<C.q₀ := by unfold q₀; exact mul_pos (zero_lt_one.trans_le H.vl) (zero_lt_one.trans_le (H.epos.trans H.wl))
lemma eoff : C.e ≤ C.q₀ ∧ C.e' ≤ C.q₀ := by
  have hw := le_mul_of_one_le_left (zero_le_one.trans (H.epos.trans H.wl)) H.vl
  exact ⟨H.wl.trans hw,H.wl'.trans hw⟩

/-- Despite a possibly distant rational host, the DIFFERENCE of the two
unweighted endpoint heights costs a polylog, not a subpower. -/
lemma gap : Y/C.vol ≤ 16*L^3 := by
  rw [div_le_iff₀ H.volpos]
  have hS := pow_nonneg (zero_le_one.trans H.S1) 2500
  have h2 : Y ≤ 16*L^2*(C.vol*C.g) := calc
    _ = S^2500*S^2500 := by rw [←pow_add]; exact H.ambient
    _ ≤ (4*L*C.x)*(4*L*C.x') := mul_le_mul H.xl H.xl' hS (hS.trans H.xl)
    _ = _ := by rw [C.vol_mul]; ring
  calc
    _ ≤ _ := h2
    _ = 16*L^2*C.vol*C.g := by ring
    _ ≤ 16*L^2*C.vol*L := mul_le_mul_of_nonneg_left H.gs (by positivity [H.volpos])
    _ = _ := by ring

lemma height_compare : C.height Y ≤ C.height 0 + 16*L^3 ∧ C.height 0 ≤ C.height Y + 16*L^3 := by
  have h1 : |Y-C.h| ≤ |C.h|+Y := by simpa [abs_of_pos H.Ypos,add_comm] using abs_sub Y C.h
  have h2 : |C.h| ≤ |Y-C.h|+Y := by
    have h := abs_sub (Y-C.h) Y
    rw [show Y-C.h-Y = -C.h by ring, abs_neg, abs_of_pos H.Ypos] at h
    exact h
  have hv := H.volpos.le
  simpa [height,add_div] using (show |Y-C.h|/C.vol ≤ |C.h|/C.vol + 16*L^3 ∧ |C.h|/C.vol ≤ |Y-C.h|/C.vol + 16*L^3 from ⟨
    (div_le_div_of_nonneg_right h1 hv).trans (by rw [add_div]; linarith only [H.gap]),
    (div_le_div_of_nonneg_right h2 hv).trans (by rw [add_div]; linarith only [H.gap])⟩)

/-- Endpoint mode height is subpower even after including every frequency up to L. -/
lemma arch {V α:ℝ} (hV:V=0 ∨ V=Y) (hαL:α≤L) : α*C.height V ≤ b^7 := by
  have hb := H.b1
  have hL := H.L1
  have h1 : C.height 0 ≤ b*(16*L^3) := calc
    _ = |C.h|/C.vol := by simp [height]
    _ ≤ (b*Y)/C.vol := div_le_div_of_nonneg_right H.num H.volpos.le
    _ = b*(Y/C.vol) := by ring
    _ ≤ _ := by gcongr; exact H.gap
  have h2 : C.height V ≤ 32*b*L^3 := by
    rcases hV with rfl|rfl
    · linarith only [h1,mul_nonneg (zero_le_one.trans hb) (pow_nonneg (zero_le_one.trans hL) 3)]
    · linarith only [H.height_compare.1,h1,mul_nonneg (sub_nonneg.mpr hb) (pow_nonneg (zero_le_one.trans hL) 3)]
  calc
    _ ≤ L*(32*b*L^3) := mul_le_mul hαL h2 (by unfold height; positivity [H.volpos]) (zero_le_one.trans hL)
    _ ≤ b*(b*b*b^3) := by gcongr <;> linarith only [H.base,H.slow]
    _ = b^6 := by ring
    _ ≤ _ := pow_le_pow_right₀ hb (by decide)

/-- Bound on the high period divided by the two arm lengths in the tagged
bilinear, independently of the unrestricted second arm's prime structure. -/
lemma ratio : C.q₀ ≤ C.p*C.n*b^18 := by
  have hrr : C.g*C.r*C.e' ≤ C.x' := calc
    _ ≤ (C.g*C.r*C.e')*C.p' := le_mul_of_one_le_right (by positivity [H.gpos,H.rpos,H.e'pos]) H.p'pos
    _ ≤ C.x' := le_mul_of_one_le_right (by positivity [H.gpos,H.rpos,H.e'pos,H.p'pos]) H.tpos
  calc
    _ ≤ b*(C.g*C.r^2*C.e*C.e') := mul_le_mul H.vu H.wu (zero_le_one.trans (H.epos.trans H.wl)) (zero_le_one.trans H.b1)
    _ = b*C.r*C.e*(C.g*C.r*C.e') := by ring
    _ ≤ b*C.r*C.e*C.x' := mul_le_mul_of_nonneg_left hrr (by positivity [H.b1,H.rpos,H.epos])
    _ ≤ b*C.r*C.e*(S^2500*L) := mul_le_mul_of_nonneg_left H.xu' (by positivity [H.b1,H.rpos,H.epos])
    _ ≤ b*C.r*C.e*((4*L*C.x)*L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H.xl (zero_le_one.trans H.L1)) (by positivity [H.b1,H.rpos,H.epos])
    _ = (C.p*C.n)*(4*b*C.g*C.r^2*L^2*C.e^2) := by unfold x; ring
    _ ≤ (C.p*C.n)*(b*b*b*b^2*b^2*(b^5)^2) := by
      gcongr <;> first | exact H.rs.trans H.slow | exact H.gs.trans H.slow | exact H.es | exact H.slow | positivity [H.b1,H.rpos,H.epos,H.ppos,H.npos,H.L1,H.gpos] | linarith only [H.base,H.slow]
    _ = (C.p*C.n)*b^17 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.b1 (by decide)) (by positivity [H.ppos,H.npos])

private lemma long (z P n:ℝ) (hz:1 ≤ z) (hz':z ≤ S^5) (hp:1 ≤ P) (hp':P ≤ S)
    (hn:1 ≤ n) (hx:S^2500 ≤ 4*L*(C.g*C.r*z*P*n)) : S^2400 ≤ n := by
  have h4 : (4:ℝ) ≤ S := (show (4:ℝ) ≤ L by linarith only [H.base]).trans (H.slow.trans H.Sle)
  have h2 : S^2500 ≤ S^10*n := calc
    _ ≤ _ := hx
    _ ≤ S*S*(S*S*S^5*S*n) := by
      gcongr <;> first | exact H.gs.trans (H.slow.trans H.Sle) | exact H.rs.trans (H.slow.trans H.Sle) | exact H.slow.trans H.Sle | positivity [hz,hp,hn,H.gpos,H.rpos,H.L1,H.S1]
    _ = _ := by ring
  apply (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans_le H.S1) 10)).mp
  rw [← pow_add]; exact (pow_le_pow_right₀ H.S1 (by decide : 10+2400 ≤ 2500)).trans h2

lemma long_first : S^2400 ≤ C.n := H.long _ _ _ H.epos (H.es.trans (pow_le_pow_left₀ (zero_le_one.trans H.b1) H.Sle _)) H.ppos H.pcap H.npos H.xl

lemma long_second (h0:C.q₀ ≤ S^4) : S^2400 ≤ C.t :=
  H.long _ _ _ H.e'pos (H.eoff.2.trans (h0.trans (pow_le_pow_right₀ H.S1 (by decide)))) H.p'pos H.p'cap H.tpos H.xl'

/-- A single large primitive period works across all allowed modes and both
endpoints. The natural number `X` is suitable for a genuine prime-tag first arm. -/
lemma high (hlarge:S^4 < C.q₀) : ∃ X:ℕ, L ≤ X ∧ (X:ℝ)^20 ≤ C.p ∧ 2*(X:ℝ) ≤ C.n ∧
    ∀ q d:ℝ, 1 ≤ q → 1 ≤ d → d ≤ L → q*d=C.q₀ → 16*C.p^3*X < q ∧ q ≤ C.p*C.n*X ∧
      ∀ V α:ℝ, (V=0 ∨ V=Y) → α ≤ L → α*C.height V ≤ X := by
  let X := ⌈b^20⌉₊
  have hX : b^20 ≤ (X:ℝ) := Nat.le_ceil _
  have hb : 2 ≤ b := by linarith only [H.base,H.slow]
  have hb0 := zero_le_one.trans H.b1
  have hX' : (X:ℝ) ≤ b^21 := calc
    _ ≤ b^20+1 := (Nat.ceil_lt_add_one (pow_nonneg hb0 _) ).le
    _ ≤ b^20*2 := by linarith only [one_le_pow₀ (n:=20) H.b1]
    _ ≤ b^20*b := by gcongr
    _ = _ := by ring
  have h2 : 2*(X:ℝ)^20 ≤ b^1000 := calc
    _ ≤ b*(b^21)^20 := by gcongr
    _ = b^421 := by rw [← pow_mul]; ring
    _ ≤ _ := pow_le_pow_right₀ H.b1 (by decide)
  refine ⟨X,H.slow.trans ((le_self_pow₀ H.b1 (by decide : 20≠0)).trans hX),by linarith only [h2,H.major],?_,?_⟩
  · calc
      _ ≤ b*b^21 := by gcongr
      _ = b^22 := by ring
      _ ≤ S^22 := pow_le_pow_left₀ hb0 H.Sle _
      _ ≤ _ := (pow_le_pow_right₀ H.S1 (by decide : 22 ≤ 2400)).trans H.long_first
  intro q d hq hd hdL hqd
  have hcap : 16*(X:ℝ)*d ≤ S := calc
    _ ≤ b*b^21*b := by gcongr <;> linarith only [H.base,H.slow,hdL]
    _ = b^23 := by ring
    _ ≤ _ := (pow_le_pow_right₀ H.b1 (by decide : 23 ≤ 1000)).trans H.scale
  have hpos := zero_lt_one.trans_le hd
  refine ⟨(mul_lt_mul_iff_left₀ hpos).mp ?_,?_,fun V α hV hα => (H.arch hV hα).trans ((pow_le_pow_right₀ H.b1 (by decide : 7 ≤ 20)).trans hX)⟩
  · rw [hqd]
    calc
      _ = C.p^3*(16*X*d) := by ring
      _ ≤ S^3*S := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans H.ppos) H.pcap _) hcap (by positivity [hd]) (by positivity [H.S1])
      _ = S^4 := by ring
      _ < _ := hlarge
  · calc
      q ≤ q*d := le_mul_of_one_le_right (zero_le_one.trans hq) hd
      _ = _ := hqd
      _ ≤ _ := H.ratio
      _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ H.b1 (by decide : 18≤20)).trans hX) (by positivity [H.ppos,H.npos])

end Paid

/-- Both reduced period and archimedean factor hypotheses of the large
prime bilinear are uniform in the tested frequency. -/
def High (Y L:ℝ) := ∃ X:ℕ, L ≤ X ∧ (X:ℝ)^20 ≤ C.p ∧ 2*(X:ℝ) ≤ C.n ∧
    ∀ q d:ℝ, 1 ≤ q → 1 ≤ d → d ≤ L → q*d=C.q₀ → 16*C.p^3*X < q ∧ q ≤ C.p*C.n*X ∧
      ∀ V α:ℝ, (V=0 ∨ V=Y) → α ≤ L → α*C.height V ≤ X

/-- For very far archimedean endpoints, all twist powers are admissible in
`LargeF31.slab_quarter` at saving `L`. -/
def Far (Y L:ℝ) := ∀ q V α:ℝ, 1 ≤ q → q ≤ C.q₀ → (V=0 ∨ V=Y) → 1 ≤ α → α ≤ L →
  L^4 ≤ α*C.height V ∧ α*C.height V ≤ C.n ∧ q*(α*C.height V)^2 ≤ C.t

/-- Moderate period, moderate amplitude. `J` works for both endpoints and
all nonzero retained modes, in their REDUCED and therefore unit phases. -/
def Mid (Y L:ℝ) := ∃ J:ℕ, (J:ℝ) ≤ C.n ∧ 2*L ≤ C.t ∧
  ∀ q d:ℝ, 1 ≤ q → 1 ≤ d → d ≤ L → q*d=C.q₀ →
    q ≤ C.n ∧ q ≤ C.t ∧ (3*L*(J+1))^2 ≤ q ∧
    ∀ V α:ℝ, (V=0 ∨ V=Y) → α ≤ L → 2*(α*C.height V+4)*L ≤ J

/-- Direct clipped counting, without assuming either host height is small as
an external premise. In this last branch both the period and the cofactor
cutoff cost only fixed powers of the already polylogarithmic budget `L`. -/
def Direct (Y L:ℝ) := C.q₀ ≤ L^100 ∧ ∃ K:ℕ, (K:ℝ) ≤ L^108 ∧ C.q₀*((|C.h|+Y)/C.vol) ≤ K

lemma cofactor {Y v w s M N A K:ℝ} (hQ:C.q₀=v*w) (hV:C.vol=w*s*M*N)
    (hA:v*C.h=A) (hv:0<v) (hw:0<w) (hs:0<s) (hM:0<M) (hN:0<N)
    (hK:C.q₀*((|C.h|+Y)/C.vol) ≤ K) : |A|+v*Y ≤ K*(s*M*N) := by
  have he : C.q₀*((|C.h|+Y)/C.vol) = (|A|+v*Y)/(s*M*N) := by
    rw [hQ,hV,←hA,abs_mul,abs_of_pos hv]; field_simp
  rw [he] at hK; exact (div_le_iff₀ (by positivity)).mp hK

namespace Paid
variable {C:Box} {Y S b L:ℝ} (H : C.Paid Y S b L)
include H

private lemma nearboth (h0:C.height 0 ≤ L^4 ∨ C.height Y ≤ L^4) {V:ℝ} (hV:V=0 ∨ V=Y) : C.height V ≤ L^5 := by
  have a : 16*L^3 ≤ L^4 := by rw [show L^4=L*L^3 by ring]; exact mul_le_mul_of_nonneg_right (by linarith only [H.base]) (pow_nonneg (zero_le_one.trans H.L1) _)
  have b' : 2*L^4 ≤ L^5 := by rw [show L^5=L*L^4 by ring]; exact mul_le_mul_of_nonneg_right (by linarith only [H.base]) (pow_nonneg (zero_le_one.trans H.L1) _)
  have h := H.height_compare
  rcases hV with rfl|rfl <;> rcases h0 with h0 | h0 <;> linarith only [h0,h.1,h.2,a,b',pow_nonneg (zero_le_one.trans H.L1) 4]

set_option maxRecDepth 7000 in
/-- Tuple-wise numerical exit to the direct/counting or one of the three
oscillatory regimes. No independence hypothesis on the frozen tuple. -/
lemma low (hsmall : C.q₀ ≤ S^4) : S^2400 ≤ C.n ∧ S^2400 ≤ C.t ∧ (C.Far Y L ∨ C.Mid Y L ∨ C.Direct Y L) := by
    have hn := H.long_first; have ht := H.long_second hsmall
    refine ⟨hn,ht,?_⟩
    have h0S := zero_le_one.trans H.S1
    have hLb := H.slow
    have hLS := hLb.trans H.Sle
    have hS2 : 2 ≤ S := by linarith only [H.base,hLS]
    have hL0 := zero_le_one.trans H.L1
    have hwidth : S^4 ≤ S^2400 := pow_le_pow_right₀ H.S1 (by decide)
    by_cases hnear : C.height 0 ≤ L^4 ∨ C.height Y ≤ L^4
    · right
      by_cases hdirect : C.q₀ ≤ L^100
      · right
        refine ⟨hdirect,⌈L^107⌉₊,?_,?_⟩
        · calc
            _ ≤ L^107+1 := (Nat.ceil_lt_add_one (pow_nonneg hL0 _)).le
            _ ≤ L^107*2 := by linarith only [one_le_pow₀ (n:=107) H.L1]
            _ ≤ L^107*L := by gcongr; linarith only [H.base]
            _ = _ := by ring
        · apply le_trans _ (Nat.le_ceil (L^107))
          have h₁ : |C.h|/C.vol ≤ L^5 := by simpa [height] using H.nearboth hnear (Or.inl rfl)
          have h₂ : Y/C.vol ≤ L^5 := H.gap.trans (by
            calc
              _ ≤ L*L^3 := by gcongr; linarith only [H.base]
              _ = L^4 := by ring
              _ ≤ _ := pow_le_pow_right₀ H.L1 (by decide))
          rw [add_div]
          calc
            _ ≤ L^100*(L^5+L^5) := by gcongr; positivity [H.Ypos,H.volpos]
            _ = 2*L^105 := by ring
            _ ≤ L*L^105 := by gcongr; linarith only [H.base]
            _ = L^106 := by ring
            _ ≤ _ := pow_le_pow_right₀ H.L1 (by decide)
      · left
        let J := ⌈L^9⌉₊
        have hJ : L^9 ≤ (J:ℝ) := Nat.le_ceil _
        have hj1 : (J:ℝ)+1 ≤ L^10 := calc
          _ ≤ L^9+2 := by linarith only [(Nat.ceil_lt_add_one (pow_nonneg hL0 9)).le]
          _ ≤ L^9*3 := by linarith only [one_le_pow₀ (n:=9) H.L1]
          _ ≤ L^9*L := by gcongr; linarith only [H.base]
          _ = _ := by ring
        have hJN : (J:ℝ) ≤ C.n := by
          apply le_trans ((by linarith only [hj1] : (J:ℝ) ≤ L^10).trans (pow_le_pow_left₀ hL0 hLS _))
          exact (pow_le_pow_right₀ H.S1 (by decide : 10≤2400)).trans hn
        refine ⟨J,hJN,?_,?_⟩
        · calc
            _ ≤ S*S := mul_le_mul hS2 hLS hL0 h0S
            _ = S^2 := by ring
            _ ≤ _ := (pow_le_pow_right₀ H.S1 (by decide : 2≤2400)).trans ht
        intro q d hq hd hdL hqd
        have hqs : q ≤ S^4 := (le_mul_of_one_le_right (zero_le_one.trans hq) hd).trans (hqd ▸ hsmall)
        refine ⟨hqs.trans (hwidth.trans hn),hqs.trans (hwidth.trans ht),?_,?_⟩
        · apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le hd)).mp
          rw [hqd]; apply le_trans _ (le_of_not_ge hdirect)
          calc
            _ ≤ (L*L*L^10)^2*L := by gcongr; linarith only [H.base]
            _ = L^25 := by ring
            _ ≤ _ := pow_le_pow_right₀ H.L1 (by decide)
        · intro V α hV hα
          have hF : α*C.height V ≤ L^6 := calc
            _ ≤ L*L^5 := mul_le_mul hα (H.nearboth hnear hV) (by unfold height; positivity [H.volpos]) hL0
            _ = _ := by ring
          have hL6 : 4 ≤ L^6 := (by linarith only [H.base] : (4:ℝ) ≤ L).trans (le_self_pow₀ H.L1 (by decide))
          calc
            _ ≤ 4*L^6*L := mul_le_mul_of_nonneg_right (by linarith only [hF,hL6]) hL0
            _ ≤ L*L^6*L := by gcongr; linarith only [H.base]
            _ = L^8 := by ring
            _ ≤ _ := (pow_le_pow_right₀ H.L1 (by decide : 8 ≤ 9)).trans hJ
    · left
      push Not at hnear
      intro q V α hq hqQ hV hα hαL
      have hV' : L^4 ≤ C.height V := by rcases hV with rfl|rfl; exact hnear.1.le; exact hnear.2.le
      have hpos : 0 ≤ C.height V := (pow_nonneg hL0 _).trans hV'
      have hF := H.arch hV hαL
      have hbS := (pow_le_pow_right₀ H.b1 (by decide : 7≤1000)).trans H.scale
      refine ⟨hV'.trans (le_mul_of_one_le_left hpos hα),?_,?_⟩
      · exact (hF.trans hbS).trans ((le_self_pow₀ H.S1 (by decide)).trans hn)
      · calc
          _ ≤ S^4*S^2 := mul_le_mul (hqQ.trans hsmall) (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hα) hpos) (hF.trans hbS) _) (sq_nonneg _) (pow_nonneg h0S _)
          _ = S^6 := by ring
          _ ≤ _ := (pow_le_pow_right₀ H.S1 (by decide : 6≤2400)).trans ht

lemma classify : C.High Y L ∨ S^2400 ≤ C.n ∧ S^2400 ≤ C.t ∧ (C.Far Y L ∨ C.Mid Y L ∨ C.Direct Y L) := by
  by_cases h : C.q₀≤S^4
  · exact Or.inr (H.low h)
  · exact Or.inl (H.high (lt_of_not_ge h))

end Paid

/-- Bounds expressed on the original `Y` scale.  The four-step lower
multiplicative slack accounts for dyadicizing both the tag and the remainder.
In a branch freezing a factor exactly, the weaker four-step slack is valid too. -/
structure Input (Y L δ : ℝ) : Prop where
  base : 64 ≤ L
  gpos : 1≤C.g
  rpos : 1≤C.r
  epos : 1≤C.e
  e'pos : 1≤C.e'
  ppos : 1≤C.p
  npos : 1≤C.n
  p'pos : 1≤C.p'
  tpos : 1≤C.t
  gs : C.g≤L
  rs : C.r≤L
  major : Y^δ ≤ 2*C.p
  pcap : C.p≤Y^(1/5000:ℝ)
  p'cap : C.p'≤Y^(1/5000:ℝ)
  es : C.e≤Y^(δ/200)
  wl : C.e≤C.w
  wl' : C.e'≤C.w
  wu : C.w≤C.g*C.r^2*C.e*C.e'
  vl : 1≤C.v
  vu : C.v≤Y^(δ/1000)
  num : |C.h|≤Y^(1+δ/1000)
  xl : √Y ≤ 4*L*C.x
  xl' : √Y ≤ 4*L*C.x'
  xu' : C.x' ≤ √Y*L

lemma Input.pay {C:Box} {Y L δ:ℝ} (I:C.Input Y L δ) (h1:1≤Y) (ht:δ ≤ 1/5000) (hs:L ≤ Y^(δ/1000)) :
    C.Paid Y (Y^(1/5000:ℝ)) (Y^(δ/1000)) L := by
  have h0 := zero_le_one.trans h1
  have hb : (Y^(δ/1000))^1000=Y^δ := by rw [←Real.rpow_mul_natCast h0]; congr 1; ring
  have hS : (Y^(1/5000:ℝ))^2500=√Y := by rw [←Real.rpow_mul_natCast h0,Real.sqrt_eq_rpow]; norm_num
  refine ⟨I.base,hs,by rw [hb]; exact Real.rpow_le_rpow_of_exponent_le h1 ht,?_, I.gpos,I.rpos,I.epos,I.e'pos,I.ppos,I.npos,I.p'pos,I.tpos,I.gs,I.rs,by simpa only [hb] using I.major, I.pcap,I.p'cap,?_,I.wl,I.wl',I.wu,I.vl,I.vu,?_,by simpa only [hS] using I.xl,by simpa only [hS] using I.xl',by simpa only [hS] using I.xu'⟩
  · rw [←Real.rpow_mul_natCast h0]; norm_num
  · rw [←Real.rpow_mul_natCast h0]; convert I.es using 1; first | rfl | (congr 1; ring)
  · simpa only [Real.rpow_add (zero_lt_one.trans_le h1), Real.rpow_one, mul_comm Y] using I.num

/-- The period split may be made BEFORE freezing/partitioning different arms:
the two implications are provided separately, uniformly for every frozen box. -/
lemma eventually_branches (A δ:ℝ) (hδ:0<δ) (ht:δ≤1/5000) :
    ∀ᶠ Y:ℝ in atTop, ∀ (L:ℝ) (C:Box), L ≤ (Real.log Y)^A → C.Input Y L δ →
    (Y^(1/1250:ℝ) < C.q₀ → C.High Y L) ∧
    (C.q₀ ≤ Y^(1/1250:ℝ) → Y^(12/25:ℝ) ≤ C.n ∧ Y^(12/25:ℝ) ≤ C.t ∧ (C.Far Y L ∨ C.Mid Y L ∨ C.Direct Y L)) := by
  have H := (isLittleO_log_rpow_rpow_atTop A (show 0<δ/1000 by positivity)).bound (one_pos : (0:ℝ)<1)
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with Y hy hY
  intro L C hL I
  have h0 := zero_le_one.trans hY
  have hb : (Real.log Y)^A ≤ Y^(δ/1000) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hY) _), abs_of_nonneg (Real.rpow_nonneg h0 _),one_mul] using hy
  have H := I.pay hY ht (hL.trans hb)
  have h4 : (Y^(1/5000:ℝ))^4 = Y^(1/1250:ℝ) := by rw [←Real.rpow_mul_natCast h0]; norm_num
  have hn : (Y^(1/5000:ℝ))^2400 = Y^(12/25:ℝ) := by rw [←Real.rpow_mul_natCast h0]; norm_num
  exact ⟨fun h => H.high (h4 ▸ h),fun h => by simpa only [hn] using H.low (h4 ▸ h)⟩

end Box
end Erdos970.HostScale31
