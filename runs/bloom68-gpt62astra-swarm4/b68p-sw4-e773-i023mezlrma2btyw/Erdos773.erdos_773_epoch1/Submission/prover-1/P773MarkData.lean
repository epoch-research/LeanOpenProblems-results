import Submission.P773NativeRigidity
import Submission.P773PairSymbol

/-!
# Finite marked data for native pairs

`HasSplit` concerns one tensor atom; `HasPiece` for a carrier comparison is
independent of both splits. A common period is chosen only for that comparison.
The denominators of already selected symbols are never changed by a panel lemma.
-/
namespace P773MarkData
open Finset P773Kernel P773Osc1D P773NativeRigidity P773PairSymbol
noncomputable section

/-- A positive, locally bounded denominator and a slow error at scale `M`. -/
def HasPiece (K M x : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ K ∧ Nonempty (Piece d M K x)

/-- One marked tensor atom; no information about its main carrier is required. -/
def HasSplit (K : ℝ) (N : ℕ) (t h u k : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ K ∧ Nonempty (Split d N K t h u k)

/-- Relax only the slow bound. In contrast to `Piece.widen`, this keeps both
numerator and denominator, and needs no divisibility hypothesis. -/
def pieceMono {d : ℕ} {A K M x : ℝ} (p : Piece d M A x) (hAK : A ≤ K) : Piece d M K x :=
  ⟨p.a, p.bound.trans hAK⟩

def splitMono {d N : ℕ} {A K t h u k : ℝ} (s : Split d N A t h u k) (hAK : A ≤ K) :
    Split d N K t h u k := ⟨pieceMono s.quad hAK, pieceMono s.linRe hAK, pieceMono s.linIm hAK⟩

lemma HasPiece.mono {K L M x : ℝ} (h : HasPiece K M x) (hKL : K ≤ L) : HasPiece L M x := by
  obtain ⟨d,hd,hb,⟨p⟩⟩ := h
  exact ⟨d,hd,hb.trans hKL,⟨pieceMono p hKL⟩⟩

lemma HasSplit.mono {K L t h u k : ℝ} {N : ℕ} (s : HasSplit K N t h u k) (hKL : K ≤ L) :
    HasSplit L N t h u k := by
  obtain ⟨d,hd,hb,⟨v⟩⟩ := s
  exact ⟨d,hd,hb.trans hKL,⟨splitMono v hKL⟩⟩

/-! ## The period and cost of a single major comparison -/

/-- The f109 local period is bounded even when all three denominators were
chosen independently, with different upper bounds. -/
lemma period_le_product {a b c : ℕ} {A B E : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (haA : (a:ℝ) ≤ A) (hbB : (b:ℝ) ≤ B) (hcE : (c:ℝ) ≤ E) :
    (period a b c : ℝ) ≤ A*B*E := by
  have hA := (Nat.cast_nonneg (α := ℝ) a).trans haA
  have hB := (Nat.cast_nonneg (α := ℝ) b).trans hbB
  calc
    _ ≤ ((a*b*c:ℕ):ℝ) := by exact_mod_cast (period_data ha hb hc).2.2.2.2
    _ = (a:ℝ)*b*c := by push_cast; rfl
    _ ≤ A*B*E := by gcongr

lemma period_le_cube {a b c : ℕ} {K : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (haK : (a:ℝ) ≤ K) (hbK : (b:ℝ) ≤ K) (hcK : (c:ℝ) ≤ K) :
    (period a b c : ℝ) ≤ K^3 := by
  convert period_le_product ha hb hc haK hbK hcK using 1; ring

lemma cost_le {A B E K : ℝ} (hA : A ≤ K) (hB : B ≤ K) (hE : E ≤ K) : cost A B E ≤ 128*K := by
  unfold cost; linarith

/-- Direct arithmetic input for a comparison using the **chosen** row and
column denominators `r,s`. No choices from another entry are involved. -/
theorem panel_data_of_hasPiece {r s : ℕ} {K M x : ℝ} (h : HasPiece K M x)
    (hr : 0 < r) (hs : 0 < s) (hrK : (r:ℝ) ≤ K) (hsK : (s:ℝ) ≤ K) :
    ∃ c D : ℕ, 0 < c ∧ (c:ℝ) ≤ K ∧ Nonempty (Piece c M K x) ∧
      r ∣ D ∧ s ∣ D ∧ c ∣ D ∧ 0 < D ∧ (D:ℝ) ≤ K^3 := by
  obtain ⟨c,hc,hcK,C⟩ := h
  obtain ⟨hD,hr',hs',hc',_⟩ := period_data hr hs hc
  exact ⟨c,period r s c,hc,hcK,C,hr',hs',hc',hD,period_le_cube hr hs hc hrK hsK hcK⟩

/-- A single power-size hypothesis suffices for the period and mesh cost in
both panel comparisons below. -/
lemma panel_scale {K : ℝ} {P : ℕ} (hK : 2 ≤ K) (hP : K^9 ≤ (P:ℝ)) :
    K^3 < (P:ℝ) ∧ 1+128*K ≤ P := by
  constructor
  · exact (pow_lt_pow_right₀ (by linarith : 1 < K) (by decide : 3 < 9)).trans_le hP
  · have H : 256*K ≤ K^9 := by simpa only [show (2:ℝ)^8 = 256 by norm_num, pow_one] using cost_two hK 8 1
    linarith

/-- Shell-ready local data. The conclusion is also definitionally the
`Near P N r s A B x` input to `P773AtomicGram.Selection.fits_shell`:
no import of that matrix-level module is necessary. -/
theorem panel_near_of_hasPiece {r s P N : ℕ} {A B K x : ℝ}
    (C : HasPiece K ((N:ℝ)^2) x) (hr : 0 < r) (hs : 0 < s)
    (hrK : (r:ℝ) ≤ K) (hsK : (s:ℝ) ≤ K) (hA : A ≤ K) (hB : B ≤ K)
    (hsize : K^3 < (P:ℝ)) (hcost : 1+128*K ≤ P) :
    ∃ (c D : ℕ) (E : ℝ), Nonempty (Piece c ((N:ℝ)^2) E x) ∧
      r ∣ D ∧ s ∣ D ∧ c ∣ D ∧ 0 < D ∧ D < P ∧ 1+cost A B E ≤ P := by
  obtain ⟨c,D,_,_,p,hr',hs',hc',hD,hDK⟩ := panel_data_of_hasPiece C hr hs hrK hsK
  have hDP : D < P := by exact_mod_cast hDK.trans_lt hsize
  exact ⟨c,D,K,p,hr',hs',hc',hD,hDP,(add_le_add_right (cost_le hA hB le_rfl) 1).trans hcost⟩

/-- F109's shell estimate for any two *already selected* symbols and an
independently detected carrier difference. `K` bounds each individual period
and each slow bound, not a period for the entire collection. -/
theorem major_panel_of_hasPiece {r s P N : ℕ} {A B K t h u k v j w l : ℝ}
    (S : Split r N A t h u k) (T : Split s N B v j w l)
    (C : HasPiece K ((N:ℝ)^2) (t-v)) (hr : 0 < r) (hs : 0 < s)
    (hrK : (r:ℝ) ≤ K) (hsK : (s:ℝ) ≤ K) (hA : A ≤ K) (hB : B ≤ K)
    (hP : 2 ≤ P) (hN : N = P^32) (hsize : K^3 < (P:ℝ)) (hcost : 1+128*K ≤ P)
    (U : Finset G) (hU : U.Nonempty) (hu : ∀ π ∈ U, InShell P π) :
    ‖form P N U false (chirp t h) (chirp u k) (chirp v j) (chirp w l) - panelEntry S T U U‖ ≤
      1120/(P:ℝ)^29 + 25/U.card := by
  obtain ⟨c,D,E,⟨p⟩,hr',hs',hc',hD,hDP,hL⟩ := panel_near_of_hasPiece C hr hs hrK hsK hA hB hsize hcost
  exact major_panel_form_shell S T p hr' hs' hc' hD hP hN hDP hL U hU hu

/-- Scalar version of `major_panel_of_hasPiece`; the piece is for the main
carrier `t` (not `u-t`). -/
theorem major_panel_mean_of_hasPiece {d P N : ℕ} {A K t h u k : ℝ}
    (S : Split d N A t h u k) (C : HasPiece K ((N:ℝ)^2) t)
    (hd : 0 < d) (hdK : (d:ℝ) ≤ K) (hA : A ≤ K)
    (hP : 2 ≤ P) (hN : N = P^32) (hsize : K^3 < (P:ℝ)) (hcost : 1+128*K ≤ P)
    (U : Finset G) (hU : U.Nonempty) (hu : ∀ π ∈ U, InShell P π) :
    ‖panelMean S U - mu N (chirp t h)*mu N (chirp u k)‖ ≤ 1120/(P:ℝ)^29 := by
  have h₁ : 1 ≤ K := (show (1:ℝ) ≤ d by exact_mod_cast hd).trans hdK
  obtain ⟨c,D,E,⟨p⟩,hd',_,hc',hD,hDP,hL⟩ := panel_near_of_hasPiece C hd Nat.zero_lt_one hdK
    (by simpa using h₁) hA (by linarith : 0 ≤ K) hsize hcost
  exact major_panel_mean_shell S p hd' hc' hD hP hN hDP hL U hU hu

/-! ## Arithmetic of independent pieces -/

/-- Recover the three separate witnesses from a within-pair split. -/
lemma HasSplit.pieces {N : ℕ} {K t h u k : ℝ} (H : HasSplit K N t h u k) :
    HasPiece K ((N:ℝ)^2) (u-t) ∧ HasPiece K N h ∧ HasPiece K N k := by
  obtain ⟨d,hd,hdK,⟨S⟩⟩ := H
  exact ⟨⟨d,hd,hdK,⟨S.quad⟩⟩,⟨d,hd,hdK,⟨S.linRe⟩⟩,⟨d,hd,hdK,⟨S.linIm⟩⟩⟩

/-- A modular near hit gives an ordinary rational piece at the *same*
denominator. The case `M = 0` is useful for the all-`N` rigidity bridge. -/
lemma piece_of_near {d : ℕ} {K M x : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (H : ZNear ((d:ℝ)*x) (K/M)) : Nonempty (Piece d M K x) := by
  obtain ⟨m,hm⟩ := H
  rcases hM.eq_or_lt with h | h
  · subst M; exact ⟨⟨m,by simpa using hK⟩⟩
  · have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hd₀ : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    refine ⟨Piece.of_error m h ?_⟩
    rw [show x-(m:ℝ)/d = ((d:ℝ)*x-m)/d by field_simp, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
    exact (div_le_self (abs_nonneg _) hd₁).trans hm

lemma hasPiece_of_lift {K M x : ℝ} (hM : 0 ≤ M) (H : Lift K (K/M) x) : HasPiece K M x := by
  obtain ⟨d,hd,hb,hh⟩ := H
  lift d to ℕ using (by omega) with n
  simp only [Int.cast_natCast] at hb hh
  have hn : 0 < n := by omega
  exact ⟨n,hn,hb,piece_of_near hn ((Nat.cast_nonneg n).trans hb) hM hh⟩

/-- Subtract two pieces after their denominators have been made equal. -/
def pieceSub {d : ℕ} {M A B x y : ℝ} (p : Piece d M A x) (q : Piece d M B y) :
    Piece d M (A+B) (x-y) where
  a := p.a - q.a
  bound := by
    rw [Int.cast_sub]
    calc
      _ = |(x-(p.a:ℝ)/d)*M - (y-(q.a:ℝ)/d)*M| := by congr 1; ring
      _ ≤ |(x-(p.a:ℝ)/d)*M| + |(y-(q.a:ℝ)/d)*M| := abs_sub ..
      _ ≤ A+B := add_le_add p.bound q.bound

/-- For independent bounded pieces the product denominator suffices; the
slow errors only add (they are measured *before* clearing denominators). -/
lemma HasPiece.sub {K M x y : ℝ} (p : HasPiece K M x) (q : HasPiece K M y) (hK : 2 ≤ K) :
    HasPiece (K^2) M (x-y) := by
  obtain ⟨a,ha,haK,⟨u⟩⟩ := p
  obtain ⟨b,hb,hbK,⟨v⟩⟩ := q
  have hD := Nat.mul_pos ha hb
  have hK₀ : 0 ≤ K := by linarith
  have hsum : K+K ≤ K^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) hK₀]
  refine ⟨a*b,hD,?_,⟨pieceMono (pieceSub (u.widen (Nat.dvd_mul_right ..) hD)
    (v.widen (Nat.dvd_mul_left ..) hD)) hsum⟩⟩
  rw [Nat.cast_mul, sq]; gcongr

/-- Assemble a mark from independently bounded witnesses. `K` need only
cover the three slow bounds and the product of the three denominator caps. -/
theorem hasSplit_of_pieces {N : ℕ} {Q H L K t h u k : ℝ}
    (q : HasPiece Q ((N:ℝ)^2) (u-t)) (r : HasPiece H N h) (i : HasPiece L N k)
    (hq : Q ≤ K) (hr : H ≤ K) (hi : L ≤ K) (hprod : Q*H*L ≤ K) : HasSplit K N t h u k := by
  obtain ⟨a,ha,haQ,⟨p⟩⟩ := q
  obtain ⟨b,hb,hbH,⟨v⟩⟩ := r
  obtain ⟨c,hc,hcL,⟨w⟩⟩ := i
  exact ⟨period a b c,(period_data ha hb hc).1,(period_le_product ha hb hc haQ hbH hcL).trans hprod,
    ⟨Split.ofPieces (pieceMono p hq) (pieceMono v hr) (pieceMono w hi) ha hb hc⟩⟩

/-! ## Native quartet: the first two and last two slots are the two pairs -/

/-- Slot order is `(t,u,s,v)` for the quadratic and `(h,k,j,l)` for the
linear coefficients. For `u-t` subtract `quad14` from `quad24`; for `v-s`
subtract `quad14` from `quad13`. The cross carrier `t-s` is `quad13` itself.
Neither positivity of `N` nor a common denominator for the two marks is needed. -/
theorem rigid_marks_sharp {A : ℝ} {N : ℕ} {t h : Coeff} (hA : 2 ≤ A) (R : Rigid A N t h) :
    HasSplit (A^4) N t.c₁ h.c₁ t.c₂ h.c₂ ∧ HasSplit (A^4) N t.c₃ h.c₃ t.c₄ h.c₄ ∧
      HasPiece A ((N:ℝ)^2) (t.c₁-t.c₃) := by
  have q13 := hasPiece_of_lift (sq_nonneg _) R.quad13
  have q24 := hasPiece_of_lift (sq_nonneg _) R.quad24
  have q14 := hasPiece_of_lift (sq_nonneg _) R.quad14
  have q12 : HasPiece (A^2) ((N:ℝ)^2) (t.c₂-t.c₁) := by
    rw [show t.c₂-t.c₁ = (t.c₂-t.c₄)-(t.c₁-t.c₄) by ring]
    exact q24.sub q14 hA
  have q34 : HasPiece (A^2) ((N:ℝ)^2) (t.c₄-t.c₃) := by
    rw [show t.c₄-t.c₃ = (t.c₁-t.c₃)-(t.c₁-t.c₄) by ring]
    exact q13.sub q14 hA
  have lin {x : ℝ} (H : Lift A (A/N) x) := hasPiece_of_lift (Nat.cast_nonneg N) H
  have h₁ : A ≤ A^4 := by simpa only [pow_one] using pow_mono hA (by decide : 1 ≤ 4)
  have h₂ : A^2 ≤ A^4 := pow_mono hA (by decide)
  have hprod : A^2*A*A ≤ A^4 := le_of_eq (by ring)
  exact ⟨hasSplit_of_pieces q12 (lin R.lin1) (lin R.lin2) h₂ h₁ h₁ hprod,
    hasSplit_of_pieces q34 (lin R.lin3) (lin R.lin4) h₂ h₁ h₁ hprod,q13⟩

/-- Uniform budget for all three independent witnesses of a rigid quartet. -/
theorem rigid_marks {A : ℝ} {N : ℕ} {t h : Coeff} (hA : 2 ≤ A) (R : Rigid A N t h) :
    HasSplit (A^4) N t.c₁ h.c₁ t.c₂ h.c₂ ∧ HasSplit (A^4) N t.c₃ h.c₃ t.c₄ h.c₄ ∧
      HasPiece (A^4) ((N:ℝ)^2) (t.c₁-t.c₃) := by
  obtain ⟨l,r,q⟩ := rigid_marks_sharp hA R
  exact ⟨l,r,q.mono (by simpa only [pow_one] using pow_mono hA (by decide : 1 ≤ 4))⟩

theorem rigid_marks_of_ge {A : ℝ} {N c : ℕ} {t h : Coeff} (hA : 2 ≤ A) (hc : 4 ≤ c)
    (R : Rigid A N t h) :
    HasSplit (A^c) N t.c₁ h.c₁ t.c₂ h.c₂ ∧ HasSplit (A^c) N t.c₃ h.c₃ t.c₄ h.c₄ ∧
      HasPiece (A^c) ((N:ℝ)^2) (t.c₁-t.c₃) := by
  obtain ⟨l,r,q⟩ := rigid_marks hA R
  exact ⟨l.mono (pow_mono hA hc),r.mono (pow_mono hA hc),q.mono (pow_mono hA hc)⟩

/-- Unbundled interface. The source `Rigid` uses the four-field `Coeff`
structure, not `Fin 4 → ℝ`; for vectors simply take `(t,u,s,v)` and `(h,k,j,l)`
to be the components at `0,1,2,3`, in that order. -/
theorem rigid_marks_ext {N c : ℕ} {A t h u k s j v l : ℝ} (hA : 2 ≤ A) (hc : 4 ≤ c)
    (R : Rigid A N ⟨t,u,s,v⟩ ⟨h,k,j,l⟩) :
    HasSplit (A^c) N t h u k ∧ HasSplit (A^c) N s j v l ∧ HasPiece (A^c) ((N:ℝ)^2) (t-s) :=
  rigid_marks_of_ge hA hc R

/-- Exponent form for a powered input, e.g. `r = 120000000` from the native
form inverse: any `c ≥ r*4` works, independently of all four chirps. -/
theorem rigid_marks_pow {A : ℝ} {N r c : ℕ} {t h : Coeff} (hA : 2 ≤ A) (hr : 1 ≤ r)
    (hc : r*4 ≤ c) (R : Rigid (A^r) N t h) :
    HasSplit (A^c) N t.c₁ h.c₁ t.c₂ h.c₂ ∧ HasSplit (A^c) N t.c₃ h.c₃ t.c₄ h.c₄ ∧
      HasPiece (A^c) ((N:ℝ)^2) (t.c₁-t.c₃) := by
  have hAr : 2 ≤ A^r := hA.trans (by simpa only [pow_one] using pow_mono hA hr)
  have hb : (A^r)^4 ≤ A^c := by rw [← pow_mul]; exact pow_mono hA hc
  obtain ⟨l,r,q⟩ := rigid_marks hAr R
  exact ⟨l.mono hb,r.mono hb,q.mono hb⟩

/-! ## Scalar detection, at the literal kernel normalization -/

/-- The kernel uses `N`, not `2*N+1`, as its normalizing denominator. -/
lemma mu_chirp_le_three {N : ℕ} (hN : 0 < N) (t h : ℝ) : ‖mu N (chirp t h)‖ ≤ 3 := by
  have hc : ((rootI N).card:ℝ) = (N:ℝ)+1-(-(N:ℝ)) := by
    exact_mod_cast Int.card_Icc_of_le (a := -(N:ℤ)) (b := (N:ℤ)) (by omega)
  rw [mu, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hN)]
  refine (norm_sum_le ..).trans ?_
  simp only [chirp, norm_e, sum_const, nsmul_eq_mul, mul_one, hc]
  linarith [show (1:ℝ) ≤ N by exact_mod_cast hN]

/-- Single-chirp inverse, retaining the simultaneous denominator from
`quadratic_linear_inverse` and the two separate slow bounds. -/
theorem chirp_pieces_of_mu {N : ℕ} {K t h : ℝ} (hK : 2 ≤ K) (hN : 0 < N)
    (H : 1/K ≤ ‖mu N (chirp t h)‖) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ K^11 ∧ Nonempty (Piece d ((N:ℝ)^2) (K^40) t) ∧
      Nonempty (Piece d N (K^43) h) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hk : 0 < K := by linarith
  rw [mu, norm_div, Complex.norm_natCast, le_div_iff₀ hn] at H
  have hsum : (N:ℝ)/K ≤ ‖∑ x ∈ Icc (-(N:ℤ)) N, e (t*(x:ℝ)^2+h*x)‖ := by
    simpa only [rootI, chirp, one_div, div_eq_mul_inv, one_mul, mul_comm K⁻¹] using H
  have hJ (x : ℤ) (hx : x ∈ Icc (-(N:ℤ)) N) : |(x:ℝ)| ≤ (N:ℝ) := by
    rw [abs_le]; exact_mod_cast mem_Icc.mp hx
  obtain ⟨d,hd,hb,hq,hl⟩ := quadratic_linear_inverse hK hn hJ hsum
  lift d to ℕ using (by omega) with n
  simp only [Int.cast_natCast] at hb hq hl
  have hpos : 0 < n := by omega
  exact ⟨n,hpos,hb,piece_of_near hpos (by positivity) (sq_nonneg _) hq,
    piece_of_near hpos (by positivity) hn.le hl⟩

/-- Two large individual means give a split on the product of their two local
denominators. The carrier witness needs only the first denominator. -/
theorem marks_of_both_mu {N : ℕ} {K t h u k : ℝ} (hK : 2 ≤ K) (hN : 0 < N)
    (ht : 1/K ≤ ‖mu N (chirp t h)‖) (hu : 1/K ≤ ‖mu N (chirp u k)‖) :
    HasSplit (K^43) N t h u k ∧ HasPiece (K^40) ((N:ℝ)^2) t := by
  obtain ⟨a,ha,haK,⟨qt⟩,⟨lh⟩⟩ := chirp_pieces_of_mu hK hN ht
  obtain ⟨b,hb,hbK,⟨qu⟩,⟨lk⟩⟩ := chirp_pieces_of_mu hK hN hu
  have hD := Nat.mul_pos ha hb
  have haD := Nat.dvd_mul_right a b
  have hbD := Nat.dvd_mul_left b a
  have hk : 0 ≤ K := by linarith
  have hsize : ((a*b:ℕ):ℝ) ≤ K^43 := calc
    _ = (a:ℝ)*b := Nat.cast_mul ..
    _ ≤ K^11*K^11 := by gcongr
    _ = K^22 := (pow_add K 11 11).symm
    _ ≤ K^43 := pow_mono hK (by decide)
  have hslow : K^40+K^40 ≤ K^43 := calc
    _ = 2*K^40 := by ring
    _ ≤ K^41 := by simpa only [pow_one] using cost_two hK 1 40
    _ ≤ K^43 := pow_mono hK (by decide)
  exact ⟨⟨a*b,hD,hsize,⟨⟨pieceMono (pieceSub (qu.widen hbD hD) (qt.widen haD hD)) hslow,
    lh.widen haD hD,lk.widen hbD hD⟩⟩⟩,⟨a,ha,haK.trans (pow_mono hK (by decide)),⟨qt⟩⟩⟩

/-- Detection from a large *product*: each individual norm is at least
`1/(3*A) ≥ 1/A³`. No panel, shell, rigidity, or lower power bound on `N`
is needed. The split costs `A^129`; the main carrier needs only `A^120`. -/
theorem scalar_marks_sharp {N : ℕ} {A t h u k : ℝ} (hA : 2 ≤ A) (hN : 0 < N)
    (H : 1/A ≤ ‖mu N (chirp t h)*mu N (chirp u k)‖) :
    HasSplit (A^129) N t h u k ∧ HasPiece (A^120) ((N:ℝ)^2) t := by
  have ha : 0 < A := by linarith
  have hA₃ : 2 ≤ A^3 := hA.trans (by simpa only [pow_one] using pow_mono hA (by decide : 1 ≤ 3))
  have hthree : 3*A ≤ A^3 := calc
    _ ≤ A^2*A := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A-2)]) ha.le
    _ = A^3 := (pow_succ A 2).symm
  have low {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 3) (hxy : 1/A ≤ x*y) : 1/A^3 ≤ x := by
    apply (one_div_le_one_div_of_le (by positivity : 0 < 3*A) hthree).trans
    rw [mul_comm 3 A, ← div_div]
    exact (div_le_iff₀ (by norm_num)).mpr (hxy.trans (mul_le_mul_of_nonneg_left hy hx))
  rw [norm_mul] at H
  have ht := low (norm_nonneg _) (mu_chirp_le_three hN u k) H
  have hu := low (norm_nonneg _) (mu_chirp_le_three hN t h) (H.trans_eq (mul_comm ..))
  simpa only [← pow_mul] using marks_of_both_mu hA₃ hN ht hu

/-- Uniform scalar budget, matching the uniform convention of `rigid_marks`. -/
theorem scalar_marks {N : ℕ} {A t h u k : ℝ} (hA : 2 ≤ A) (hN : 0 < N)
    (H : 1/A ≤ ‖mu N (chirp t h)*mu N (chirp u k)‖) :
    HasSplit (A^129) N t h u k ∧ HasPiece (A^129) ((N:ℝ)^2) t := by
  obtain ⟨s,q⟩ := scalar_marks_sharp hA hN H
  exact ⟨s,q.mono (pow_mono hA (by decide))⟩

theorem scalar_marks_of_ge {N c : ℕ} {A t h u k : ℝ} (hA : 2 ≤ A) (hc : 129 ≤ c) (hN : 0 < N)
    (H : 1/A ≤ ‖mu N (chirp t h)*mu N (chirp u k)‖) :
    HasSplit (A^c) N t h u k ∧ HasPiece (A^c) ((N:ℝ)^2) t := by
  obtain ⟨s,q⟩ := scalar_marks hA hN H
  exact ⟨s.mono (pow_mono hA hc),q.mono (pow_mono hA hc)⟩

end
end P773MarkData
