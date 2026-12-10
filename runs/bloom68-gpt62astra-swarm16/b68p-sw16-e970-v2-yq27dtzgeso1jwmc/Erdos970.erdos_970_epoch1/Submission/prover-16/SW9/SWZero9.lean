import Submission.SW9.SWAP9PerronClient
import Submission.WeakSiegel

/-! # A weak uniform zero-free rectangle and the Siegel–Walfisz estimate -/
namespace Erdos970.SWZero
open Complex Filter Topology Set ArithmeticFunction
private noncomputable abbrev β (L : ℝ) := L^(1/1000:ℝ)
private lemma bp {L : ℝ} (hL : 0<L) (n : ℤ) : (β L)^n = L^((n:ℝ)/1000) := by
  rw [β, ←Real.rpow_intCast, ←Real.rpow_mul hL.le]
  congr 1; ring
private lemma zn (B : ℝ) (h : 1≤B) {m n : ℤ} (hmn : m≤n) : B^m ≤ B^n :=
  zpow_le_zpow_right₀ h hmn
private lemma up_half {B : ℝ} (hB : 2≤B) (e : ℤ) : B^e + B^e ≤ B^(e+1) := by
  have hp : 0 < B := by linarith
  rw [zpow_add₀ hp.ne', zpow_one, ←two_mul, mul_comm (B^e)]
  exact mul_le_mul_of_nonneg_right hB (zpow_nonneg hp.le _)
private lemma add_lower {B a b : ℝ} (hB : 2 ≤ B) {m n : ℤ} (hgap : n+1 ≤ m)
    (ha : B^m ≤ a) (hab : a ≤ b+B^n) : B^n ≤ b := by
  have hB1 : 1≤B := by linarith
  linarith [up_half hB n, zn B hB1 hgap]
private lemma square_guard {A X Y B : ℝ} (hB : 2 ≤ B) (hA : 0≤A) (hX : 0≤X)
    (hY : 0≤Y) (hp : 1≤ A^3 * X^4 * Y) (ha : A≤ B^(202:ℤ)) (hy : Y ≤ B^(12:ℤ)) :
    B^(-155:ℤ) ≤ X := by
  have hB0 : 0 < B := by linarith
  by_contra! h
  have h₁ : A^3 * X^4 * Y ≤ (B^(202:ℤ))^3 * (B^(-155:ℤ))^4 * B^(12:ℤ) := by gcongr
  have h₂ : (B^(202:ℤ))^3 * (B^(-155:ℤ))^4 * B^(12:ℤ) = B^(-2:ℤ) := by
    rw [←zpow_natCast (B^(202:ℤ)) 3, ←zpow_natCast (B^(-155:ℤ)) 4,
      ←zpow_mul, ←zpow_mul, ←zpow_add₀ hB0.ne', ←zpow_add₀ hB0.ne']; norm_num
  have h₃ := zpow_lt_zpow_right₀ (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) hB) (by decide : (-2:ℤ)<0)
  rw [zpow_zero] at h₃
  exact (not_le_of_gt h₃) (hp.trans (h₁.trans h₂.le))
private def box (a b u v : ℝ) : Set ℂ := Icc a b ×ℂ Icc u v
private lemma convex_box (a b u v : ℝ) : Convex ℝ (box a b u v) :=
  ((convex_halfSpace_re_ge a).inter (convex_halfSpace_re_le b)).inter
    ((convex_halfSpace_im_ge u).inter (convex_halfSpace_im_le v))

private theorem real_seed {C : ℝ} (hC : 0<C) : ∀ᶠ L:ℝ in atTop,
    ∀ (q:ℕ) [NeZero q], (q:ℝ)≤L^C → ∀ χ : DirichletCharacter ℂ q, χ≠1 → χ^2=1 →
      (β L)^(-2:ℤ) ≤ ‖χ.LFunction 1‖ := by
  let ε := (1/1000:ℝ)/C
  have hε : 0 < ε := by positivity
  obtain ⟨c,hc,hs⟩ := Siegel.weak_siegel_norm_div ε hε
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).eventually_ge_atTop c⁻¹,
    eventually_gt_atTop (1:ℝ)] with L hB hl
  intro q _ hq χ hχ hχ₂
  have hL : 0<L := by linarith
  have hβ := Real.rpow_pos_of_pos hL (1/1000:ℝ)
  have hqpos : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos _)
  have hp : (q:ℝ)^ε ≤ β L := calc
    _ ≤ (L^C)^ε := Real.rpow_le_rpow hqpos.le hq hε.le
    _ = _ := by rw [←Real.rpow_mul hL.le]; dsimp [β,ε]; field_simp
  have hsmall : (β L)⁻¹ ≤ c := (inv_anti₀ (inv_pos.mpr hc) hB).trans_eq (inv_inv c)
  refine (le_trans ?_ (hs q χ hχ hχ₂))
  calc
    (β L)^(-2:ℤ) = (β L)⁻¹ / β L := by simp [div_eq_mul_inv,sq]
    _ ≤ c / β L := by gcongr
    _ ≤ c / (q:ℝ)^ε := div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hqpos ε) hp

/-- Uniform in both the character and the ordinate. `χ ≠ 1` is only required
at ordinates close to the pole. -/
theorem eventually_box_lower {T C : ℝ} (hT : 0<T) (hC : 0<C) :
    ∀ᶠ L:ℝ in atTop, ∀ (q:ℕ) [NeZero q], (q:ℝ)≤L^C → ∀ χ : DirichletCharacter ℂ q,
      ∀ s ∈ Perron.rect (Perron.leftEdge L) (Perron.rightEdge L) (L^T),
      (χ ≠ 1 ∨ L^(-(1/1000:ℝ)) ≤ |s.im|) → L^(-(3/10:ℝ)) ≤ ‖χ.LFunction s‖ := by
  let C' := C+T+2
  have hC' : 0<C' := by dsimp [C']; linarith
  let e := (1/1000:ℝ)
  have he : 0<e := by norm_num [e]
  filter_upwards [SWBounds.eventually_nonprincipal hC' he,SWBounds.eventually_LFunction hC' he,
    SWBounds.eventually_principal_shift hC' he,real_seed hC,
    (tendsto_rpow_atTop he).eventually_ge_atTop 2, eventually_ge_atTop (2:ℝ)] with L np lp ps seed hB hL
  intro q _ hq χ s hs hallowed
  let B := β L
  change 2≤B at hB
  have Bpos : 0<B := by linarith
  have B1 : 1≤B := by linarith
  have Lpos : 0<L := by linarith
  have L1 : 1≤L := by linarith
  have ceq (n:ℤ) : B^n=L^((n:ℝ)/1000) := bp Lpos n
  have hrw : B^(-300:ℤ)=L^(-(3/10:ℝ)) := (ceq _).trans (by norm_num)
  rw [←hrw]
  have wneg := SWPrincipal.rect_width L1 hs
  have ws : |s.re-1| ≤ B^(-500:ℤ) := by rw [ceq]; convert! wneg using 1; norm_num
  have wi : |s.im| ≤ L^T := abs_le.mpr hs.2
  have hq' : (q:ℝ) ≤ L^C' := hq.trans (Real.rpow_le_rpow_of_exponent_le L1 (by dsimp [C']; linarith))
  have heights : 2*L^T ≤ L^C' := calc
    _ ≤ L^T * L := by rw [mul_comm]; gcongr
    _ = L^(T+1) := by rw [Real.rpow_add Lpos,Real.rpow_one]
    _ ≤ L^C' := Real.rpow_le_rpow_of_exponent_le L1 (by dsimp [C']; linarith)
  have hpow : 0≤L^T := Real.rpow_nonneg Lpos.le _
  have wit : |s.im| ≤ L^C' := by linarith
  let w := B^(-50:ℤ)
  have hw : w = L^(-(1/20:ℝ)) := (ceq _).trans (by norm_num)
  have ws' : |s.re-1| ≤ w := ws.trans (zn _ B1 (by decide))
  let δ := B^(-200:ℤ)
  have hd : 0<δ := zpow_pos Bpos _
  have hdw : δ≤w := zn _ B1 (by decide)
  let z := (1+(δ:ℂ)+s.im*I:ℂ)
  let z₂ := (1+(δ:ℂ)+2*s.im*I:ℂ)
  have zre : z.re=1+δ := by simp [z]
  have zim : z.im=s.im := by simp [z]
  have z₂re : z₂.re=1+δ := by simp [z₂]
  have z₂im : z₂.im=2*s.im := by simp [z₂]
  have mulS (m:ℤ) : B*B^m=B^(m+1) := by rw [zpow_add₀ Bpos.ne',zpow_one,mul_comm]
  by_cases hbig : B^(-10:ℤ) ≤ |s.im| ∨ χ^2 ≠ 1
  · have pmain : ‖DirichletCharacter.LFunctionTrivChar q (1+(δ:ℂ))‖ ≤ B^(202:ℤ) := by
      have h := ps q hq' δ 0 hd (by simp [Real.rpow_nonneg Lpos.le])
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, add_sub_cancel_left,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at h
      have hid : δ⁻¹ = B^(200:ℤ) := by dsimp only [δ]; rw [zpow_neg, inv_inv]
      have hu : (1:ℝ) ≤ B^(200:ℤ) := by simpa only [zpow_zero] using zn B B1 (by decide : (0:ℤ)≤200)
      calc _ ≤ B*(1+δ⁻¹) := h
           _ ≤ B*B^(201:ℤ) := by rw [hid]; gcongr; exact (add_le_add hu le_rfl).trans (up_half hB 200)
           _ = _ := mulS 201
    have comp : ‖(χ^2).LFunction z₂‖ ≤ B^(12:ℤ) := by
      by_cases hquad : χ^2=1
      · have hfar := hbig.resolve_right (not_not.mpr hquad)
        have his : B^(-10:ℤ) ≤ ‖z₂-1‖ := calc
          _ ≤ |s.im| := hfar
          _ ≤ |(z₂-1).im| := by rw [Complex.sub_im,z₂im]; simp [abs_mul]; linarith [abs_nonneg s.im]
          _ ≤ _ := Complex.abs_im_le_norm _
        have hi := inv_anti₀ (zpow_pos Bpos _) his
        rw [zpow_neg,inv_inv] at hi
        rw [hquad]; change ‖DirichletCharacter.LFunctionTrivChar q z₂‖ ≤ _
        have h := ps q hq' δ s.im hd wit
        calc _ ≤ B*(1+‖z₂-1‖⁻¹) := h
             _ ≤ B*B^(11:ℤ) := by
               gcongr; apply le_trans _ (up_half hB 10)
               apply add_le_add _ hi
               simpa only [zpow_zero] using zn B B1 (by decide : (0:ℤ)≤10)
             _ = _ := mulS 11
      · have h := (np q hq' _ hquad z₂ (by rw [z₂re, add_sub_cancel_left, abs_of_pos hd, ←hw]; exact hdw)
            (by rw [z₂im, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)).1
        exact h.trans (by simpa only [zpow_one] using zn B B1 (by decide : (1:ℤ)≤12))
    have guard : B^(-155:ℤ) ≤ ‖χ.LFunction z‖ := by
      apply square_guard hB (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) _ pmain comp
      have g := χ.norm_LFunction_product_ge_one hd s.im
      simpa only [z, z₂, norm_mul, norm_pow, mul_comm I (s.im:ℂ), mul_assoc (2:ℂ) I,
        ← mul_assoc (2:ℂ) (s.im:ℂ)] using g
    let D := box (1-w) (1+w) s.im s.im
    have Dspec {v:ℂ} (hv:v ∈ D) : |v.re-1| ≤ L^(-(1/20:ℝ)) ∧ v.im=s.im := by
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hv
      exact ⟨hw ▸ abs_le.mpr ⟨by linarith,by linarith⟩,le_antisymm h₄ h₃⟩
    have Djet {v:ℂ} (hv:v∈D) : DifferentiableAt ℂ χ.LFunction v ∧ ‖deriv χ.LFunction v‖ ≤ B^(22:ℤ) := by
      obtain ⟨vu,vi⟩ := Dspec hv
      by_cases hn : χ=1
      · have hfar : B^(-10:ℤ) ≤ |v.im| := by rw [vi]; exact hbig.resolve_right (by simp [hn])
        have vdist : B^(-10:ℤ) ≤ ‖v-1‖ := hfar.trans (by simpa only [sub_im,one_im,sub_zero] using abs_im_le_norm (v-1))
        have vn : v≠1 := sub_ne_zero.mp (norm_pos_iff.mp ((zpow_pos Bpos _).trans_le vdist))
        have hi := inv_anti₀ (zpow_pos Bpos _) vdist
        rw [zpow_neg,inv_inv] at hi
        refine ⟨χ.differentiableAt_LFunction _ (.inl vn),(lp q hq' χ v vu (vi ▸ wit) vn).2.trans ?_⟩
        have hpow' : (‖v-1‖⁻¹)^2 ≤ B^(20:ℤ) := calc
          _ ≤ (B^(10:ℤ))^2 := by gcongr
          _ = _ := by rw [←zpow_natCast _ 2,←zpow_mul]; norm_num
        change B*(1+_) ≤ _
        calc _ ≤ B*B^(21:ℤ) := by
               gcongr; apply le_trans _ (up_half hB 20); apply add_le_add _ hpow'
               simpa only [zpow_zero] using zn B B1 (by decide : (0:ℤ)≤20)
             _ = _ := mulS 21
      · exact ⟨χ.differentiableAt_LFunction _ (.inr hn), (np q hq' χ hn v vu (vi ▸ wit)).2.trans
            (by simpa only [zpow_one] using zn B B1 (by decide : (1:ℤ)≤22))⟩
    have zs : z∈D := ⟨by change 1-w ≤ z.re ∧ z.re ≤ 1+w; rw [zre]; constructor <;> linarith [hdw], by simp [zim]⟩
    have ss : s∈D := ⟨by constructor <;> linarith [(abs_le.mp ws').1,(abs_le.mp ws').2], le_rfl,le_rfl⟩
    have hdif := (convex_box _ _ _ _).norm_image_sub_le_of_norm_deriv_le
      (fun v (hv:v∈D) ↦ (Djet hv).1) (fun v (hv:v∈D) ↦ (Djet hv).2) ss zs
    have dsz : ‖z-s‖ ≤ B^(-199:ℤ) := calc
      _ ≤ |(z-s).re|+|(z-s).im| := norm_le_abs_re_add_abs_im _
      _ ≤ δ + B^(-500:ℤ) := by
        simp only [sub_re,sub_im,zim,sub_self,abs_zero,add_zero,zre]
        rw [show 1+δ-s.re=δ-(s.re-1) by ring]
        linarith [abs_sub δ (s.re-1),abs_of_pos hd]
      _ ≤ B^(-200:ℤ)+B^(-200:ℤ) := by exact add_le_add le_rfl (zn _ B1 (by decide))
      _ ≤ _ := up_half hB (-200)
    have absch : B^(22:ℤ) * ‖z-s‖ ≤ B^(-177:ℤ) := calc
      _ ≤ B^(22:ℤ)*B^(-199:ℤ) := mul_le_mul_of_nonneg_left dsz (zpow_nonneg Bpos.le _)
      _ = _ := by rw [←zpow_add₀ Bpos.ne']; norm_num
    have aa := norm_sub_norm_le (χ.LFunction z) (χ.LFunction s)
    have bnd := add_lower hB (by decide : (-177:ℤ)+1 ≤ -155) guard (by linarith [hdif.trans absch,aa])
    exact (zn B B1 (by decide : (-300:ℤ)≤ -177)).trans bnd
  · push Not at hbig
    have hn : χ ≠ 1 := hallowed.resolve_right (by
      rw [←show B^(-1:ℤ)=L^(-(1/1000:ℝ)) by rw [ceq]; norm_num]
      exact not_le_of_gt (hbig.1.trans_le (zn B B1 (by decide))))
    let D := box (1-w) (1+w) (-L^T) (L^T)
    have hs' : s ∈ D := ⟨by constructor <;> linarith [(abs_le.mp ws').1,(abs_le.mp ws').2],hs.2⟩
    have wpos := zpow_pos Bpos (-50:ℤ)
    have ho : (1:ℂ) ∈ D := ⟨by constructor <;> simp <;> linarith,by constructor <;> simp [hpow]⟩
    have jet (v:ℂ) (hv:v∈D) : ‖deriv χ.LFunction v‖ ≤ B := by
      obtain ⟨⟨h₁,h₂⟩,hv'⟩ := hv
      exact (np q hq' χ hn v (hw ▸ abs_le.mpr ⟨by linarith,by linarith⟩)
        (by linarith [abs_le.mpr hv'])).2
    have mvt := (convex_box _ _ _ _).norm_image_sub_le_of_norm_deriv_le
      (fun v (_:v∈D) ↦ χ.differentiableAt_LFunction v (.inr hn)) jet ho hs'
    have close : ‖s-1‖ ≤ B^(-9:ℤ) := calc
      _ ≤ |s.re-1|+|s.im| := by simpa using norm_le_abs_re_add_abs_im (s-1)
      _ ≤ B^(-10:ℤ)+B^(-10:ℤ) := add_le_add (ws.trans (zn _ B1 (by decide))) hbig.1.le
      _ ≤ _ := up_half hB (-10)
    have ee := mul_le_mul_of_nonneg_left close Bpos.le
    have beq : B*B^(-9:ℤ)=B^(-8:ℤ) := mulS (-9)
    rw [beq] at ee
    have aa := norm_le_norm_add_norm_sub (χ.LFunction s) (χ.LFunction 1)
    have bnd := add_lower hB (by decide : (-8:ℤ)+1 ≤ -2) (seed q hq χ hn hbig.2) (by linarith [mvt.trans ee])
    exact (zn B B1 (by decide : (-300:ℤ)≤ -8)).trans bnd

/-- The far-height lower bound includes the zeta function (level one). -/
theorem zeta_far (T:ℝ) (hT : 0<T) : SWPrincipal.Far T := by
  filter_upwards [eventually_box_lower hT (C:=1) zero_lt_one, eventually_ge_atTop (1:ℝ)] with L hh hL
  intro s hs ht
  have hq : ((1:ℕ):ℝ) ≤ L^(1:ℝ) := by simpa using hL
  simpa only [DirichletCharacter.LFunction_modOne_eq] using hh 1 hq 1 s hs (.inr ht)

/-- The nonprincipal logarithmic derivative is holomorphic and small enough for the
truncated Perron estimate on the common rectangle. -/
theorem nonprincipal_continuation (T C:ℝ) (hT : 0<T) (hC : 0<C) : ∀ᶠ L : ℝ in atTop,
    ∀ (q:ℕ) [NeZero q], (q:ℝ)≤L^C → ∀ χ : DirichletCharacter ℂ q, χ≠1 →
      ∃ F : ℂ → ℂ, Perron.Continuation (fun n : ℕ ↦ χ n * (vonMangoldt n:ℂ)) F L T := by
  filter_upwards [eventually_box_lower hT hC,SWBounds.eventually_nonprincipal
    (C:=T+C) (by linarith) (by norm_num : (0:ℝ)<1/1000),eventually_ge_atTop (2:ℝ)] with L lo up hl
  intro q _ hq χ hn
  let F (s:ℂ) := -deriv χ.LFunction s / χ.LFunction s
  have hp : 0<L := by linarith
  have h1 : 1≤L := by linarith
  have hg := DirichletCharacter.differentiable_LFunction hn
  refine ⟨F,⟨?_,?_,?_⟩⟩
  · intro s hs
    have h0 := (Real.rpow_pos_of_pos hp _).trans_le (lo q hq χ s hs (.inl hn))
    exact ((hg.deriv s).neg.div (hg s) (norm_pos_iff.mp h0)).differentiableWithinAt
  · intro s hs
    have ul := up q (hq.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))) χ hn s
      ((SWPrincipal.rect_width h1 hs).trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)))
      ((abs_le.mpr hs.2).trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)))
    have h0 := lo q hq χ s hs (.inl hn)
    change ‖-deriv χ.LFunction s / χ.LFunction s‖ ≤ L
    rw [norm_div,norm_neg]
    calc _ ≤ L^(1/1000:ℝ) / L^(-(3/10:ℝ)) :=
             div_le_div₀ (Real.rpow_nonneg hp.le _) ul.2 (Real.rpow_pos_of_pos hp _) h0
         _ = L^(1/1000+3/10:ℝ) := by rw [Real.rpow_neg hp.le,div_inv_eq_mul,←Real.rpow_add hp]
         _ ≤ L := by simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/1000+3/10:ℝ)≤1)
  · intro t _
    let s := ((Perron.rightEdge L:ℂ)+t*I)
    have hs : 1 < s.re := by simp [s,Perron.rightEdge]; positivity
    change -deriv χ.LFunction s / χ.LFunction s = LSeries _ s
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs,χ.LFunction_eq_LSeries hs]
    exact (χ.LSeries_twist_vonMangoldt_eq hs).symm

theorem nonprincipal_intervals : SWAP.NonprincipalIntervals :=
  SWAP.nonprincipalIntervals_of_perron nonprincipal_continuation

theorem zeta_intervals : SWAP.ZetaIntervals := SWAP.zetaIntervals_of_far zeta_far

/-- Siegel–Walfisz, including arbitrary subintervals in the exponential band. -/
theorem primes_in_progression (A C : ℝ) (hA : 0<A) (hC : 0<C) :
    ∀ᶠ L : ℝ in atTop, ∀ (q:ℕ) [NeZero q], (q:ℝ) ≤ L^C → ∀ a : ZMod q, IsUnit a →
      ∀ u v : ℝ, Real.exp (L/2) ≤ u → u ≤ v → v ≤ Real.exp (2*L) →
        |((SWAP.primeClass q a u v).card:ℝ) - (∫ t in u..v, 1/Real.log t) / q.totient| ≤ v/L^A :=
  SWAP.eventually_prime_count nonprincipal_intervals zeta_intervals A C hA hC

/-- The terminal-prime interface with all four endpoint conventions, including
arbitrarily short subintervals of [R,2R]. -/
theorem primes_dyadic (A C : ℝ) (hA : 0<A) (hC : 0<C) :
    ∀ᶠ R : ℝ in atTop, ∀ (q:ℕ) [NeZero q], (q:ℝ) ≤ (Real.log R)^C → ∀ a : ZMod q, IsUnit a →
      ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2*R → ∀ S : Finset ℕ,
        SWAP.IsPrimeWindow q a u v S →
        |(S.card:ℝ) - (∫ t in u..v, 1/Real.log t) / q.totient| ≤ R/(Real.log R)^A :=
  SWAP.eventually_prime_count_dyadic nonprincipal_intervals zeta_intervals A C hA hC

end Erdos970.SWZero
