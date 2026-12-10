import Submission.P773NativeData

/-! # Additive energy of marked ordinary derivative peaks

Horizontal shifts remain integers throughout. The time-frequency Gram matrix is
bounded by the ordinary ambiguity function at the *integer* difference; grouping
these differences costs additive energy, and their squared mass is bounded by
sampled Parseval. No graph or bound on fiber multiplicities is required. -/
namespace P773PeakEnergy
noncomputable section
open Finset MidpointCombGram773 P773Native
open scoped BigOperators ComplexConjugate Pointwise

section Differences
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Cauchy on the fibers of the actual difference map. -/
theorem differences_cs (S : Finset G) (w : G → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, w (a-b))^2 ≤
      (addEnergy S S : ℝ) * ∑ d ∈ S-S, w d^2 := by
  classical
  let P := S ×ˢ S
  let d (p : G × G) := p.1 - p.2
  let r (u : G) := (P.filter (fun p => d p = u)).card
  have hm (p) (hp : p ∈ P) : d p ∈ S-S :=
    sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2
  have fiber {M : Type} [AddCommMonoid M] (F : G → M) :
      (∑ p ∈ P, F (d p)) = ∑ u ∈ S-S, r u • F u := by
    rw [←sum_fiberwise_of_maps_to hm]
    apply sum_congr rfl; intro u hu
    calc
      _ = ∑ p ∈ P.filter (fun p => d p = u), F u := by
        apply sum_congr rfl; intro p hp; rw [(mem_filter.mp hp).2]
      _ = _ := sum_const _
  have hr : addEnergy S S = ∑ u ∈ S-S, r u^2 := by
    calc
      addEnergy S S = ∑ p ∈ P, r (d p) := by
        unfold addEnergy
        rw [card_filter, sum_product]
        apply sum_congr rfl; intro p hp
        dsimp only [r,d,P]
        rw [card_filter, sum_product, sum_product]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro b _
        simp only [sub_eq_sub_iff_add_eq_add]
        simp [add_comm, eq_comm]
      _ = _ := by simpa [nsmul_eq_mul, sq] using fiber r
  have hc := sum_mul_sq_le_sq_mul_sq (S-S) (fun u => (r u : ℝ)) w
  have hf := fiber w
  rw [sum_product] at hf
  simp only [nsmul_eq_mul] at hf
  change (∑ a ∈ S, ∑ b ∈ S, w (a-b)) = _ at hf
  rw [hf, hr]
  push_cast
  exact hc

end Differences

private def align (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

private theorem align_mul (z : ℂ) : align z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h, align]
  · rw [align, div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀]
    exact_mod_cast norm_ne_zero_iff.mpr h

private theorem norm_align (z : ℂ) : ‖align z‖ ≤ 1 := by
  simp only [align, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

/-- Phase-align the correlations and take the Gram matrix of their sum. -/
theorem gram_cs {ι κ : Type*} (D : Finset κ) (S : Finset ι) (f : κ → ℂ)
    (g : ι → κ → ℂ) :
    (∑ p ∈ S, ‖pair D (g p) f‖)^2 ≤
      energy D f * ∑ p ∈ S, ∑ q ∈ S, ‖pair D (g p) (g q)‖ := by
  classical
  let a p := align (pair D (g p) f)
  let v := mix S a g
  have hv : pair D v f = (↑(∑ p ∈ S, ‖pair D (g p) f‖ : ℝ) : ℂ) := by
    simp only [v, mix, pair, sum_mul, Complex.ofReal_sum]
    rw [sum_comm]; apply sum_congr rfl; intro p _
    simp only [mul_assoc, ←mul_sum]
    exact align_mul _
  have hv' : energy D v = ‖pair D v v‖ := by
    rw [pair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg ..)]
  have hu : energy D v ≤ ∑ p ∈ S, ∑ q ∈ S, ‖pair D (g p) (g q)‖ := by
    rw [hv', show v = mix S a g from rfl, mix_pair]
    apply (norm_sum_le _ _).trans; apply sum_le_sum; intro p _
    apply (norm_sum_le _ _).trans; apply sum_le_sum; intro q _
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (norm_align _) (norm_nonneg _) (norm_align _))
  have hc := pair_sq_le D v f
  rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _),
    mul_comm (energy D v)] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hu (energy_nonneg ..))

variable {N L : ℕ}

/-- The unnormalized native coefficient on the reciprocal grid. -/
def coeff (N : ℕ) {L : ℕ} (f : ℤ → ℂ) (p : ℤ × ZMod L) : ℂ :=
  amb N f p.1 ((p.2.val : ℝ)/L)

private def charAt [NeZero L] (s : ZMod L) (x : ℤ) : ℂ :=
  ZMod.stdAddChar (-(s * (x : ZMod L)))

private theorem charAt_eq [NeZero L] (s : ZMod L) (x : ℤ) :
    charAt s x = e (-((s.val : ℝ)/L)*x) := by
  rw [charAt, show -(s * (x : ZMod L)) = ((-((s.val : ℤ)*x) : ℤ) : ZMod L) by simp,
    ZMod.stdAddChar_coe, e]
  congr 1; push_cast; ring

private theorem norm_charAt [NeZero L] (s : ZMod L) (x : ℤ) : ‖charAt s x‖ = 1 := by
  rw [charAt_eq]; exact Complex.norm_exp_ofReal_mul_I _

private theorem charAt_diff [NeZero L] (s t : ZMod L) (x : ℤ) :
    charAt s x * conj (charAt t x) = charAt (s-t) x := by
  have hc : conj (charAt t x) = charAt t (-x) := by
    rw [charAt_eq, charAt_eq, conj_e]; congr 1; push_cast; ring
  rw [hc, charAt, charAt, charAt, ←AddChar.map_add_eq_mul]; congr 1; push_cast; ring

private theorem charAt_shift [NeZero L] (s : ZMod L) (y k : ℤ) :
    charAt s (y-k) = charAt s (-k) * charAt s y := by
  simp only [charAt_eq, ←e_add]; congr 1; push_cast; ring

private def wave [NeZero L] (f : ℤ → ℂ) (p : ℤ × ZMod L) (x : ℤ) : ℂ :=
  f (x+p.1) * charAt p.2 x

private theorem wave_zero [NeZero L] (f : ℤ → ℂ) : wave f (0 : ℤ × ZMod L) = f := by
  funext x; simp [wave, charAt]

private theorem norm_wave_pair [NeZero L] (f : ℤ → ℂ) (hf : ∀ x, x ∉ box N → f x = 0)
    (D : Finset ℤ) (p q : ℤ × ZMod L) (hD : ∀ x, f (x+q.1) ≠ 0 → x ∈ D) :
    ‖pair D (wave f p) (wave f q)‖ = ‖coeff N f (p-q)‖ := by
  have hh : pair D (wave f p) (wave f q) = charAt (p.2-q.2) (-q.1) * coeff N f (p-q) := by
    let F x := wave f p x * conj (wave f q x)
    have hs x (hx : F x ≠ 0) : f (x+q.1) ≠ 0 := by
      intro hz; exact hx (by simp [F,wave,hz])
    change (∑ x ∈ D, F x) = _
    rw [recrop D (box N) (Equiv.addRight q.1) F (fun x hx =>
      ⟨hD x (hs x hx), by by_contra h; exact hs x hx (hf _ h)⟩)]
    simp only [coeff, amb, mul_sum]
    apply sum_congr rfl; intro y _
    rw [show (Equiv.addRight q.1).symm y = y-q.1 by rfl]
    dsimp only [F,wave,Prod.fst_sub,Prod.snd_sub]
    rw [sub_add_cancel, show y-q.1+p.1 = y+(p.1-q.1) by abel, map_mul]
    have he := charAt_diff p.2 q.2 (y-q.1)
    rw [charAt_shift (p.2-q.2), charAt_eq (p.2-q.2) y] at he
    linear_combination f (y+(p.1-q.1)) * conj (f y) * he
  rw [hh, norm_mul, norm_charAt, one_mul]

private theorem sum_val [NeZero L] {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    (∑ s : ZMod L, F s.val) = ∑ j ∈ range L, F j := by
  refine sum_bij' (fun s _ => s.val) (fun j _ => (j : ZMod L))
    (fun s _ => mem_range.mpr s.val_lt) (fun _ _ => mem_univ _)
    (fun s _ => ZMod.natCast_zmod_val s) (fun j hj => ZMod.val_natCast_of_lt (mem_range.mp hj)) ?_
  intros; rfl

private theorem parseval_row [NeZero L] (hL : 2*N < L) (f : ℤ → ℂ) (h : ℤ) :
    (∑ s : ZMod L, ‖coeff N f (h,s)‖^2) =
      (L : ℝ) * ∑ x ∈ MidpointCombGram773.box N, ‖f (x+h)‖^2 * ‖f x‖^2 := by
  let F x := f (x+h)*conj (f x)
  have ht := grid_translate (MidpointCombGram773.box N) F 0 L (by
    intro k hk m hm; simp only [MidpointCombGram773.box,mem_Icc] at hk hm; apply abs_lt.mpr; omega)
  simp only [add_zero, zero_mul, e_zero, mul_one, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ←Complex.ofReal_sum] at ht
  change (∑ s : ZMod L, (fun j : ℕ => ‖trig (MidpointCombGram773.box N) F ((j : ℝ)/L)‖^2) s.val) = _
  rw [sum_val (L:=L) (fun j : ℕ => ‖trig (MidpointCombGram773.box N) F ((j : ℝ)/L)‖^2)]
  have he : (∑ j ∈ range L, ‖trig (MidpointCombGram773.box N) F ((j:ℝ)/L)‖^2) = L * ∑ x ∈ MidpointCombGram773.box N, ‖F x‖^2 := by
    exact_mod_cast ht
  simpa [F, norm_mul, mul_pow] using he

/-- Finite Moyal bound: any finite list of integer/grid differences has at most
this much squared ambiguity mass. Only the original support must not alias. -/
theorem moyal [NeZero L] (hL : 2*N < L) (f : ℤ → ℂ) (hf : ∀ x, x ∉ MidpointCombGram773.box N → f x = 0)
    (J : Finset (ℤ × ZMod L)) :
    (∑ d ∈ J, ‖coeff N f d‖^2) ≤ L * (energy (MidpointCombGram773.box N) f)^2 := by
  classical
  let H := J.image Prod.fst
  have hs (x : ℤ) : (∑ h ∈ H, ‖f (x+h)‖^2) ≤ energy (MidpointCombGram773.box N) f := by
    let V := H.map (Equiv.addLeft x).toEmbedding
    calc
      _ = ∑ y ∈ V, ‖f y‖^2 := by simp [V]
      _ = ∑ y ∈ V.filter (· ∈ MidpointCombGram773.box N), ‖f y‖^2 := by
        symm; apply sum_subset (filter_subset ..); intro y hy hyn
        have hny : y ∉ MidpointCombGram773.box N := fun hh => hyn (mem_filter.mpr ⟨hy,hh⟩)
        simp [hf _ hny]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (by intros; positivity)
  calc
    _ ≤ ∑ d ∈ H ×ˢ (univ : Finset (ZMod L)), ‖coeff N f d‖^2 := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      exact fun d hd => mem_product.mpr ⟨mem_image_of_mem _ hd, mem_univ _⟩
    _ = L * ∑ x ∈ MidpointCombGram773.box N, (∑ h ∈ H, ‖f (x+h)‖^2) * ‖f x‖^2 := by
      rw [sum_product]; simp_rw [parseval_row hL f, ←mul_sum]; rw [sum_comm]
      simp only [sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ x ∈ MidpointCombGram773.box N, energy (MidpointCombGram773.box N) f * ‖f x‖^2 := by
          gcongr with x; exact hs x
        _ = _ := by rw [←mul_sum, sq]; rfl

/-- The fourth power estimate for an *arbitrary* set of marked endpoints, in the
mixed group itself. There is no modular reduction of a horizontal coordinate. -/
theorem ambiguity_energy [NeZero L] (hL : 2*N < L) (f : ℤ → ℂ)
    (hf : ∀ x, x ∉ MidpointCombGram773.box N → f x = 0) (S : Finset (ℤ × ZMod L)) :
    (∑ p ∈ S, ‖coeff N f p‖)^4 ≤
      L * (energy (MidpointCombGram773.box N) f)^4 * (addEnergy S S : ℝ) := by
  classical
  let B := MidpointCombGram773.box N
  let D := B ∪ (B - S.image Prod.fst)
  have inB (x : ℤ) (hx : f x ≠ 0) : x ∈ B := by by_contra hn; exact hx (hf _ hn)
  have inD (p : ℤ × ZMod L) (hp : p ∈ S) (x : ℤ) (hx : f (x+p.1) ≠ 0) : x ∈ D := by
    apply mem_union_right
    simpa using sub_mem_sub (inB _ hx) (mem_image_of_mem Prod.fst hp)
  have en : energy D f = energy B f := by
    symm; apply sum_subset subset_union_left; intro x _ hx; simp [hf _ hx]
  have h0 (p : ℤ × ZMod L) : ‖pair D (wave f p) f‖ = ‖coeff N f p‖ := by
    have hg := norm_wave_pair f hf D p 0 (fun x hx => mem_union_left _ (inB x (by simpa using hx)))
    simpa only [wave_zero, sub_zero] using hg
  have h1 : (∑ p ∈ S, ∑ q ∈ S, ‖pair D (wave f p) (wave f q)‖) =
      ∑ p ∈ S, ∑ q ∈ S, ‖coeff N f (p-q)‖ := by
    apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q hq
    exact norm_wave_pair f hf D p q (inD q hq)
  have hg := gram_cs D S f (wave f)
  simp_rw [h0, en, h1] at hg
  have hc := differences_cs S (fun d => ‖coeff N f d‖)
  have hm := moyal hL f hf (S-S)
  calc
    _ = ((∑ p ∈ S, ‖coeff N f p‖)^2)^2 := by ring
    _ ≤ (energy B f * ∑ p ∈ S, ∑ q ∈ S, ‖coeff N f (p-q)‖)^2 := pow_le_pow_left₀ (sq_nonneg _) hg 2
    _ = (energy B f)^2 * (∑ p ∈ S, ∑ q ∈ S, ‖coeff N f (p-q)‖)^2 := mul_pow ..
    _ ≤ (energy B f)^2 * ((addEnergy S S : ℝ) * (L * (energy B f)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact hc.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
    _ = _ := by dsimp only [B]; ring

private theorem box_card (n : ℕ) : (MidpointCombGram773.box n).card = 2*n+1 := by
  unfold MidpointCombGram773.box; rw [Int.card_Icc]; omega

private theorem slot_energy (f : ℤ → ℂ) (hf : slot N f) :
    energy (MidpointCombGram773.box N) f ≤ 2*(N:ℝ)+1 := by
  calc
    _ ≤ ∑ _x ∈ MidpointCombGram773.box N, (1:ℝ) := by
      apply sum_le_sum; intro x _; exact pow_le_one₀ (norm_nonneg _) (hf.1 x)
    _ = _ := by simp [box_card]

/-- Sharp mixed-grid estimate for normalized marked peaks. No sampling in the
shift variable: the additive energy counts equality of integer horizontal sums. -/
theorem peak_energy_strong [NeZero L] (hL : 2*N < L) (f : ℤ → ℂ) (hf : slot N f)
    (S : Finset (ℤ × ZMod L)) {b : ℝ} (hb : 0 ≤ b)
    (peak : ∀ p ∈ S, b ≤ av N f p.1 ((p.2.val : ℝ)/L)) :
    (b*N)^4 * (S.card : ℝ)^4 ≤ L * (2*(N:ℝ)+1)^4 * (addEnergy S S : ℝ) := by
  have ha (p) (hp : p ∈ S) : b*N ≤ ‖coeff N f p‖ := by
    by_cases hN : N = 0
    · simp [hN]
    · exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mp (peak p hp)
  have hs : b*N*(S.card:ℝ) ≤ ∑ p ∈ S, ‖coeff N f p‖ := by
    simpa only [sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)] using sum_le_sum ha
  calc
    _ = (b*N*(S.card:ℝ))^4 := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hs 4
    _ ≤ _ := (ambiguity_energy hL f hf.2 S).trans (by gcongr <;> first | exact energy_nonneg .. | exact slot_energy f hf)

/-- The `L^5` form of the fourth-power energy inequality. -/
theorem peak_energy [NeZero L] (hL : 2*N < L) (f : ℤ → ℂ) (hf : slot N f)
    (S : Finset (ℤ × ZMod L)) {b : ℝ} (hb : 0 ≤ b)
    (peak : ∀ p ∈ S, b ≤ av N f p.1 ((p.2.val : ℝ)/L)) :
    (b*N)^4 * (S.card : ℝ)^4 ≤ (L:ℝ)^5 * (addEnergy S S : ℝ) := by
  have h : 2*(N:ℝ)+1 ≤ L := by exact_mod_cast (show 2*N+1 ≤ L by omega)
  apply (peak_energy_strong hL f hf S hb peak).trans
  rw [show (L:ℝ)^5 = L*(L:ℝ)^4 by ring]; gcongr

/-- Density-free natural-number handoff at height `1/K`. In particular this
applies independently to every subset of the marked endpoints. -/
theorem peak_energy_nat [NeZero L] {K : ℕ} (hN : 0 < N) (hK : 0 < K) (hL : 2*N < L)
    (f : ℤ → ℂ) (hf : slot N f) (S : Finset (ℤ × ZMod L))
    (peak : ∀ p ∈ S, 1/(K:ℝ) ≤ av N f p.1 ((p.2.val : ℝ)/L)) :
    S.card^4 ≤ 81*K^4*L*addEnergy S S := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hb : 2*(N:ℝ)+1 ≤ 3*N := by exact_mod_cast (show 2*N+1 ≤ 3*N by omega)
  have hm := peak_energy_strong hL f hf S (by positivity : 0 ≤ 1/(K:ℝ)) peak
  have he : (N:ℝ)^4*(S.card:ℝ)^4 ≤ (N:ℝ)^4*(81*(K:ℝ)^4*L*(addEnergy S S:ℝ)) := calc
    _ = (K:ℝ)^4*((1/(K:ℝ)*N)^4*(S.card:ℝ)^4) := by field_simp
    _ ≤ (K:ℝ)^4*((L:ℝ)*(3*(N:ℝ))^4*(addEnergy S S:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hm.trans (by gcongr)
    _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_left he (pow_pos hn 4)

/-- Explicit BSG input, allowing a separate constant in the mesh size. -/
theorem bsg_input_explicit [NeZero L] {K C : ℕ} (hN : 0 < N) (hK : 0 < K) (hL : 2*N < L)
    (hmesh : L ≤ C*K*N) (f : ℤ → ℂ) (hf : slot N f) (S : Finset (ℤ × ZMod L))
    (dense : N ≤ K*S.card) (peak : ∀ p ∈ S, 1/(K:ℝ) ≤ av N f p.1 ((p.2.val : ℝ)/L)) :
    S.card^3 ≤ (81*C*K^6)*addEnergy S S := by
  have hs : 0 < S.card := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at dense; omega
  apply Nat.le_of_mul_le_mul_left (c:=S.card) _ hs
  calc
    _ = S.card^4 := by ring
    _ ≤ _ := peak_energy_nat hN hK hL f hf S peak
    _ ≤ 81*K^4*(C*K*(K*S.card))*addEnergy S S := by gcongr; exact hmesh.trans (by gcongr)
    _ = _ := by ring

/-- Pure power loss in the usual polynomial scale notation. With `L ≤ K*N`
this gives the literal exponent `13` for the ready-made BSG lemma. -/
theorem bsg_input [NeZero L] {K A : ℕ} (hN : 0 < N) (hK : 2 ≤ K) (hL : 2*N < L)
    (hmesh : L ≤ K^A*N) (f : ℤ → ℂ) (hf : slot N f) (S : Finset (ℤ × ZMod L))
    (dense : N ≤ K*S.card) (peak : ∀ p ∈ S, 1/(K:ℝ) ≤ av N f p.1 ((p.2.val : ℝ)/L)) :
    S.card^3 ≤ K^(A+12)*addEnergy S S := by
  have hs : 0 < S.card := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at dense; omega
  have hc : 81 ≤ K^7 := (by decide : 81 ≤ 2^7).trans (Nat.pow_le_pow_left hK _)
  apply Nat.le_of_mul_le_mul_left (c:=S.card) _ hs
  calc
    _ = S.card^4 := by ring
    _ ≤ _ := peak_energy_nat hN (by omega) hL f hf S peak
    _ ≤ K^7*K^4*(K^A*(K*S.card))*addEnergy S S := by gcongr; exact hmesh.trans (by gcongr)
    _ = _ := by rw [pow_add]; ring

/-- Nearest reciprocal-grid label, reduced only in the *vertical* coordinate. -/
def grid (L : ℕ) (t : ℝ) : ZMod L := (round ((L:ℝ)*t) : ℤ)

/-- Precision of the actual chosen label modulo an exhibited integer turn. -/
theorem grid_near [NeZero L] (t : ℝ) :
    ∃ k : ℤ, |t - (((grid L t).val : ℝ)/L + k)| ≤ 1/(2*(L:ℝ)) := by
  let a := round ((L:ℝ)*t)
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h : (((a : ZMod L).val : ℤ) + (L:ℤ)*(a/L)) = a := by
    rw [ZMod.val_intCast]; exact Int.emod_add_mul_ediv a L
  have hr : ((grid L t).val:ℝ) + (L:ℝ)*((a/L:ℤ):ℝ) = (a:ℝ) := by exact_mod_cast h
  refine ⟨a/L, ?_⟩
  rw [show ((grid L t).val:ℝ)/L + ((a/L:ℤ):ℝ) = (a:ℝ)/L by field_simp; linarith,
    show t - (a:ℝ)/L = ((L:ℝ)*t-a)/L by field_simp, abs_div, abs_of_pos hl]
  calc
    _ ≤ (1/2)/(L:ℝ) := div_le_div_of_nonneg_right (abs_sub_round _) hl.le
    _ = _ := by ring

private theorem e_lip (a b : ℝ) : ‖e a - e b‖ ≤ 2*Real.pi*|a-b| := by
  rw [show e a - e b = (e (a-b)-1)*e b by rw [sub_mul, one_mul, ←e_add, sub_add_cancel],
    norm_mul, show ‖e b‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  unfold e; rw [mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by simp [Real.norm_eq_abs, Real.pi_pos.le])

/-- Lipschitz control on the native normalized ambiguity magnitude, uniform in
`h` and in the original (unrounded) frequency. -/
theorem av_lipschitz (hN : 0 < N) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (t u : ℝ) :
    |av N f h t - av N f h u| ≤ 2*Real.pi*(2*(N:ℝ)+1)*|t-u| := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he (x : ℤ) (hx : x ∈ MidpointCombGram773.box N) :
      ‖f (x+h)*conj (f x)*e (-t*(x:ℝ)) - f (x+h)*conj (f x)*e (-u*(x:ℝ))‖ ≤
        2*Real.pi*|t-u| * N := by
    have hax : |(x:ℝ)| ≤ N := by exact_mod_cast abs_le.mpr (mem_Icc.mp hx)
    rw [←mul_sub, norm_mul, norm_mul, Complex.norm_conj]
    calc
      _ ≤ ‖e (-t*(x:ℝ))-e (-u*(x:ℝ))‖ := mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ (hf.1 _) (norm_nonneg _) (hf.1 _))
      _ ≤ _ := e_lip _ _
      _ = 2*Real.pi*|t-u| * |(x:ℝ)| := by rw [←sub_mul, show -t - -u = -(t-u) by ring, abs_mul, abs_neg]; ring
      _ ≤ _ := by gcongr
  have hsum : ‖amb N f h t - amb N f h u‖ ≤ (2*(N:ℝ)+1)*(2*Real.pi*|t-u| * N) := by
    unfold amb; rw [←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    simpa only [sum_const,nsmul_eq_mul,box_card,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using sum_le_sum he
  rw [av, av, ←sub_div, abs_div, abs_of_pos hn]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans hsum) hn.le
    _ = _ := by field_simp

private theorem av_period (N : ℕ) (f : ℤ → ℂ) (h k : ℤ) (t : ℝ) :
    av N f h (t+(k:ℝ)) = av N f h t := by
  unfold av amb; congr 2
  apply sum_congr rfl; intro x _
  rw [show -(t+(k:ℝ))*(x:ℝ) = -t*x + ((-k*x:ℤ):ℝ) by push_cast; ring, e_add, e_int, mul_one]

/-- Rounding an arbitrary real frequency loses at most `π(2N+1)/L` in normalized height. -/
theorem grid_error [NeZero L] (hN : 0 < N) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (t : ℝ) :
    |av N f h t - av N f h (((grid L t).val:ℝ)/L)| ≤ Real.pi*(2*(N:ℝ)+1)/L := by
  obtain ⟨k,hk⟩ := grid_near (L:=L) t
  rw [←av_period N f h k (((grid L t).val:ℝ)/L)]
  apply (av_lipschitz hN f hf h _ _).trans
  calc
    _ ≤ 2*Real.pi*(2*(N:ℝ)+1)*(1/(2*(L:ℝ))) := by gcongr
    _ = _ := by ring

/-- On a fine grid the *specific* rounded labels retain half the marked height. -/
theorem rounded_peak [NeZero L] (hN : 0 < N) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (t b : ℝ)
    (mesh : 24*(N:ℝ) ≤ b*L) (peak : b ≤ av N f h t) :
    b/2 ≤ av N f h (((grid L t).val:ℝ)/L) := by
  have hb : 2*(N:ℝ)+1 ≤ 3*N := by exact_mod_cast (show 2*N+1 ≤ 3*N by omega)
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have herr : Real.pi*(2*(N:ℝ)+1)/L ≤ b/2 := by
    apply (div_le_iff₀ hl).mpr
    calc
      _ ≤ 4*(3*(N:ℝ)) := by gcongr; exact Real.pi_lt_four.le
      _ ≤ _ := by linarith
  linarith [(abs_le.mp (grid_error (L:=L) hN f hf h t)).2]

/-- End-to-end rounded-mark bound for a finite record set. Arbitrarily many
records may have the same mark, and `S` can be any subset of the resulting
image. The same deterministic `grid L` may be applied to all roles. -/
theorem rounded_energy_on {ι : Type*} [NeZero L] {K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (mesh : 24*K*N ≤ L) (f : ℤ → ℂ) (hf : slot N f) (R : Finset ι)
    (h : ι → ℤ) (t : ι → ℝ) (peak : ∀ r ∈ R, 1/(K:ℝ) ≤ av N f (h r) (t r))
    (S : Finset (ℤ × ZMod L)) (hS : S ⊆ R.image (fun r => (h r, grid L (t r)))) :
    S.card^4 ≤ 1296*K^4*L*addEnergy S S := by
  have hL : 2*N < L := by
    have : 24*N ≤ 24*K*N := Nat.mul_le_mul_right N (by omega)
    omega
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hmesh : 24*(N:ℝ) ≤ 1/(K:ℝ)*L := by
    rw [one_div_mul_eq_div, le_div_iff₀ hk]
    exact_mod_cast (show 24*N*K ≤ L by simpa [mul_right_comm] using mesh)
  have he := peak_energy_nat (K:=2*K) hN (by omega) hL f hf S (by
    intro p hp; obtain ⟨r,hr,rfl⟩ := mem_image.mp (hS hp)
    apply le_trans _ (rounded_peak hN f hf (h r) (t r) (1/(K:ℝ)) hmesh (peak r hr))
    push_cast; rw [div_div, mul_comm (K:ℝ)])
  convert he using 1; ring

end
end P773PeakEnergy
