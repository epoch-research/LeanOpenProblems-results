import Submission.ShellFaces
import Submission.NewtonPackets

/-! # Local Newton packet bound for actual meromorphic labels

This file connects the coefficientwise convergence and residual obstruction in
`ShellFaces` with the finite count in `NewtonPackets`. The two descriptions
orient the variables oppositely. We also group labels by the true contact
orders of their meromorphic horizontal functions.
-/

namespace Erdos104.ShellPacketLocal

open Filter Finset Set Metric Polynomial
open ShellFaces
open scoped Topology

noncomputable section

/-- Swapping the variables transposes the coefficient array. -/
lemma coeff_swap {k : Type*} [CommSemiring k] (p : k[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add,coeff_add,hp,hq]
  | monomial n q =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_monomial]
    split_ifs <;> simp_all

/-- The slice in the horizontal-outer definition is the coefficient after
Taylor translation in the vertical-outer definition. -/
lemma slice_swap (p : ℂ[X][X]) (y : ℂ) (j : ℕ) :
    NewtonPackets.slice (Bivariate.swap p) y j = (taylor (C y) p).coeff j := by
  ext i
  rw [NewtonPackets.coeff_slice]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add,coeff_add,hp,hq]
  | monomial n q =>
    simp only [Bivariate.swap_monomial,coeff_mul_C,coeff_map,taylor_mul,taylor_C,taylor_pow,
      taylor_X,coeff_C_mul,coeff_X_add_C_pow,taylor_monomial]
    simp only [← C_eq_natCast,← C_pow,← C_mul,coeff_mul_C]

/-- Factorization of the whole bivariate face by its maximal constant
vertical factor, with the residual at the constant computed exactly by
`NewtonPackets.firstResidual`. -/
theorem firstResidual_factor (p : ℂ[X][X]) (y : ℂ) (hp : p ≠ 0) :
    ∃ j : ℕ, ∃ R : ℂ[X][X], p = (X-CC y)^j*R ∧
      R.eval (C y) = NewtonPackets.firstResidual (Bivariate.swap p) y := by
  classical
  let j := NewtonPackets.vanOrder (Bivariate.swap p) y
  have hp' : Bivariate.swap p ≠ 0 := by simpa using Bivariate.swap.injective.ne hp
  have hx : X^j ∣ taylor (C y) p := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [← slice_swap, NewtonPackets.slice_vanish hp' hi]
  obtain ⟨u,hu⟩ := hx
  refine ⟨j,taylor (-C y) u,?_,?_⟩
  · have := congrArg (taylor (-C y)) hu
    simpa [taylor_taylor,sub_eq_add_neg] using this
  · change _ = NewtonPackets.slice (Bivariate.swap p) y j
    rw [slice_swap,hu, taylor_eval,add_neg_cancel,← coeff_zero_eq_eval_zero]
    simpa using (coeff_X_pow_mul u j 0).symm

variable {a b : ℕ} (F : Fin a → Fin b → ℂ → ℂ)

/-- Record format used in the finite Newton count. -/
def indices : Finset ℕ := (activeIndices F).map Fin.valEmbedding

def height (i : ℕ) := if hi : i<a then rowHt F ⟨i,hi⟩ else 0

def row (i : ℕ) : ℂ[X] := if hi : i<a then initialRow F ⟨i,hi⟩ else 0

lemma mem_indices {i : ℕ} : i ∈ indices F ↔ ∃ h : i < a, rowActive F ⟨i,h⟩ := by
  classical
  simp only [indices,Finset.mem_map,Fin.valEmbedding_apply,active_mem,Fin.exists_iff]
  aesop

lemma row_nonzero_of_mem (hF : ∀ i j, MeromorphicAt (F i j) 0) {i : ℕ} (hi : i∈indices F) : row F i ≠ 0 := by
  obtain ⟨h,hv⟩ := (mem_indices ..).mp hi
  simpa [row,h] using initialRow_ne_zero F ⟨i,h⟩ hv hF

lemma minAt_iff {s M : ℤ} (hS : Supporting F s M) (i : Fin a) :
    NewtonPackets.MinAt (indices F) (height F) s i ↔ i ∈ faceIndices F s M := by
  classical
  rw [face_mem]
  constructor
  · intro hi
    obtain ⟨k,hk⟩ := hS.nonempty
    obtain ⟨hit,hactive⟩ := (mem_indices ..).mp hi.1
    obtain ⟨hk₀,hke⟩ := (face_mem ..).mp hk
    refine ⟨hactive,le_antisymm ?_ (hS.le_of_active _ hactive)⟩
    have h := hi.2 k ((mem_indices ..).2 ⟨k.isLt,hk₀⟩)
    simpa only [height,dif_pos i.isLt,dif_pos k.isLt,hke] using h
  · rintro ⟨ha,he⟩
    refine ⟨(mem_indices ..).2 ⟨i.isLt,ha⟩,fun j hj => ?_⟩
    obtain ⟨hj,hj'⟩ := (mem_indices ..).1 hj
    simpa [height,i.isLt,hj,he] using (hS.le_of_active ⟨j,hj⟩ hj')

theorem face_swap {s M : ℤ} (hS : Supporting F s M) :
    Bivariate.swap (facePoly F s M) = NewtonPackets.facePoly (indices F) (height F) s (row F) := by
  classical
  ext i j
  rw [coeff_swap,NewtonPackets.coeff_facePoly]
  by_cases hi : i < a
  · let v : Fin a := ⟨i,hi⟩
    change _ = (if NewtonPackets.MinAt (indices F) (height F) s v then row F i else 0).coeff j
    rw [minAt_iff _ hS]
    by_cases hj : j < b
    · simp [ShellFaces.facePoly,ShellFaces.box,hj,hi,v,row,apply_ite (fun p : ℂ[X] => p.coeff j)]
    · split_ifs <;> simp [ShellFaces.facePoly,ShellFaces.box,not_lt.mp hj,row,hi,initialRow]
  · have hnot : ¬ NewtonPackets.MinAt (indices F) (height F) s i := fun h =>
      hi ((mem_indices ..).1 h.1).choose
    rw [if_neg hnot,coeff_zero]
    by_cases hj : j < b
    · simp [ShellFaces.facePoly,ShellFaces.box,hj,not_lt.mp hi]
    · simp [ShellFaces.facePoly,ShellFaces.box,not_lt.mp hj]

/-- Two normalized inputs converge with an `O(|t|)` rate. Their secant on a
possibly `t`-varying ordinary sheet is asymptotically the sheet slope at the
second input. `N` may depend on this disk. -/
theorem secant_at_centred {g : ℂ → ℂ → ℂ} {u v : ℂ → ℂ} {ξ : ℂ} {r A : ℝ} {N : ℤ}
    (hr : 0 < r) (hN : 0 ≤ N)
    (hg : ∀ᶠ t in 𝓝[≠] (0:ℂ), DifferentiableOn ℂ (g t) (ball ξ r))
    (hn : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z∈ball ξ r,
      ‖t‖^N ≤ ‖deriv (g t) z‖ ∧ ‖deriv (g t) z‖ ≤ ‖t‖^(-N))
    (huv : ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖u t-ξ‖ ≤ A*‖t‖ ∧ ‖v t-ξ‖ ≤ A*‖t‖ ∧ u t ≠ v t) :
    Tendsto (fun t => (g t (u t)-g t (v t))/(u t-v t) / deriv (g t) (v t)) (𝓝[≠] 0) (𝓝 1) := by
  let G := fun (t z : ℂ) => g t (ξ+z)
  let M := fun t : ℂ => 1 - 2*(N:ℝ)*Real.log ‖t‖
  have ht : Tendsto (fun t : ℂ => ‖t‖) (𝓝[≠] 0) (𝓝 0) := tendsto_norm_nhdsNE_zero.mono_right nhdsWithin_le_nhds
  have htlog : Tendsto (fun t : ℂ => Real.log ‖t‖*‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) (by norm_num)).comp
      (tendsto_norm_nhdsNE_zero (E := ℂ))
  have ht0 : ∀ᶠ t in 𝓝[≠] (0:ℂ), 0 < ‖t‖ ∧ ‖t‖ ≤ 1 :=
    (show ∀ᶠ t in 𝓝[≠] (0:ℂ), 0 < ‖t‖ from (show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).mono fun t ht => norm_pos_iff.mpr ht).and
      ((ht.eventually_lt_const (by norm_num : (0:ℝ)<1)).mono fun _ h => h.le)
  have hn0 : (0:ℝ) ≤ N := by exact_mod_cast hN
  have hM : ∀ᶠ t in 𝓝[≠] (0:ℂ), 0 < M t := by
    filter_upwards [ht0] with t ht
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(N:ℝ) by positivity)
      (Real.log_nonpos ht.1.le ht.2)
    dsimp [M]; linarith
  have hr' : Tendsto (fun t : ℂ => A*‖t‖) (𝓝[≠] 0) (𝓝 0) := by simpa using ht.const_mul A
  have hMr : Tendsto (fun t : ℂ => M t*(A*‖t‖)) (𝓝[≠] 0) (𝓝 0) := by
    have hl := hr'.sub (htlog.const_mul (2*N*A))
    convert hl using 1
    · funext t; dsimp [M]; ring
    · simp
  have hadd {z : ℂ} (hz : z ∈ ball 0 r) : ξ+z ∈ ball ξ r := by
    simpa [mem_ball,dist_eq_norm_sub] using hz
  have hG : ∀ᶠ t in 𝓝[≠] (0:ℂ), DifferentiableOn ℂ (G t) (ball 0 r) := by
    filter_upwards [hg] with t ht
    exact ht.comp (((differentiable_const (c := ξ)).add differentiable_id).differentiableOn) (fun _ => hadd)
  have hGn : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z∈ball 0 r, deriv (G t) z ≠ 0 := by
    filter_upwards [ht0,hn] with t ht hb z hz
    dsimp [G]; rw [deriv_comp_const_add]; exact norm_pos_iff.mp ((zpow_pos ht.1 _).trans_le (hb _ (hadd hz)).1)
  have hGb : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z∈ball 0 r, Real.log ‖deriv (G t) z / deriv (G t) 0‖ ≤ M t := by
    filter_upwards [ht0,hn] with t ht hb z hz
    have hlo := hb ξ (mem_ball_self hr); have hup := hb _ (hadd hz)
    have hp := zpow_pos ht.1 N
    dsimp [G,M]; rw [deriv_comp_const_add,deriv_comp_const_add,add_zero,norm_div,
      Real.log_div (hp.trans_le hup.1).ne' (hp.trans_le hlo.1).ne']
    have h₀ := Real.log_le_log hp hlo.1
    have h₁ := Real.log_le_log (hp.trans_le hup.1) hup.2
    rw [Real.log_zpow] at h₀ h₁; push_cast at h₁; linarith
  have H := SheetSecants.tendsto_secant_relative (g := G) (u := fun t => u t-ξ) (v := fun t => v t-ξ)
    hr hM hr' hMr hG hGn hGb (huv.mono fun t ⟨hu,hv,hn⟩ => ⟨hu,hv,fun e => hn (sub_left_inj.mp e)⟩)
  apply H.congr
  intro t; dsimp [G]; rw [deriv_comp_const_add]; simp [sub_sub_sub_cancel_right]

open Classical in
/-- One residue fiber of genuine labels in affine sheet coordinates.
Each label is assigned a member of an ordinary bank at each time; equal
functions represent the same sheet.  Cover numbers need not be attained with
the same bank from one time to another. -/
structure SheetFiber {I : Type*} [Fintype I]
    (F : Fin a → Fin b → ℂ → ℂ) (f : I → ℂ → ℂ) (α β l : ℂ → ℂ)
    (m : I → ℤ) (c ξ : ℂ) (s : ℤ) (B : ℕ) where
  r : ℝ
  rpos : 0 < r
  N : ℤ
  Nnonneg : 0 ≤ N
  G : ℂ → I → ℂ → ℂ
  card : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Finset.univ.image (G t)).card ≤ B
  hd : ∀ i, ∀ᶠ t in 𝓝[≠] (0:ℂ), DifferentiableOn ℂ (G t i) (ball ξ r)
  bounds : ∀ i, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z∈ball ξ r,
    ‖t‖^N ≤ ‖deriv (G t i) z‖ ∧ ‖deriv (G t i) z‖ ≤ ‖t‖^(-N)
  root : ∀ i, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z ∈ ball ξ r,
    (ShellFaces.box (fun i j => F i j t)).evalEval (α t + t^s*z) (β t+t^s*G t i z) = 0
  val : ∀ i, ∀ᶠ t in 𝓝[≠] (0:ℂ),
    β t+t^s*G t i ((f i t-α t)/t^s) = l t*t*deriv (f i) t
  slope : ∀ i, Tendsto (fun t : ℂ => deriv (G t i) ((f i t-α t)/t^s)) (𝓝[≠] 0) (𝓝 (c*m i))

/-- At a single fixed `(α,s,ξ)`, a set of representatives of DIFFERENT
`h`-balls has at most as many labels as there are sheets.  No prior stability
of the sheet assignment or separation lower bound between horizontal labels. -/
theorem sheetFiber_card {I : Type*} [Fintype I] {f : I → ℂ → ℂ} {α β l : ℂ → ℂ}
    {m : I → ℤ} {c ξ : ℂ} {s h : ℤ} {B : ℕ}
    (D : SheetFiber F f α β l m c ξ s B) (hc : c ≠ 0)
    (hl : Tendsto l (𝓝[≠] 0) (𝓝 c)) (hα : MeromorphicAt α 0) (hf : ∀ i, MeromorphicAt (f i) 0)
    (ho : ∀ i, meromorphicOrderAt (f i-α) 0 = s)
    (hξ : ∀ i, meromorphicTrailingCoeffAt (f i-α) 0 = ξ)
    (hm : ∀ i, h ≤ m i)
    (hsep : ∀ i j, i ≠ j → meromorphicOrderAt (f i-f j) 0 < h) :
    Fintype.card I ≤ B := by
  classical
  let x := fun (i : I) (t : ℂ) => (f i t-α t)/t^s
  let y := fun (i : I) (t : ℂ) => (l t*t*deriv (f i) t-β t)/t^s
  have hxy (i : I) : ∀ᶠ t in 𝓝[≠] (0:ℂ), D.G t i (x i t) = y i t := by
    filter_upwards [D.val i, self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)] with t ht ht₀
    dsimp [y,x]; apply (eq_div_iff (zpow_ne_zero _ (show t ≠ 0 from ht₀))).2; linear_combination ht
  have hxlim (i : I) : Tendsto (x i) (𝓝[≠] 0) (𝓝 ξ) := by
    simpa only [x,Pi.sub_apply,← hξ i] using ShellPunctures.normalized_limit ((hf i).sub hα) (ho i)
  have hx (i : I) : ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖x i t-ξ‖ ≤ C*‖t‖ := by
    simpa only [x,Pi.sub_apply,← hξ i] using ShellPunctures.normalized_rate ((hf i).sub hα) (ho i)
  have hgs (i j : I) (hij : i ≠ j) : ∀ᶠ t in 𝓝[≠] (0:ℂ), D.G t i ≠ D.G t j := by
    have hsp := hsep i j hij
    have htop := ne_top_of_lt hsp
    let k := (meromorphicOrderAt (f i-f j) 0).untop₀
    have hk : meromorphicOrderAt (f i-f j) 0 = k := (WithTop.coe_untop₀_of_ne_top htop).symm
    have hkh : k < h := by simpa only [hk,WithTop.coe_lt_coe] using hsp
    have hxne : ∀ᶠ t in 𝓝[≠] (0:ℂ), x i t ≠ x j t := by
      have hs := ((hf i).sub (hf j)).meromorphicTrailingCoeffAt_ne_zero htop
      have hn := (ShellPunctures.normalized_limit ((hf i).sub (hf j)) hk).eventually_ne hs
      filter_upwards [hn,self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)] with t ht ht₀
      intro he; have h0 : t^s ≠ 0 := zpow_ne_zero _ (show t ≠ 0 from ht₀)
      have hdiv := (div_left_inj' h0).mp he
      have hfv : f i t = f j t := sub_left_inj.mp hdiv
      simp [hfv] at ht
    obtain ⟨A,hA⟩ := hx i; obtain ⟨B',hB⟩ := hx j
    have hsec := secant_at_centred (g := fun t => D.G t j) (u := x i) (v := x j) (A := max A B') D.rpos D.Nnonneg (D.hd j)
      (D.bounds j) (by
        filter_upwards [hxne,hA,hB] with t he ha hb
        exact ⟨ha.trans ((mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))),
          hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)),he⟩)
    have hden : ∀ᶠ t in 𝓝[≠] (0:ℂ), deriv (D.G t j) (x j t) ≠ 0 := by
      filter_upwards [D.bounds j,(hxlim j).eventually (ball_mem_nhds ξ D.rpos),
        self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)] with t hb hz hn
      apply norm_pos_iff.mp
      exact (zpow_pos (norm_pos_iff.mpr (show t ≠ 0 from hn)) _).trans_le (hb _ hz).1
    have hsl : Tendsto (fun t => (D.G t j (x i t) - D.G t j (x j t))/(x i t-x j t)) (𝓝[≠] 0) (𝓝 (c*m j)) := by
      have h' := hsec.mul (D.slope j)
      rw [one_mul] at h'
      apply h'.congr'; filter_upwards [hden] with t ht; exact div_mul_cancel₀ _ ht
    have ht : Tendsto (fun t => (y i t - y j t)/(x i t-x j t)) (𝓝[≠] 0) (𝓝 (c*k)) := by
      apply (euler_difference (hf i) (hf j) hk hl).congr'
      filter_upwards [self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)] with t hne
      dsimp [x,y]; rw [← sub_div,← sub_div,div_div_div_cancel_right₀ (zpow_ne_zero s (show t ≠ 0 from hne)) _ _]
      simp
    have hdiff : c*(k:ℂ) ≠ c*(m j:ℂ) := by
      exact mul_right_injective₀ hc |>.ne (by exact_mod_cast (hkh.trans_le (hm j)).ne)
    have hjump := (ht.sub hsl).eventually_ne (sub_ne_zero.mpr hdiff)
    filter_upwards [hxy i,hxy j,hjump] with t h₁ h₂ hj he
    rw [he] at h₁
    simp [h₁,h₂] at hj
  have hAll : ∀ᶠ t in 𝓝[≠] (0:ℂ), Function.Injective (D.G t) := by
    have hPair (i j : I) : ∀ᶠ t in 𝓝[≠] (0:ℂ), D.G t i = D.G t j → i = j := by
      by_cases hij : i=j
      · exact .of_forall fun _ _ => hij
      · exact (hgs i j hij).mono fun _ ht he => (ht he).elim
    exact (eventually_all.mpr fun i => eventually_all.mpr fun j => hPair i j).mono fun _ H i j => H i j
  obtain ⟨t,ht,hc⟩ := (hAll.and D.card).exists
  simpa [Finset.card_image_of_injective _ ht] using hc

/-- Every occupied side direction is an actual nonzero root of the canonical
first residual used in the Newton count (not just a root of the unsaturated
face equation). -/
theorem sheetFiber_residual {I : Type*} [Fintype I] {f : I → ℂ → ℂ} {α β l : ℂ → ℂ}
    {m : I → ℤ} {c ξ : ℂ} {s M : ℤ} {B : ℕ} (i : I)
    (D : SheetFiber F f α β l m c ξ s B) (ha : 0 < a) (hb : 0 < b)
    (hF : ∀ i j, MeromorphicAt (F i j) 0)
    (hc : c ≠ 0) (hl : Tendsto l (𝓝[≠] 0) (𝓝 c))
    (hα : MeromorphicAt α 0) (hβ : MeromorphicAt β 0) (hf : MeromorphicAt (f i) 0)
    (heβ : ∀ᶠ t in 𝓝[≠] (0:ℂ), β t = l t*t*deriv α t)
    (ho : meromorphicOrderAt (f i-α) 0 = s)
    (hξ : meromorphicTrailingCoeffAt (f i-α) 0 = ξ)
    (hM : Supporting (translate F α β) s M) (hs : s < m i) :
    let q := translate F α β
    ξ ≠ 0 ∧ (NewtonPackets.firstResidual
      (NewtonPackets.facePoly (indices q) (height q) s (row q)) (c*s)).eval ξ = 0 := by
  dsimp only
  let q := translate F α β
  obtain ⟨j,R,hfac,hR⟩ := firstResidual_factor (facePoly q s M) (c*s)
    (face_ne_zero _ hM (translate_meromorphic F hF hα hβ))
  have hm : c*(m i:ℂ) ≠ c*(s:ℂ) := (mul_right_injective₀ hc).ne (by exact_mod_cast hs.ne')
  refine ⟨hξ ▸ (hf.sub hα).meromorphicTrailingCoeffAt_ne_zero (by simp [ho]),?_⟩
  rw [← face_swap _ hM,← hR,← hξ]
  apply witness_residual F (g := fun t z => β t+t^s*D.G t i z) ha hb hF hf hα hβ heβ ho hl hM hfac D.rpos
  · simp only [hξ]; exact (D.hd i).mono fun t ht => (ht.const_mul (t^s)).const_add (β t)
  · simpa only [hξ] using D.root i
  · exact D.val i
  · apply (D.slope i).congr'
    filter_upwards [self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)] with t ht
    rw [deriv_const_add,deriv_const_mul_field,mul_div_cancel_left₀ _ (zpow_ne_zero _ (show t ≠ 0 from ht))]
  · exact hm

/-- The analytic bank input only requires charts for finite nonempty subsets
with one common nearest anchor, depth and leading residue. It imposes no
conditions on coincidences or separations between different chart choices. -/
def SideCharts {I : Type*} (A : Finset I) (f : I → ℂ → ℂ) (α β l : ℂ → ℂ)
    (m : I → ℤ) (c : ℂ) (h : ℤ) (B : ℕ) : Prop :=
  ∀ (s : ℤ) (ξ : ℂ) (V : Finset I), V ⊆ A → V.Nonempty → s < h →
    (∀ i ∈ V, meromorphicOrderAt (f i-α) 0 = s ∧ meromorphicTrailingCoeffAt (f i-α) 0 = ξ) →
    Nonempty (SheetFiber F (fun i : V => f i.val) α β l (fun i : V => m i.val) c ξ s B)

/-- Count actual representatives of different `h`-balls around a single
puncture. The side directions and their Newton support need not be supplied;
they are computed from the meromorphic arithmetic. -/
theorem local_anchor {I : Type*} (A : Finset I) {f : I → ℂ → ℂ} {α β l : ℂ → ℂ}
    {m : I → ℤ} {c : ℂ} {h : ℤ} {B : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : c≠0)
    (hF : ∀ i j, MeromorphicAt (F i j) 0)
    (hn : ∃ᶠ t in 𝓝[≠] (0:ℂ), ShellFaces.box (fun i j => F i j t) ≠ 0)
    (hl : Tendsto l (𝓝[≠] 0) (𝓝 c)) (hα : MeromorphicAt α 0) (hβ : MeromorphicAt β 0)
    (heβ : ∀ᶠ t in 𝓝[≠] (0:ℂ), β t = l t*t*deriv α t)
    (hf : ∀ i ∈ A, MeromorphicAt (f i) 0) (hm : ∀ i ∈ A, h ≤ m i)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i≠j → meromorphicOrderAt (f i-f j) 0 < h)
    (D : SideCharts F A f α β l m c h B) :
    A.card ≤ 1+B*(a+b-1) := by
  classical
  let deg := fun i => meromorphicOrderAt (f i-α) 0
  let lead := fun i => meromorphicTrailingCoeffAt (f i-α) 0
  let tag := fun i => if deg i < h then some ((deg i).untop₀,lead i) else none
  let S := A.image (fun i => (deg i).untop₀)
  let R := fun s : ℤ => (A.filter fun i => deg i = s ∧ s < h).image lead
  let V := fun (s : ℤ) (ξ : ℂ) => A.filter (fun i => tag i = some (s,ξ))
  let q := translate F α β
  have hq := active_translate (α := α) (β := β) F hn
  have htag (i : I) (s : ℤ) (ξ : ℂ) : tag i = some (s,ξ) ↔ deg i = s ∧ s < h ∧ lead i = ξ := by
    by_cases hi : deg i < (h:WithTop ℤ)
    · have hd := WithTop.coe_untop₀_of_ne_top (ne_top_of_lt hi)
      simp only [tag,if_pos hi,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨hs,he⟩; subst s; exact ⟨hd.symm,WithTop.coe_lt_coe.mp (hd ▸ hi),he⟩
      · rintro ⟨hs,-,he⟩; exact ⟨WithTop.coe_inj.mp (hd.trans hs),he⟩
    · rw [show tag i = none by simp [tag,hi]]
      simp only [reduceCtorEq,false_iff,not_and]
      intro hs hlt
      exact (hi (by simpa [hs] using hlt)).elim
  have hV (s : ℤ) (ξ : ℂ) (i : V s ξ) : i.val∈A ∧ deg i.val = s ∧ s < h ∧ lead i.val = ξ := by
    obtain ⟨hi,he⟩ := mem_filter.mp i.prop
    exact ⟨hi,(htag ..).mp he⟩
  have hVR {s : ℤ} {ξ : ℂ} (H : ξ∈R s) : (V s ξ).Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp H
    obtain ⟨hi,hd,hsh⟩ := mem_filter.mp hi
    exact ⟨i,mem_filter.mpr ⟨hi,(htag ..).2 ⟨hd,hsh,he⟩⟩⟩
  have hdata (s : ℤ) (ξ : ℂ) (H : ξ ∈ R s) :
      Nonempty (SheetFiber F (fun i : V s ξ => f i.val) α β l (fun i : V s ξ => m i.val) c ξ s B) := by
    obtain ⟨i,hi⟩ := hVR H
    exact D s ξ (V s ξ) (filter_subset ..) ⟨i,hi⟩ (hV s ξ ⟨i,hi⟩).2.2.1
      (fun j hj => ⟨(hV s ξ ⟨j,hj⟩).2.1,(hV s ξ ⟨j,hj⟩).2.2.2⟩)
  apply NewtonPackets.one_anchor A tag S R B (a+b-1)
  · refine NewtonPackets.face_residual_count (indices q) ?_ (height q) S (row q) (fun s => c*s) R _ ?_ ?_ ?_
    · obtain ⟨i,hi⟩ := hq; exact ⟨i,(mem_indices ..).2 ⟨i.isLt,(active_mem ..).1 hi⟩⟩
    · intro i hi; have hi := (mem_indices ..).1 hi |>.choose; omega
    · intro i hi; exact row_nonzero_of_mem q (translate_meromorphic F hF hα hβ) hi
    · intro s _ ξ hR
      obtain ⟨i,hi⟩ := hVR hR
      let k : V s ξ := ⟨i,hi⟩
      obtain ⟨hA,ho,hs,hξ⟩ := hV s ξ k
      obtain ⟨M,hM⟩ := exists_supporting q hq s
      exact sheetFiber_residual F k (hdata s ξ hR).some ha hb hF hc hl hα hβ (hf _ hA) heβ ho hξ hM (hs.trans_le (hm _ hA))
  · intro i hi s ξ hh
    obtain ⟨hd,hsh,he⟩ := (htag ..).mp hh
    have hdeg : (deg i).untop₀ = s := by simp [hd]
    exact ⟨Finset.mem_image.mpr ⟨i,hi,hdeg⟩, Finset.mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hd,hsh⟩,he⟩⟩
  · rw [Finset.card_le_one]; intro i hi j hj
    obtain ⟨hi,hg⟩ := mem_filter.mp hi; obtain ⟨hj,hh⟩ := mem_filter.mp hj
    by_contra he
    have hn (k : I) (ht : tag k = none) : (h:WithTop ℤ) ≤ deg k := by
      by_contra! hp; simp [tag,hp] at ht
    have h₁ := hn _ hg; have h₂ := hn _ hh
    have hu := meromorphicOrderAt_add ((hf i hi).sub hα) ((hf j hj).sub hα).neg
    rw [← meromorphicOrderAt_neg (f := f j - α),show (f i-α) + -(f j-α) = f i - f j by abel] at hu
    exact not_lt_of_ge ((le_min h₁ h₂).trans hu) (hsep i hi j hj he)
  · intro s _ ξ hR
    simpa [V,Fintype.card_coe] using sheetFiber_card F (hdata s ξ hR).some hc hl hα
      (fun i => hf _ (hV _ _ i).1) (fun i => (hV _ _ i).2.1) (fun i => (hV _ _ i).2.2.2)
      (fun i => hm _ (hV _ _ i).1) (fun i j hij => hsep _ (hV _ _ i).1 _ (hV _ _ j).1 (fun he => hij (Subtype.ext he)))

open Classical in
/-- All punctures at one place, one full-depth representative per label.
The sheets may be completely different between punctures, shells, and
residues. Their analytic constants do not enter the count. -/
theorem local_packets {I J : Type*} (A : Finset I) (C : Finset J) (anchor : I → J)
    {f : I → ℂ → ℂ} {α β : J → ℂ → ℂ} {l : ℂ → ℂ}
    {m : I → ℤ} {c : ℂ} {h : ℤ} {B : ℕ}
    (hanchor : ∀ i∈A, anchor i∈C) (ha : 0<a) (hb : 0<b) (hc : c≠0)
    (hF : ∀ i j, MeromorphicAt (F i j) 0)
    (hn : ∃ᶠ t in 𝓝[≠] (0:ℂ), ShellFaces.box (fun i j => F i j t) ≠ 0)
    (hl : Tendsto l (𝓝[≠] 0) (𝓝 c)) (hα : ∀ k∈C, MeromorphicAt (α k) 0)
    (hβ : ∀ k∈C, MeromorphicAt (β k) 0)
    (heβ : ∀ k∈C, ∀ᶠ t in 𝓝[≠] (0:ℂ), β k t = l t*t*deriv (α k) t)
    (hf : ∀ i∈A, MeromorphicAt (f i) 0) (hm : ∀ i∈A, h ≤ m i)
    (hsep : ∀ i∈A, ∀ j∈A, i≠j → meromorphicOrderAt (f i-f j) 0 < h)
    (D : ∀ k∈C, SideCharts F (A.filter (fun i => anchor i=k)) f (α k) (β k) l m c h B) :
    A.card ≤ (1+B*(a+b-1))*C.card := by
  classical
  apply card_le_mul_card_image_of_maps_to hanchor
  intro k hk
  exact local_anchor F _ ha hb hc hF hn hl (hα _ hk) (hβ _ hk) (heβ _ hk)
    (fun _ hi => hf _ (mem_filter.mp hi).1) (fun _ hi => hm _ (mem_filter.mp hi).1)
    (fun _ hi _ hj => hsep _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1) (D _ hk)

end
end Erdos104.ShellPacketLocal
