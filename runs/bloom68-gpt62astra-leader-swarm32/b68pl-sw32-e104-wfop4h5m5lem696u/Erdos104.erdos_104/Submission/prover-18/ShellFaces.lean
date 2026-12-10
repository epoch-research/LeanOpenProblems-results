import Submission.ShellResidual
import Submission.ShellPunctures

/-! # Newton faces of ordinary complex meromorphic shell charts

Normalize the two-variable equation on a shell `W = α + t^s x`,
`U = β + (W-α)y`.  The surviving coefficients are precisely the first
coefficients on the face with weight `s`. The primitives of the active rows
are independent of `s`, even when some entire coefficient rows vanish.
-/

namespace Erdos104.ShellFaces

open Filter Polynomial Finset Set Metric
open scoped Topology

noncomputable section

/-- Leading coefficient on layer `k`, with all later coefficients set to zero.
Only intended when `k` is a lower bound for the order. -/
def onLayer (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  if meromorphicOrderAt f 0 = k then meromorphicTrailingCoeffAt f 0 else 0

/-- Coefficientwise specialisation after normalization by a pole or zero. -/
theorem layer_limit {f : ℂ → ℂ} {k : ℤ} (hf : MeromorphicAt f 0)
    (hord : (k : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    Tendsto (fun t : ℂ => f t / t^k) (𝓝[≠] 0) (𝓝 (onLayer f k)) := by
  classical
  by_cases h : meromorphicOrderAt f 0 = k
  · simpa [onLayer,h] using ShellPunctures.normalized_limit hf h
  rw [onLayer,if_neg h]
  by_cases hz : meromorphicOrderAt f 0 = ⊤
  · apply tendsto_const_nhds.congr'
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with t ht
    simp [ht]
  let m := (meromorphicOrderAt f 0).untop₀
  have hm : meromorphicOrderAt f 0 = m := (WithTop.coe_untop₀_of_ne_top hz).symm
  have hk : k < m := by exact_mod_cast (lt_of_le_of_ne hord (Ne.symm h)).trans_eq hm
  have hzpow : Tendsto (fun t : ℂ => t ^ (m-k)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_zpow _ (sub_ne_zero.mpr hk.ne')] using
      ((continuousAt_zpow₀ (0:ℂ) (m-k) (.inr (by omega))).tendsto.mono_left nhdsWithin_le_nhds)
  have hl := (ShellPunctures.normalized_limit hf hm).mul hzpow
  rw [mul_zero] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)] with t ht
  have ht' : t ≠ 0 := ht
  rw [zpow_sub₀ ht']; field_simp

/-- Bivariate polynomial with a rectangular coefficient table. The first index
is the exponent of the horizontal variable (inner polynomial), the second that
of the slope variable (outer polynomial). -/
def box {a b : ℕ} (u : Fin a → Fin b → ℂ) : ℂ[X][X] :=
  ofFn b (fun j => ofFn a (fun i => u i j))

lemma box_coeff {a b : ℕ} (u : Fin a → Fin b → ℂ) (i : Fin a) (j : Fin b) :
    ((box u).coeff j).coeff i = u i j := by simp [box,j.isLt,i.isLt]

lemma box_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : Fin a → Fin b → ℂ) :
    ShellResidual.InBox (box u) a b := by
  refine ⟨ofFn_natDegree_lt hb _,fun j => ?_⟩
  by_cases hj : j < b
  · simp only [box,ofFn_coeff_eq_val_of_lt _ hj]; exact ofFn_natDegree_lt ha _
  · simp [box,Nat.le_of_not_lt hj,ha]

lemma box_eval {a b : ℕ} (u : Fin a → Fin b → ℂ) (x y : ℂ) :
    (box u).evalEval x y = ∑ j, ∑ i, u i j * x^(i:ℕ) * y^(j:ℕ) := by
  rw [← eval₂_evalRingHom]
  simp only [box,ofFn_eq_sum_monomial,eval₂_finsetSum,eval₂_monomial,
    coe_evalRingHom,eval_finsetSum,eval_monomial,sum_mul]

variable {a b : ℕ} (F : Fin a → Fin b → ℂ → ℂ)

/-- Gauss order in the coefficients of the `i`-th row. -/
def rowOrd (i : Fin a) := univ.inf (fun j : Fin b => meromorphicOrderAt (F i j) 0)

def rowActive (i : Fin a) : Prop := rowOrd F i ≠ ⊤

/-- The integer row height, used only on active rows. -/
def rowHt (i : Fin a) : ℤ := (rowOrd F i).untop₀

/-- The primitive initial polynomial in the slope variable of a row. -/
def initialRow (i : Fin a) : ℂ[X] := ofFn b (fun j => onLayer (F i j) (rowHt F i))

theorem rowOrd_le (i : Fin a) (j : Fin b) : rowOrd F i ≤ meromorphicOrderAt (F i j) 0 :=
  inf_le (mem_univ j)

private lemma ht_eq (i : Fin a) (hi : rowActive F i) : (rowHt F i : WithTop ℤ) = rowOrd F i :=
  WithTop.coe_untop₀_of_ne_top hi

lemma initialRow_ne_zero (i : Fin a) (hi : rowActive F i) (hF : ∀ i j, MeromorphicAt (F i j) 0) :
    initialRow F i ≠ 0 := by
  classical
  have hne : (univ : Finset (Fin b)).Nonempty := by
    by_contra! hn
    exact hi (by simp [rowOrd,hn])
  obtain ⟨j, -, hj⟩ := exists_min_image univ (fun j => meromorphicOrderAt (F i j) 0) hne
  have ho : meromorphicOrderAt (F i j) 0 = ↑(rowHt F i) := by
    rw [ht_eq F i hi]; exact le_antisymm (Finset.le_inf hj) (rowOrd_le F i j)
  intro h
  have hz := congrArg (fun p : ℂ[X] => p.coeff j) h
  simp only [initialRow,ofFn_coeff_eq_val_of_lt _ j.isLt, coeff_zero,onLayer,ho,if_true] at hz
  exact (hF i j).meromorphicTrailingCoeffAt_ne_zero (by simp [ho]) hz

/-- Newton face is chosen among **active** horizontal indices, independent of
the meromorphic representatives at the puncture itself. -/
def activeIndices : Finset (Fin a) := by classical exact univ.filter (rowActive F)

def faceIndices (s M : ℤ) : Finset (Fin a) :=
  (activeIndices F).filter (fun i => rowHt F i + (i.1 : ℤ)*s = M)

/-- `M` is the supporting-line intercept at slope `s`. -/
structure Supporting (s M : ℤ) : Prop where
  nonempty : (faceIndices F s M).Nonempty
  le_of_active : ∀ i, rowActive F i → M ≤ rowHt F i + (i.1 : ℤ)*s

lemma active_mem (i : Fin a) : i ∈ activeIndices F ↔ rowActive F i := by classical simp [activeIndices]

lemma face_mem (i : Fin a) (s M : ℤ) : i ∈ faceIndices F s M ↔ rowActive F i ∧ rowHt F i + (i.1:ℤ)*s=M := by
  simp [faceIndices,active_mem]

lemma exists_supporting (hne : (activeIndices F).Nonempty) (s : ℤ) : ∃ M, Supporting F s M := by
  obtain ⟨r,hr,hle⟩ := exists_min_image _ (fun i : Fin a => rowHt F i + (i.1:ℤ)*s) hne
  exact ⟨_,⟨⟨r,(face_mem F r _ _).2 ⟨(active_mem _ _).1 hr,rfl⟩⟩,
    fun i hi => hle _ ((active_mem _ _).2 hi)⟩⟩

/-- Reduction at weight `s`, carried exactly by the primitive rows on its face. -/
def facePoly (s M : ℤ) := box (b := b) (fun i j =>
  if i ∈ faceIndices F s M then (initialRow F i).coeff j else 0)

/-- Actual normalized ordinary polynomials. Division by a power of `t`
is deliberately total; the value at `t=0` is unused. -/
def scaledPoly (s M : ℤ) (t : ℂ) := box (fun i j => F i j t / t^(M-(i.1:ℤ)*s))

theorem face_ne_zero {s M : ℤ} (hs : Supporting F s M) (hF : ∀ i j, MeromorphicAt (F i j) 0) :
    facePoly F s M ≠ 0 := by
  obtain ⟨i,hi⟩ := hs.nonempty
  intro he
  apply initialRow_ne_zero F i ((face_mem ..).mp hi).1 hF
  ext j
  by_cases hj : j < b
  · have h := congrArg (fun p : ℂ[X][X] => (p.coeff j).coeff (i : ℕ)) he
    change ((box _).coeff (⟨j,hj⟩ : Fin b)).coeff (i : ℕ) = _ at h
    simpa only [box,ofFn_coeff_eq_val_of_lt _ hj,ofFn_coeff_eq_val_of_lt _ i.isLt,if_pos hi,coeff_zero] using h
  · simp [initialRow,Nat.le_of_not_lt hj]

/-- The coefficients of the normalized polynomials converge to the actual lower
Newton face.  All coefficients off the face tend to zero, including rows which
are the zero germ. -/
theorem scaled_limit {s M : ℤ} (hS : Supporting F s M) (hF : ∀ i j, MeromorphicAt (F i j) 0)
    (i : Fin a) (j : Fin b) :
    Tendsto (fun t => ((scaledPoly F s M t).coeff j).coeff i) (𝓝[≠] 0)
      (𝓝 (((facePoly F s M).coeff j).coeff i)) := by
  classical
  simp only [scaledPoly,facePoly,box_coeff]
  let k := M-(i.1:ℤ)*s
  have hkrow : (↑k : WithTop ℤ) ≤ rowOrd F i := by
    by_cases ha : rowActive F i
    · rw [← ht_eq F i ha,WithTop.coe_le_coe]; have := hS.le_of_active i ha; dsimp [k]; omega
    · simp [rowActive] at ha; simp [ha]
  have hlim := layer_limit (hF i j) (hkrow.trans (rowOrd_le F i j))
  by_cases hi : i ∈ faceIndices F s M
  · rw [if_pos hi,initialRow,ofFn_coeff_eq_val_of_lt _ j.isLt]
    have h := ((face_mem ..).mp hi).2
    simpa only [k,show M - (i.1:ℤ)*s = rowHt F i by omega] using hlim
  · rw [if_neg hi]
    have hkr : (↑k : WithTop ℤ) ≠ rowOrd F i := by
      intro h
      have ha : rowActive F i := by simp [rowActive,← h]
      have hp := (h.trans (ht_eq F i ha).symm)
      exact hi ((face_mem ..).2 ⟨ha, by rw [WithTop.coe_inj] at hp; dsimp [k] at hp; omega⟩)
    simpa only [onLayer,if_neg ((lt_of_le_of_ne hkrow hkr).trans_le (rowOrd_le F i j)).ne'] using hlim

/-- Recover an ordinary univariate polynomial of degree less than `k` by finite
synthesis, even if it vanishes identically. -/
lemma sum_coeff_fin {p : ℂ[X]} {k : ℕ} (hp : p.natDegree < k) (z : ℂ) :
    ∑ i : Fin k, p.coeff i * z^(i:ℕ) = p.eval z := by
  have ht := congrArg (eval z) (ofFn_comp_toFn_eq_id_of_natDegree_lt hp)
  simpa only [ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,toFn,LinearMap.pi_apply,lcoeff_apply] using ht

private lemma interchange {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (G : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ c, ∑ d, ∑ a, ∑ b, G a b c d := by
  rw [Finset.sum_comm_cycle]
  exact sum_congr rfl (fun c _ => Finset.sum_comm_cycle)

/-- Coefficients of `P(α + X, β + XY)`. This explicit bidegree-rectangular
form also certifies meromorphic dependence on the parameter. -/
def translate (α β : ℂ → ℂ) (u : Fin (a+b)) (v : Fin b) (t : ℂ) : ℂ :=
  ∑ k : Fin b, ∑ i : Fin a, F i k t *
    (((X + C (α t))^(i:ℕ) * X^(v:ℕ)).coeff u) * (((X+C (β t))^(k:ℕ)).coeff v)

theorem translate_meromorphic (hF : ∀ i j, MeromorphicAt (F i j) 0) {α β : ℂ → ℂ}
    (hα : MeromorphicAt α 0) (hβ : MeromorphicAt β 0) (u : Fin (a+b)) (v : Fin b) :
    MeromorphicAt (translate F α β u v) 0 := by
  unfold translate
  apply MeromorphicAt.fun_sum
  intro k _
  apply MeromorphicAt.fun_sum
  intro i _
  simp only [coeff_mul_X_pow',coeff_X_add_C_pow]
  split_ifs <;> fun_prop

/-- The translated table realizes the specified affine shear for every `t`,
including special fibers where the original equation drops degree. -/
theorem translate_eval (α β : ℂ → ℂ) (t x y : ℂ) :
    (box (fun u v => translate F α β u v t)).evalEval x y =
      (box (fun i j => F i j t)).evalEval (α t + x) (β t + x*y) := by
  rw [box_eval,box_eval]
  simp only [translate,sum_mul]
  rw [interchange]
  refine sum_congr rfl (fun k _ => sum_congr rfl fun i _ => ?_)
  let S := fun v : Fin b => (X+C (α t))^(i:ℕ) * X^(v:ℕ)
  let p : ℂ[X] := (X+C (β t))^(k:ℕ)
  have hS (v : Fin b) : (S v).natDegree < a+b := by
    exact (natDegree_mul_le ..).trans_lt (by simp; omega)
  have hR (v : Fin b) :
      ∑ u : Fin (a+b), F i k t * (S v).coeff u * p.coeff v * x^(u:ℕ) * y^(v:ℕ) =
        (F i k t * (α t+x)^(i:ℕ)) * (p.coeff v * (x*y)^(v:ℕ)) := by
    calc _ = (F i k t * p.coeff v * y^(v:ℕ)) * ∑ u : Fin (a+b), (S v).coeff u * x^(u:ℕ) := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
         _ = _ := by rw [sum_coeff_fin (hS v)]; simp [S,mul_pow]; ring
  change (∑ v : Fin b, ∑ u : Fin (a+b), F i k t * (S v).coeff u * p.coeff v * x^(u:ℕ) * y^(v:ℕ)) = _
  simp_rw [hR]
  rw [← mul_sum,sum_coeff_fin (show p.natDegree < b by simp [p])]
  simp [p,add_comm (β t)]

/-- The original polynomial is recovered from any generic shear chart: a
chart identically zero cannot represent a nonzero ordinary polynomial. -/
lemma eq_zero_of_shear (p : ℂ[X][X]) (α β : ℂ)
    (h : ∀ x y, p.evalEval (α+x) (β+x*y) = 0) : p = 0 := by
  classical
  have hp (w : ℂ) (hw : w ≠ α) : p.map (evalRingHom w) = 0 := by
    apply Polynomial.funext
    intro z
    rw [eval_zero,eval_map,eval₂_evalRingHom]
    have := h (w-α) ((z-β)/(w-α))
    simpa [sub_ne_zero.mpr hw,mul_div_cancel₀] using this
  ext1 j
  simp only [coeff_zero]
  apply eq_zero_of_infinite_isRoot
  apply ((Set.finite_singleton α).infinite_compl).mono
  intro w hw
  have hh := congrArg (fun q : ℂ[X] => q.coeff j) (hp w hw)
  simpa [IsRoot] using hh

/-- A generically nonzero input polynomial gives a table with a certified
nonempty set of horizontal rows, even if poles cancel after translation. -/
theorem active_translate {α β : ℂ → ℂ}
    (hn : ∃ᶠ t : ℂ in 𝓝[≠] 0, box (fun i j => F i j t) ≠ 0) :
    (activeIndices (translate F α β)).Nonempty := by
  classical
  by_contra h
  have hz : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ i j, translate F α β i j t = 0 := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    apply meromorphicOrderAt_eq_top_iff.mp
    have hi : ¬ rowActive (translate F α β) i := fun hi => h ⟨i,(active_mem ..).2 hi⟩
    have ht : rowOrd (translate F α β) i = ⊤ := Classical.not_not.mp hi
    simpa only [ht,top_le_iff] using rowOrd_le (translate F α β) i j
  obtain ⟨t,ht,he⟩ := (hn.and_eventually hz).exists
  apply ht
  apply eq_zero_of_shear _ (α t) (β t)
  intro x y
  rw [← translate_eval F α β t x y,box_eval]
  simp [he]

/-- Actual weighted normalization is multiplication by `t⁻ᴹ` after the horizontal
substitution. -/
theorem scaled_eval (s M : ℤ) {t : ℂ} (ht : t ≠ 0) (x y : ℂ) :
    (scaledPoly F s M t).evalEval x y = (box (fun i j => F i j t)).evalEval (t^s*x) y / t^M := by
  rw [scaledPoly,box_eval,box_eval]
  simp only [sum_div,mul_pow]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [zpow_sub₀ ht,mul_comm (i.1:ℤ) s,zpow_mul,zpow_natCast]
  field_simp

/-- Realization of meromorphic contact order as an ordinary secant limit for
the Euler operator.  The integer may be zero or negative. -/
theorem euler_limit {g : ℂ → ℂ} {n : ℤ} (hg : MeromorphicAt g 0)
    (hn : meromorphicOrderAt g 0 = n) :
    Tendsto (fun t : ℂ => t * deriv g t / g t) (𝓝[≠] 0) (𝓝 (n:ℂ)) := by
  obtain ⟨u,hu,h0,he⟩ := (meromorphicOrderAt_eq_int_iff hg).mp hn
  have he' : g =ᶠ[𝓝[≠] 0] (fun t : ℂ => t^n * u t) := by simpa [EventuallyEq,smul_eq_mul] using he
  have hglog := logDeriv_congr_nhdsNE he'
  have hlu : ContinuousAt (logDeriv u) 0 := hu.deriv.continuousAt.div hu.continuousAt h0
  have hl := (tendsto_const_nhds (x := (n:ℂ)) (f := 𝓝[≠] (0:ℂ))).add
    (((continuousAt_id (x := (0:ℂ))).tendsto.mono_left nhdsWithin_le_nhds).mul
      (hlu.tendsto.mono_left nhdsWithin_le_nhds))
  simp only [id_eq,zero_mul,add_zero] at hl
  apply hl.congr'
  filter_upwards [hglog,hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hu.continuousAt.eventually_ne h0 |>.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)] with t he ht hu' ht'
  have ht₀ : t ≠ 0 := ht'
  rw [logDeriv_mul (f := fun z : ℂ => z^n) (g := u) t (zpow_ne_zero n ht₀) hu' (hasDerivAt_zpow n t (.inl ht₀)).differentiableAt
    ht.differentiableAt,logDeriv_zpow] at he
  change (n:ℂ) + t * logDeriv u t = _
  rw [mul_div_assoc,← logDeriv_apply,he,mul_add,mul_div_cancel₀ _ ht₀]

/-- The affine frame and the sites use the same local vector field. In a
ramified place, `l(t) → c` allows `c=1/e`, so the limiting slope is `n/e`. -/
theorem euler_difference {f α l : ℂ → ℂ} {n : ℤ} {c : ℂ} (hf : MeromorphicAt f 0)
    (hα : MeromorphicAt α 0) (hn : meromorphicOrderAt (f-α) 0 = n)
    (hl : Tendsto l (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun t : ℂ => (l t*t*deriv f t - l t*t*deriv α t)/(f t-α t))
      (𝓝[≠] 0) (𝓝 (c*n)) := by
  have hm := hl.mul (euler_limit (hf.sub hα) hn)
  apply hm.congr'
  filter_upwards [hf.eventually_analyticAt,hα.eventually_analyticAt] with t hft hαt
  rw [deriv_sub hft.differentiableAt hαt.differentiableAt]
  simp [Pi.sub_apply]; ring

/-- A sheet written as `U = β + c z T(z)` has ordinary slope `U'/c` in
coordinates `W=α+c z`. -/
private lemma scaled_sheet_deriv {g : ℂ → ℂ} {z β c : ℂ} (hg : DifferentiableAt ℂ g z)
    (hz : z ≠ 0) (hc : c ≠ 0) :
    (g z - β)/(c*z) + z*deriv (fun x : ℂ => (g x - β)/(c*x)) z = deriv g z / c := by
  have h := ((hg.hasDerivAt.sub_const β).div ((hasDerivAt_id z).const_mul c) (mul_ne_zero hc hz)).deriv
  change deriv (fun x : ℂ => (g x - β)/(c*x)) z = _ at h
  rw [h]; simp only [id_eq,mul_one]
  field_simp; ring

/-- The actual Newton-face obstruction on a meromorphic shell. Inputs are a
holomorphic sheet of the *original* equation in the `x` chart, the meromorphic
Euler height of one label, and the limiting implicit slope. The output
uses only the surviving primitive rows and the residue of the horizontal
label. It applies also after ramification (`c=1/e`), and does not require a
nonzero specialization of the face on the whole line `y=c*s`. -/
theorem witness_residual {f α l β : ℂ → ℂ} {g : ℂ → ℂ → ℂ} {s M : ℤ} {c m : ℂ}
    {R : ℂ[X][X]} {j : ℕ} {r₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hF : ∀ i j, MeromorphicAt (F i j) 0)
    (hf : MeromorphicAt f 0) (hα : MeromorphicAt α 0) (hβ : MeromorphicAt β 0)
    (hβe : ∀ᶠ t : ℂ in 𝓝[≠] 0, β t = l t*t*deriv α t)
    (ho : meromorphicOrderAt (f-α) 0 = s) (hl : Tendsto l (𝓝[≠] 0) (𝓝 c))
    (hS : Supporting (translate F α β) s M)
    (hfac : facePoly (translate F α β) s M = (X - CC (c*s))^j * R)
    (hr₀ : 0 < r₀)
    (hdisc : ∀ᶠ t : ℂ in 𝓝[≠] 0, DifferentiableOn ℂ (g t) (ball (meromorphicTrailingCoeffAt (f-α) 0) r₀))
    (hroot : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ z ∈ ball (meromorphicTrailingCoeffAt (f-α) 0) r₀,
      (box (fun i j => F i j t)).evalEval (α t + t^s*z) (g t z) = 0)
    (hval : ∀ᶠ t : ℂ in 𝓝[≠] 0, g t ((f t-α t)/t^s) = l t*t*deriv f t)
    (hm : Tendsto (fun t : ℂ => deriv (g t) ((f t-α t)/t^s) / t^s) (𝓝[≠] 0) (𝓝 m))
    (hms : m ≠ c*s) : R.evalEval (meromorphicTrailingCoeffAt (f-α) 0) (c*s) = 0 := by
  let ξ := meromorphicTrailingCoeffAt (f-α) 0
  let q := translate F α β
  let x := fun t : ℂ => (f t-α t)/t^s
  let T := fun (t z : ℂ) => (g t z - β t)/(t^s*z)
  have hξ : ξ ≠ 0 := (hf.sub hα).meromorphicTrailingCoeffAt_ne_zero (by simp [ho])
  let r := min r₀ ‖ξ‖
  have hr : 0 < r := lt_min hr₀ (norm_pos_iff.mpr hξ)
  have hsub : ball ξ r ⊆ ball ξ r₀ := ball_subset_ball (min_le_left ..)
  have hne {z : ℂ} (hz : z ∈ ball ξ r) : z ≠ 0 := by
    intro he; subst z
    have hp : dist 0 ξ < r := mem_ball.mp hz
    rw [dist_zero_left] at hp
    exact (not_lt_of_ge (min_le_right r₀ ‖ξ‖)) hp
  have htne : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have hx : Tendsto x (𝓝[≠] 0) (𝓝 ξ) := ShellPunctures.normalized_limit (hf.sub hα) ho
  have hxmem := hx.eventually (ball_mem_nhds ξ hr)
  have htval : Tendsto (fun t => T t (x t)) (𝓝[≠] 0) (𝓝 (c*s)) := by
    apply (euler_difference hf hα ho hl).congr'
    filter_upwards [hβe,hval,htne] with t hb hv ht
    dsimp [T,x]; rw [hb,hv,mul_div_cancel₀ _ (zpow_ne_zero _ ht)]
  have hrst : Tendsto (fun t => T t (x t) + x t * deriv (T t) (x t)) (𝓝[≠] 0) (𝓝 m) := by
    apply hm.congr'
    filter_upwards [hdisc,htne,hxmem] with t hd hn hxt
    exact (scaled_sheet_deriv (hd.differentiableAt (isOpen_ball.mem_nhds (hsub hxt)))
      (hne hxt) (zpow_ne_zero _ hn)).symm
  apply ShellResidual.residual_zero (P := scaledPoly q s M) (a := a+b) (b := b)
    hr (box_bound (by omega) hb _) (.of_forall fun _ => box_bound (by omega) hb _) _ hfac _ _
    hx htval hrst hms
  · intro k hk i hi
    exact scaled_limit q hS (translate_meromorphic F hF hα hβ) ⟨i,hi⟩ ⟨k,hk⟩
  · filter_upwards [hdisc,htne] with t hd ht
    exact ((hd.mono hsub).sub_const _).div ((differentiable_const (c := t^s)).differentiableOn.mul differentiableOn_id)
      (fun z hz => mul_ne_zero (zpow_ne_zero _ ht) (hne hz))
  · filter_upwards [hroot,htne] with t hrt ht z hz
    rw [scaled_eval q _ _ ht,translate_eval]
    have htz := mul_ne_zero (zpow_ne_zero s ht) (hne hz)
    simp only [T,mul_div_cancel₀ _ htz,add_sub_cancel,hrt z (hsub hz),zero_div]

end
end Erdos104.ShellFaces
