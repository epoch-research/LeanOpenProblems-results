import Submission.Base

/-! # Conditional star estimates for rolling charts

The old-coordinate square-root interval bound still loses an entire prefix square-root even
with an upper endpoint from the next epoch. This file keeps that loss at the actual
`log L`, not at a coarser clock bound. The coarser bound is used only for remote epochs.
-/

namespace Erdos66.Roll.Star22
open Finset Real

variable {ι : Type*}

/-- Count only eligible keys, not the ambient graph vertex type. -/
theorem star_le_card (S : Finset ι) (f : ι → Key) (p : Key → ℝ)
    (w : ι → ℝ) (T : Finset Key) {W Q : ℝ} (hW : 0 ≤ W) (hQ : 0 ≤ Q)
    (hf : Set.InjOn f ↑S) (hw0 : ∀ i ∈ S, 0 ≤ w i)
    (hsupp : ∀ i ∈ S, w i ≠ 0 → f i ∈ T)
    (hw : ∀ i ∈ S, w i ≤ W) (hp : ∀ i ∈ T, p i ≤ Q) :
    (∑ i ∈ S, p (f i) * w i) ≤ (T.card : ℝ) * W * Q := by
  classical
  let R := S.filter (fun i => f i ∈ T)
  have hsub : R.image f ⊆ T := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2
  have hcardN : R.card ≤ T.card := by
    rw [← card_image_iff.mpr (hf.mono (show ↑R ⊆ (↑S : Set ι) from fun _ h => (mem_filter.mp h).1))]
    exact card_le_card hsub
  have hcard : (R.card : ℝ) ≤ T.card := by exact_mod_cast hcardN
  calc
    (∑ i ∈ S, p (f i) * w i) = ∑ i ∈ R, p (f i) * w i := by
      unfold R
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      by_cases h : f i ∈ T
      · simp [h]
      · have hwz : w i = 0 := by by_contra H; exact h (hsupp i hi H)
        simp [h, hwz]
    _ ≤ R.card • (Q * W) := by
      apply sum_le_card_nsmul
      intro i hi
      obtain ⟨hi, ht⟩ := mem_filter.mp hi
      exact (mul_le_mul_of_nonneg_right (hp _ ht) (hw0 _ hi)).trans
        (mul_le_mul_of_nonneg_left (hw _ hi) hQ)
    _ ≤ _ := by simpa [nsmul_eq_mul, mul_assoc, mul_comm Q W] using
                  mul_le_mul_of_nonneg_right hcard (mul_nonneg hQ hW)

/-- Moving one epoch up increases the old top quotient by at most `L^(1/4)`.
Thus its square-root branching factor is at most `2 exp((5/8) log L)`. -/
theorem sqrt_top_le {L X U : ℝ} (hL : 1 ≤ L) (hU : 0 < U)
    (hX : 0 < X) (hmesh : log X - log (U * L) ≤ log L / 4) :
    sqrt (X / U + 2) ≤ 2 * exp (5 * log L / 8) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have h0 : 0 ≤ log L := log_nonneg hL
  have hx : X / U ≤ exp (5 * log L / 4) := by
    apply (log_le_iff_le_exp (div_pos hX hU)).mp
    rw [log_div hX.ne' hU.ne']
    rw [log_mul hU.ne' hLp.ne'] at hmesh
    linarith
  have h1 : 1 ≤ exp (5 * log L / 4) := (one_le_exp_iff).mpr (by linarith)
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq (exp _), ← exp_add]
  rw [show 5 * log L / 8 + 5 * log L / 8 = 5 * log L / 4 by ring]
  nlinarith only [h1, hx]

/-- A projection into the lower prefix needs no upper-mesh loss. -/
theorem sqrt_lower_le {L l : ℝ} (hL : 1 ≤ L) (hl : 1 ≤ l) :
    sqrt (L / l) ≤ 2 * exp (5 * log L / 8) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have h0 : 0 ≤ log L := log_nonneg hL
  have hdl : L / l ≤ L := div_le_self hLp.le hl
  have hlx : L ≤ exp (5 * log L / 4) := (log_le_iff_le_exp hLp).mp (by linarith)
  have h1 : 0 < exp (5 * log L / 4) := exp_pos _
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq (exp _), ← exp_add]
  rw [show 5 * log L / 8 + 5 * log L / 8 = 5 * log L / 4 by ring]
  linarith

/-- A single local inequality. `C` is all tag, chart, and buffer overhead in the eligible
key count; `A` is the numerator of the actual clipped Bernoulli rate. -/
theorem star_decay {Z D W Q L C A B : ℝ} (hL : 0 < L)
    (hW : 0 ≤ W) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hs : Z ≤ D * W * Q) (hd : D ≤ C * B)
    (hb : B ≤ 2 * exp (5 * log L / 8)) (hq : Q ≤ A/L)
    (hcost : 2 * C * W * A ≤ exp (log L / 4)) :
    Z ≤ exp (- log L / 8) := by
  have hD' : D ≤ C * (2 * exp (5 * log L / 8)) := hd.trans
    (mul_le_mul_of_nonneg_left hb hC)
  calc
    Z ≤ D * W * Q := hs
    _ ≤ (C * (2 * exp (5 * log L / 8))) * W * (A / L) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hD' hW) hq hQ
        (mul_nonneg (mul_nonneg hC (by positivity)) hW)
    _ = (2 * C * W * A) * (exp (5 * log L / 8) / exp (log L)) := by
      rw [exp_log hL]; ring
    _ ≤ exp (log L / 4) * (exp (5 * log L / 8) / exp (log L)) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by rw [← exp_sub, ← exp_add]; congr 1; ring

/-- The costs can be supplied in separate pieces, as in tag and rate budgets. -/
theorem local_cost {R T W A L : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hC : 2 * R * W ≤ exp (log L / 8))
    (hTag : T ≤ exp (log L / 16)) (hWeight : A ≤ exp (log L / 16)) :
    2 * (R*T) * W * A ≤ exp (log L / 4) := by
  calc
    2 * (R*T) * W * A = (2 * R * W) * (T*A) := by ring
    _ ≤ exp (log L / 8) * (exp (log L / 16) * exp (log L / 16)) :=
      mul_le_mul hC (mul_le_mul hTag hWeight hA (exp_pos _).le) (mul_nonneg hT hA) (exp_pos _).le
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

/-- The stronger `L_r`-saving when transferred to a common remote threshold.
Requires only the coarse `m^(-1/8)` log lower margins at `r,s`, and two upper meshes.
Here `e` is the current `log N_t` and `er,es` are the endpoint `log N`. -/
theorem remote_margins {m e er er' es lr ls : ℝ} (hm : 1 ≤ m) (he : 0 ≤ e)
    (hs : e ≤ 2*es) (hr : er' ≤ 2*er) (hreach : ls ≤ er')
    (hls : m ^ (-(1:ℝ)/8) * es / 2 ≤ ls)
    (hlr : m ^ (-(1:ℝ)/8) * er / 2 ≤ lr) :
    e / (16*m) ≤ lr ∧ e / (16*m) ≤ ls := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  let g := m ^ (-(1:ℝ)/8)
  have hg : 0 ≤ g := (rpow_pos_of_pos hm0 _).le
  have hginv : m⁻¹ ≤ g := by
    rw [← Real.rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hm (by norm_num)
  have hg2inv : m⁻¹ ≤ g*g := by
    dsimp [g]; rw [← rpow_add hm0, ← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hm (by norm_num)
  change g * es / 2 ≤ ls at hls
  change g * er / 2 ≤ lr at hlr
  have hls' : g*e/4 ≤ ls := by nlinarith only [mul_le_mul_of_nonneg_left hs hg, hls]
  have her' : g*e/4 ≤ 2*er := hls'.trans (hreach.trans hr)
  constructor
  · have h : m⁻¹*e ≤ g*g*e := mul_le_mul_of_nonneg_right hg2inv he
    calc
      e/(16*m) = m⁻¹*e/16 := by ring
      _ ≤ lr := by nlinarith only [mul_le_mul_of_nonneg_left her' hg, hlr, h]
  · have h : m⁻¹*e ≤ g*e := mul_le_mul_of_nonneg_right hginv he
    calc
      e/(16*m) = m⁻¹*e/16 := by ring
      _ ≤ ls := by nlinarith only [mul_nonneg hg he, hls', h]

/-- Both conditional expectations can use the same clip threshold `ell / (128*m)`. -/
theorem remote_decay {m e l Z : ℝ} (hl : e/(16*m) ≤ l) (hZ : Z ≤ exp (-l / 8)) :
    Z ≤ exp (-(e/(128*m))) := by
  apply hZ.trans; apply exp_le_exp.mpr
  have h : e / (128*m) = (e / (16*m))/8 := by ring
  linarith

/-- The comparable-window estimate keeps the *actual* prefix log for low-entropy union. -/
theorem near_decay {l l' Z : ℝ} (hl : l ≤ 2*l') (hZ : Z ≤ exp (-l' / 8)) :
    Z ≤ exp (-l / 16) := hZ.trans (exp_le_exp.mpr (by linarith))

/-- The reciprocal loss after cancelling the new lower-prefix factor against the new
mask's rate. A square-root projection on the *lower* one-sided chart is not needed. -/
theorem star_linear {Z D W L L' C A : ℝ} (hL : 1 ≤ L) (hLp : 0 < L')
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hs : Z ≤ D * W * (A / L'))
    (hd : D ≤ C * (L' / L)) (hc : C * W * A ≤ exp (log L / 4)) :
    Z ≤ exp (- log L / 8) := by
  have hL0 := zero_lt_one.trans_le hL
  calc
    Z ≤ D * W * (A / L') := hs
    _ ≤ (C * (L' / L)) * W * (A / L') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hW) (div_nonneg hA hLp.le)
    _ = (C * W * A) / L := by field_simp
    _ ≤ exp (log L / 4) / exp (log L) := by
      rw [exp_log hL0]; exact div_le_div_of_nonneg_right hc hL0.le
    _ ≤ _ := by rw [← exp_sub]; apply exp_le_exp.mpr; linarith [log_nonneg hL]

/-- The fixed-round cost test for the doubly slow stage choice. `G d j` bounds all
geometry constants apart from the product of tags, which is controlled by the palette. -/
noncomputable def stageGood (G : ℕ → ℕ → ℝ) (d j : ℕ) (e : ℝ) : Prop :=
  1 ≤ e ∧ 2 * G d j * (2:ℝ)^d * sqrt (2*e+1) ≤ exp (e / (256*((d:ℝ)+1)))

theorem eventually_sqrt_exp (K b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x ∧ K * sqrt (2*x+1) ≤ exp (x/b) := by
  by_cases hK : K ≤ 0
  · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with x hx
    exact ⟨hx, (mul_nonpos_of_nonpos_of_nonneg hK (sqrt_nonneg _)).trans (exp_pos _).le⟩
  have hKp : 0 ≤ K := (lt_of_not_ge hK).le
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ), Filter.eventually_ge_atTop (4*K*b^2)] with x hx hbound
  have hx0 : 0 ≤ x := by linarith
  have hs : sqrt (2*x+1) ≤ 2*x := by
    apply sqrt_le_iff.mpr; constructor <;> nlinarith only [hx, sq_nonneg (x-1)]
  have hq : K * (2*x) ≤ (x/b)^2/2 := by
    field_simp
    nlinarith only [hbound]
  refine ⟨hx, (mul_le_mul_of_nonneg_left hs hKp).trans (hq.trans ?_)⟩
  linarith only [quadratic_le_exp_of_nonneg (div_nonneg hx0 hb.le), div_nonneg hx0 hb.le]

theorem stageGood_eventually (G : ℕ → ℕ → ℝ) (d j : ℕ) :
    ∀ᶠ e : ℝ in Filter.atTop, stageGood G d j e :=
  eventually_sqrt_exp _ _ (by positivity)

theorem stageGood_slow (G : ℕ → ℕ → ℝ) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ᶠ j : ℕ in Filter.atTop,
      ∀ᶠ e : ℝ in Filter.atTop, stageGood G d j e :=
  Filter.Eventually.of_forall fun d => Filter.Eventually.of_forall (stageGood_eventually G d)

theorem log_add_one_le {n : ℕ} (h : 0 < n) : log ((n:ℝ)+1) ≤ log (n:ℝ) + 1 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr h
  have hnp : (1:ℝ) ≤ n := Nat.one_le_cast.mpr h
  calc
    log ((n:ℝ)+1) ≤ log (2*(n:ℝ)) := log_le_log (by positivity) (by linarith)
    _ = log 2 + log (n:ℝ) := log_mul (by norm_num) hp.ne'
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

/-- Convert the stage predicate and tag budget into the concrete single-epoch cost used
for both orientations of a star (here `l = log L_r`). -/
theorem cost_of_stage {G : ℕ → ℕ → ℝ} {d j : ℕ} {e l T R W A : ℝ} (hd : 0 < d)
    (hstage : stageGood G d j e) (hl : e / (16*(d:ℝ)) ≤ l)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hW : 0 ≤ W) (hA : 0 ≤ A)
    (hTag : T ≤ exp (e / (200*((d:ℝ)+2)^10))) (hR' : R ≤ G d j)
    (hW' : W ≤ (2:ℝ)^d) (hA' : A ≤ sqrt (2*e+1)) :
    2 * (R*T) * W * A ≤ exp (l/4) := by
  obtain ⟨he, hc⟩ := hstage
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hE : e / (200*((d:ℝ)+2)^10) ≤ e / (256*((d:ℝ)+1)) := by
    have H : ((d:ℝ)+2)^2 ≤ ((d:ℝ)+2)^10 := pow_le_pow_right₀ (by linarith) (by decide)
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    nlinarith [sq_nonneg ((d:ℝ)-1)]
  have hE' : e / (256*((d:ℝ)+1)) ≤ e/(16*(d:ℝ))/16 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hC : 2 * R * W * A ≤ exp (e/(256*((d:ℝ)+1))) := by
    apply le_trans _ hc
    have hG : 0 ≤ G d j := hR.trans hR'
    gcongr
  calc
    2 * (R*T) * W * A = (2*R*W*A)*T := by ring
    _ ≤ exp (e / (256*((d:ℝ)+1))) * exp (e / (200*((d:ℝ)+2)^10)) :=
      mul_le_mul hC hTag hT (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      linarith [show 0 ≤ e/(16*(d:ℝ)) by positivity]

/-- Actual neighbor sets use only the rolling model key and the given pair relation.
These can be bounded on a superset of the filtered pair graph. -/
noncomputable def oldKeys (M : Model) (r s : ℕ) (E : Finset (ℕ × ℕ)) (j : Key) :=
  (E.filter fun p => M.key s p.2 = j).image fun p => M.key r p.1

noncomputable def newKeys (M : Model) (r s : ℕ) (E : Finset (ℕ × ℕ)) (i : Key) :=
  (E.filter fun p => M.key r p.1 = i).image fun p => M.key s p.2

theorem edges_witness (M : Model) {r s : ℕ} {E : Finset (ℕ × ℕ)} {i j : Key}
    (h : M.edges r s E i j ≠ 0) :
    ∃ e ∈ E, M.key r e.1 = i ∧ M.key s e.2 = j := by
  classical
  obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨_, (mem_filter.mp he).1, (mem_filter.mp he).2⟩

/-- A key is reachable only from an actual pair (weights may be restricted to a
subtype or an oriented slice of the finite key universe). -/
theorem key_support (M : Model) {r s : ℕ} {E : Finset (ℕ × ℕ)} {i j : Key}
    (h : M.edges r s E i j ≠ 0) : i ∈ oldKeys M r s E j ∧ j ∈ newKeys M r s E i := by
  obtain ⟨e, he, h1, h2⟩ := edges_witness M h
  exact ⟨mem_image.mpr ⟨_, mem_filter.mpr ⟨he,h2⟩,h1⟩, mem_image.mpr ⟨_, mem_filter.mpr ⟨he,h1⟩,h2⟩⟩

/-- Uniform one-endpoint envelope needed from the rate definition. -/
def RateOn (M : Model) (p : Key → ℝ) (n r : ℕ) (A : ℝ) : Prop :=
  ∀ a, M.N r ≤ a → a < M.N (r+1) → a ≤ n → p (M.key r a) ≤ A / (M.L r : ℝ)

theorem rates_on_keys (M : Model) {p : Key → ℝ} {n r s : ℕ} {Ar As : ℝ}
    {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)} (hp : E ⊆ M.pairs n r s keep)
    (hr : RateOn M p n r Ar) (hs : RateOn M p n s As) :
    (∀ j i, i ∈ oldKeys M r s E j → p i ≤ Ar / (M.L r : ℝ)) ∧
    (∀ i j, j ∈ newKeys M r s E i → p j ≤ As / (M.L s : ℝ)) := by
  have h (e : ℕ × ℕ) (he : e ∈ E) :
      e.1+e.2 = n ∧ M.N r ≤ e.1 ∧ e.1 < M.N (r+1) ∧ M.N s ≤ e.2 ∧ e.2 < M.N (s+1) := by
    have hmem := hp he
    classical
    simp only [Model.pairs, mem_filter, HasAntidiagonal.mem_antidiagonal] at hmem
    tauto
  constructor <;> intro i j hj
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hj
    obtain ⟨h0,h1,h2,-,-⟩ := h e (mem_filter.mp he).1
    exact hr _ h1 h2 (by omega)
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hj
    obtain ⟨h0,-,-,h1,h2⟩ := h e (mem_filter.mp he).1
    exact hs _ h1 h2 (by omega)

/-- Actual `M.edges` column, for arbitrary restrictions of the key universe.
Geometry is needed only for `oldKeys`; `hrate` need only apply to those very keys. -/
theorem old_star (M : Model) (r s : ℕ) (E : Finset (ℕ × ℕ)) (j : Key)
    (S : Finset ι) (f : ι → Key) (hf : Set.InjOn f ↑S)
    (p : Key → ℝ) {C W A : ℝ} (hU : 0 < M.U r) (hL : 0 < M.L r) (hN : 0 < M.N (r+1))
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hA : 0 ≤ A)
    (htop : log (M.N (r+1):ℝ) - log (M.N r:ℝ) ≤ log (M.L r:ℝ)/4)
    (hW' : ∀ i ∈ S, (M.edges r s E (f i) j : ℝ) ≤ W)
    (hrate : ∀ i ∈ oldKeys M r s E j, p i ≤ A / (M.L r : ℝ))
    (hsize : ((oldKeys M r s E j).card : ℝ) ≤ C * sqrt ((M.N (r+1):ℝ)/(M.U r:ℝ)+2))
    (hc : 2*C*W*A ≤ exp (log (M.L r:ℝ)/4)) :
    (∑ i ∈ S, p (f i) * (M.edges r s E (f i) j : ℝ)) ≤ exp (-log (M.L r:ℝ)/8) := by
  have hL' : (0:ℝ) < M.L r := by exact_mod_cast hL
  apply star_decay hL' hW (div_nonneg hA hL'.le) hC ?_ hsize ?_ le_rfl hc
  · apply star_le_card S f p (fun i => (M.edges r s E (f i) j : ℝ)) _ hW (div_nonneg hA hL'.le) hf
      (fun i _ => Nat.cast_nonneg _ ) _ hW' hrate
    intro i _ hi
    exact (key_support M (fun hz => hi (by simp [hz]))).1
  · apply sqrt_top_le (Nat.one_le_cast.mpr hL) (Nat.cast_pos.mpr hU) (Nat.cast_pos.mpr hN)
    simpa [Model.N] using htop

/-- Actual `M.edges` row, using the cheaper full bottom-ratio bound for new keys. -/
theorem new_star (M : Model) (r s : ℕ) (E : Finset (ℕ × ℕ)) (i : Key)
    (S : Finset ι) (f : ι → Key) (hf : Set.InjOn f ↑S)
    (p : Key → ℝ) {C W A : ℝ} (hL : 0 < M.L r) (hL' : 0 < M.L s) (hW : 0 ≤ W) (hA : 0 ≤ A)
    (hW' : ∀ j ∈ S, (M.edges r s E i (f j) : ℝ) ≤ W)
    (hrate : ∀ j ∈ newKeys M r s E i, p j ≤ A / (M.L s : ℝ))
    (hsize : ((newKeys M r s E i).card : ℝ) ≤ C * ((M.L s:ℝ)/(M.L r:ℝ)))
    (hc : C*W*A ≤ exp (log (M.L r:ℝ)/4)) :
    (∑ j ∈ S, p (f j) * (M.edges r s E i (f j) : ℝ)) ≤ exp (-log (M.L r:ℝ)/8) := by
  apply star_linear (Nat.one_le_cast.mpr hL) (Nat.cast_pos.mpr hL') hW hA ?_ hsize hc
  apply star_le_card S f p (fun j => (M.edges r s E i (f j) : ℝ)) _ hW (by positivity) hf
      (fun _ _ => Nat.cast_nonneg _) _ hW' hrate
  intro j _ hj
  exact (key_support M (fun hz => hj (by simp [hz]))).2

/-- The deterministic high-field occupancy factor on the hard direction of a midremote
star. The other direction incurs a factor of only 3. -/
def routeConst (M : Model) (r s : ℕ) :=
  4 * ∏ c ∈ Ico (max r (M.left s)) s, (12 * M.k s * M.b c ^ 2)

def routeCapN (d j : ℕ) := 4 * (12 * 2^(j+1) * (2^(j+2))^2)^d

noncomputable def routeCap (d j : ℕ) : ℝ := routeCapN d j

theorem routeCap_three (d j : ℕ) : 3 ≤ routeCap d j := by
  unfold routeCap routeCapN
  exact_mod_cast (show 3 ≤ 4 * (12 * 2^(j+1) * (2^(j+2))^2)^d by
    have h : 0 < (12 * 2^(j+1) * (2^(j+2))^2)^d := by positivity
    omega)

theorem routeConst_le (M : Model) {r s d j : ℕ} (hd : s - M.left s ≤ d)
    (hk : M.k s ≤ 2^(j+1)) (hb : ∀ c ∈ Ico (max r (M.left s)) s, M.b c ≤ 2^(j+2)) :
    (routeConst M r s : ℝ) ≤ routeCap d j := by
  unfold routeConst routeCap routeCapN
  apply Nat.cast_le.mpr
  apply Nat.mul_le_mul_left
  let W := Ico (max r (M.left s)) s
  have hcard : W.card ≤ d := by simp [W]; omega
  have hh : 1 ≤ 12 * 2^(j+1) * (2^(j+2))^2 := by
    change 0 < (12 * 2^(j+1) * (2^(j+2))^2 : ℕ)
    positivity
  calc
    (∏ c ∈ W, 12 * M.k s * M.b c ^ 2) ≤ ∏ _ ∈ W, (12 * 2^(j+1) * (2^(j+2))^2) := by
      apply prod_le_prod' (fun c hc => ?_)
      gcongr
      exact hb _ hc
    _ = (12 * 2^(j+1) * (2^(j+2))^2)^W.card := by simp
    _ ≤ _ := pow_le_pow_right₀ hh hcard

/-- Both actual weighted star sums over arbitrary finite index universes. `E` can be an
oriented, filtered subset of the full pair sheet; no probability assertion about the
conditioning variables is required. The scalar return value is uniform in the fixed
vertex, and specializes to either the near or the remote cutoff. -/
theorem roll_stars {κ : Type*} (M : Model) {n r s d j : ℕ} {keep : ℕ → ℕ → Prop}
    (E : Finset (ℕ × ℕ)) (hE : E ⊆ M.pairs n r s keep)
    (I : Finset ι) (J : Finset κ) (f : ι → Key) (g : κ → Key)
    (hf : Set.InjOn f ↑I) (hg : Set.InjOn g ↑J) (p : Key → ℝ)
    {Tr Ts e W A : ℝ} (hTr : 0 ≤ Tr) (hTs : 0 ≤ Ts) (hW : 0 ≤ W) (hA : 0 ≤ A)
    (hU : 0 < M.U r) (hL : 0 < M.L r) (hL' : 0 < M.L s) (hN : 0 < M.N (r+1))
    (hr : RateOn M p n r A) (hs : RateOn M p n s A)
    (hmesh : log (M.N (r+1):ℝ) - log (M.N r:ℝ) ≤ log (M.L r:ℝ)/4)
    (hwidth : s-M.left s ≤ d) (hk : M.k s ≤ 2^(j+1))
    (hb : ∀ c ∈ Ico (max r (M.left s)) s, M.b c ≤ 2^(j+2))
    (hd : 0 < d) (hstage : stageGood routeCap d j e)
    (hmargin : e/(16*(d:ℝ)) ≤ log (M.L r:ℝ))
    (htagR : Tr ≤ exp (e / (200*((d:ℝ)+2)^10)))
    (htagS : Ts ≤ exp (e / (200*((d:ℝ)+2)^10)))
    (hmax : W ≤ (2:ℝ)^d) (hlog : A ≤ sqrt (2*e+1))
    (hweight : ∀ i ∈ I, ∀ j' ∈ J, (M.edges r s E (f i) (g j') : ℝ) ≤ W)
    (hold : ∀ j' ∈ J, ((oldKeys M r s E (g j')).card : ℝ) ≤
      (routeConst M r s : ℝ)*Tr*sqrt ((M.N (r+1):ℝ)/(M.U r:ℝ)+2))
    (hnew : ∀ i ∈ I, ((newKeys M r s E (f i)).card : ℝ) ≤
      (3*Ts)*((M.L s:ℝ)/(M.L r:ℝ))) :
    (∀ i ∈ I, (∑ j' ∈ J, p (g j') * (M.edges r s E (f i) (g j') : ℝ)) ≤ exp (-log (M.L r:ℝ)/8)) ∧
    (∀ j' ∈ J, (∑ i ∈ I, p (f i) * (M.edges r s E (f i) (g j') : ℝ)) ≤ exp (-log (M.L r:ℝ)/8)) := by
  obtain ⟨hro, hso⟩ := rates_on_keys M hE hr hs
  have ho := cost_of_stage hd hstage hmargin hTr (Nat.cast_nonneg _) hW hA htagR
    (routeConst_le M hwidth hk hb) hmax hlog
  have hn := cost_of_stage hd hstage hmargin hTs (show (0:ℝ) ≤ 3 by norm_num) hW hA htagS
    (routeCap_three _ _) hmax hlog
  constructor
  · intro i hi
    apply new_star M r s E (f i) J g hg p hL hL' hW hA (hweight i hi) (hso _) (hnew _ hi)
    calc
      _ ≤ 2 * (3 * Ts) * W * A := by nlinarith only [mul_nonneg (mul_nonneg hTs hW) hA]
      _ ≤ _ := hn
  · intro j' hj
    exact old_star M r s E (g j') I f hf p hU hL hN (mul_nonneg (Nat.cast_nonneg _) hTr)
      hW hA hmesh (fun i hi => hweight i hi j' hj) (hro _) (hold _ hj) ho

end Erdos66.Roll.Star22
