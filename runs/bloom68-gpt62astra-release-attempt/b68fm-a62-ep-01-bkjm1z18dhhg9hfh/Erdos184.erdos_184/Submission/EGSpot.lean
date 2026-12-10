import Submission.EGLocal

/-!
# A dense spot with a guard layer

We count ordered incidences, so that cutting an induced graph counts its
cross-edges twice. Two extremal induced subgraphs give a small expanding seed
and its first large layer. A maximum-cardinality choice of guarded core then
bounds the exceptional outside set without an iteration-count estimate.
-/

namespace EG
namespace SpotProof
noncomputable section

private abbrev sz (S : Finset ℕ) : ℝ := S.card
private abbrev inc (E : Edges) (X Y : Finset ℕ) : ℝ := cutSize E X Y
private abbrev deg (E : Edges) (v : ℕ) (X : Finset ℕ) : ℝ := (neigh E v X).card

private theorem sz_mono {X Y : Finset ℕ} (h : X ⊆ Y) : sz X ≤ sz Y := by
  exact_mod_cast Finset.card_le_card h

private theorem sz_split {X S : Finset ℕ} (h : X ⊆ S) : sz (S \ X) + sz X = sz S := by
  exact_mod_cast Finset.card_sdiff_add_card_eq_card h

private theorem inc_sum (E : Edges) (X Y : Finset ℕ) : inc E X Y = ∑ x ∈ X, deg E x Y := by
  simp [inc, cutSize, deg]

private theorem inc_swap (E : Edges) (X Y : Finset ℕ) : inc E X Y = inc E Y X := by
  classical
  unfold inc cutSize neigh
  simp only [Finset.card_filter]
  congr 1
  rw [Finset.sum_comm]
  conv_lhs => enter [2, y, 2, x]; rw [Sym2.eq_swap]

private theorem inc_union_left (E : Edges) {X Y : Finset ℕ} (Z : Finset ℕ) (h : Disjoint X Y) :
    inc E (X ∪ Y) Z = inc E X Z + inc E Y Z := by
  simp only [inc_sum, Finset.sum_union h]

private theorem inc_split_left (E : Edges) {X S : Finset ℕ} (T : Finset ℕ) (h : X ⊆ S) :
    inc E S T = inc E X T + inc E (S \ X) T := by
  rw [← inc_union_left _ _ Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

private theorem inc_split_right (E : Edges) {X S : Finset ℕ} (T : Finset ℕ) (h : X ⊆ S) :
    inc E T S = inc E T X + inc E T (S \ X) := by
  rw [inc_swap E T S, inc_split_left E T h, inc_swap E X T, inc_swap E (S \ X) T]

private theorem inc_partition (E : Edges) {X S : Finset ℕ} (h : X ⊆ S) :
    inc E S S = inc E X X + inc E (S \ X) (S \ X) + 2 * inc E X (S \ X) := by
  calc inc E S S = inc E X S + inc E (S \ X) S := inc_split_left E _ h
       _ = _ := by rw [inc_split_right E X h, inc_split_right E (S \ X) h, inc_swap E (S \ X) X]; ring

private theorem inc_mono (E : Edges) {X X' Y Y' : Finset ℕ} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    inc E X Y ≤ inc E X' Y' := by
  rw [inc_split_left E Y' hX, inc_split_right E X hY]
  linarith only [show 0 ≤ inc E (X' \ X) Y' by positivity, show 0 ≤ inc E X (Y' \ Y) by positivity]

private theorem deg_le (E : Edges) (v : ℕ) (X : Finset ℕ) : deg E v X ≤ sz X :=
  sz_mono (Finset.filter_subset _ _)

private theorem inc_le_prod (E : Edges) (X Y : Finset ℕ) : inc E X Y ≤ sz X * sz Y := by
  rw [inc_sum]
  calc _ ≤ ∑ _x ∈ X, sz Y := Finset.sum_le_sum fun x _ => deg_le E x Y
       _ = _ := by simp

private theorem card_le_inc {E : Edges} {V : Finset ℕ} (hv : Valid V E) : E.card ≤ cutSize E V V := by
  classical
  let D := V.sigma (fun v => neigh E v V)
  have hle : E ⊆ D.image (fun i => s(i.1,i.2)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨hx,hy,-⟩ := hv x y he
      exact Finset.mem_image.mpr ⟨⟨x,y⟩, Finset.mem_sigma.mpr ⟨hx, Finset.mem_filter.mpr ⟨hy, he⟩⟩, rfl⟩
  exact ((Finset.card_le_card hle).trans Finset.card_image_le).trans_eq (Finset.card_sigma ..)

/-- The score is the number of ordered incidences divided by `s * sqrt s`. -/
private def score (E : Edges) (S : Finset ℕ) : ℝ := inc E S S / (sz S * √(sz S))

private theorem score_mul (E : Edges) (S : Finset ℕ) :
    score E S * sz S * √(sz S) = inc E S S := by
  by_cases h : S = ∅
  · simp [h, score, sz, inc, cutSize]
  · have hs : 0 < sz S := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    rw [mul_assoc, score, div_mul_cancel₀ _ (ne_of_gt (mul_pos hs (Real.sqrt_pos_of_pos hs)))]

private structure Seed (E : Edges) (V : Finset ℕ) (μ : ℝ) where
  S : Finset ℕ
  sub : S ⊆ V
  a : ℝ
  apos : 0 < a
  big : μ ^ 2 * sz V ≤ sz S
  rate : μ * sz S ≤ a * √(sz S)
  mass : inc E S S = a * sz S * √(sz S)
  maximal : ∀ T ⊆ V, inc E T T ≤ a * sz T * √(sz T)
  expands : Expands E S (a * √(sz S) / 8)

private theorem seed {E : Edges} {V : Finset ℕ} {μ : ℝ} (hv : 0 < sz V) (hm : 0 < μ)
    (hd : μ * sz V ^ 2 ≤ inc E V V) : Nonempty (Seed E V μ) := by
  classical
  obtain ⟨S,hSv,hmax⟩ := V.powerset.exists_max_image (score E) ⟨V, Finset.mem_powerset_self _⟩
  have hS := Finset.mem_powerset.mp hSv
  let a := score E S
  have htop (T : Finset ℕ) (hT : T ⊆ V) : inc E T T ≤ a * sz T * √(sz T) := by
    rw [← score_mul E T]
    have := hmax T (Finset.mem_powerset.mpr hT)
    dsimp only [a]; gcongr
  have h1 := htop V (by rfl)
  have sv := Real.sq_sqrt hv.le
  have ss := Real.sq_sqrt (show 0 ≤ sz S by positivity)
  have sqv := Real.sqrt_pos_of_pos hv
  have ha : μ * √(sz V) ≤ a := by
    apply le_of_mul_le_mul_right _ (mul_pos hv sqv)
    calc μ * √(sz V) * (sz V * √(sz V)) = μ * sz V ^ 2 := by linear_combination μ * sz V * sv
         _ ≤ _ := hd.trans (by simpa only [mul_assoc] using h1)
  have ha0 := (mul_pos hm sqv).trans_le ha
  have heq : inc E S S = a * sz S * √(sz S) := (score_mul ..).symm
  have hs0 : 0 < sz S := by
    by_contra! hh
    have hz : sz S = 0 := le_antisymm hh (by positivity)
    simp [a, score, hz] at ha0
  have sqs := Real.sqrt_pos_of_pos hs0
  have ha' : a ≤ √(sz S) := by
    apply le_of_mul_le_mul_right _ (mul_pos hs0 sqs)
    calc a * (sz S * √(sz S)) = inc E S S := by rw [heq, mul_assoc]
         _ ≤ sz S * sz S := inc_le_prod ..
         _ = _ := by linear_combination -(sz S) * ss
  have hsize : μ^2 * sz V ≤ sz S := by
    have hsq := (sq_le_sq₀ (mul_nonneg hm.le sqv.le) sqs.le).mpr (ha.trans ha')
    rwa [mul_pow, sv, ss] at hsq
  have hrate : μ * sz S ≤ a * √(sz S) := by
    calc μ * sz S = (μ * √(sz S)) * √(sz S) := by linear_combination -μ * ss
         _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
           (Real.sqrt_le_sqrt (sz_mono hS)) hm.le).trans ha) sqs.le
  refine ⟨⟨S, hS, a, ha0, hsize, hrate, heq, htop, ?_⟩⟩
  intro X hx hhalf
  let Y := S \ X
  have hsz : sz Y + sz X = sz S := sz_split hx
  have hsmall : 2 * sz X ≤ sz S := by exact_mod_cast hhalf
  have sqrtX : √(sz X) ≤ (3/4) * √(sz S) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, ss]; linarith
  have sqrtY : √(sz Y) ≤ √(sz S) := Real.sqrt_le_sqrt (sz_mono Finset.sdiff_subset)
  have hx' := (htop X (hx.trans hS)).trans (mul_le_mul_of_nonneg_left sqrtX (by positivity))
  have hy' := (htop Y (Finset.sdiff_subset.trans hS)).trans (mul_le_mul_of_nonneg_left sqrtY (by positivity))
  have hsplit : inc E S S = inc E X X + inc E Y Y + 2 * inc E X Y := inc_partition E hx
  change a * √(sz S) / 8 * sz X ≤ inc E X Y
  linarith only [hx', hy', hsplit, heq, show a * sz Y * √(sz S) + a * sz X * √(sz S) =
    a * sz S * √(sz S) by linear_combination a * √(sz S) * hsz]

private theorem inc_single (E : Edges) (v : ℕ) (S : Finset ℕ) : inc E {v} S = deg E v S := by
  simp [inc_sum]

/-- Delete a vertex of at most average degree. The density normalized by
`s(s-1)` does not decrease in passing to the prescribed cardinality. -/
private theorem thin (E : Edges) (S : Finset ℕ) (k : ℕ) (hk : 2 ≤ k) (hks : k ≤ S.card)
    (δ : ℝ) (hd : δ * sz S * (sz S - 1) ≤ inc E S S) :
    ∃ T ⊆ S, T.card = k ∧ δ * sz T * (sz T - 1) ≤ inc E T T := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card = k
    · exact ⟨S, by rfl, h, hd⟩
    have hs : k < S.card := by omega
    have hne := Finset.card_pos.mp (by omega : 0 < S.card)
    have hs' : 2 ≤ sz S := by exact_mod_cast hk.trans hks
    obtain ⟨v,hv,hdeg⟩ := Finset.exists_le_of_sum_le (f := fun x => deg E x S * sz S)
      (g := fun _ => inc E S S) hne (by rw [← Finset.sum_mul, ← inc_sum]; simp [mul_comm])
    have hv' : {v} ⊆ S := Finset.singleton_subset_iff.mpr hv
    let T := S \ {v}
    have ht : T ⊂ S := Finset.sdiff_ssubset hv' (Finset.singleton_nonempty _)
    have htcard : T.card + 1 = S.card := by simpa [T] using Finset.card_sdiff_add_card_eq_card hv'
    have ht' : sz T = sz S - 1 := by
      have : sz T + 1 = sz S := by exact_mod_cast htcard
      linarith
    have hdrop : inc E S S ≤ inc E T T + 2 * deg E v S := by
      have hpart := inc_partition E hv'
      have hsplit := inc_split_right E {v} hv'
      rw [inc_single E v S] at hsplit
      dsimp only [T]
      linarith only [hpart, hsplit, show 0 ≤ inc E {v} {v} by positivity]
    have hd' : δ * sz T * (sz T - 1) ≤ inc E T T := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < sz S)
      rw [ht']
      calc δ * (sz S - 1) * (sz S - 1 - 1) * sz S = δ * sz S * (sz S - 1) * (sz S - 2) := by ring
           _ ≤ inc E S S * (sz S - 2) := mul_le_mul_of_nonneg_right hd (by linarith)
           _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hdrop (by positivity : 0 ≤ sz S), hdeg]
    obtain ⟨U,hU,hk',hdU⟩ := ih T ht (by omega) hd'
    exact ⟨U, hU.trans ht.le, hk', hdU⟩

/- Uniform scales for cores of size at least `n/L^32` -/

private def gap : ℕ := 64^64
private def thinFactor : ℕ := (64 * (1 + gap))^2 * (1 + gap)

private def root (n : ℕ) (x : ℝ) : ℝ := (x / n) ^ ((64 : ℝ)⁻¹)
private def scale (n : ℕ) (x : ℝ) : ℝ := Real.exp (Real.log n / 10000 * root n x)
private def h (n : ℕ) (x : ℝ) : ℝ := n / scale n x
private def d (n : ℕ) (x : ℝ) : ℝ := n / scale n x ^ 4

private theorem root_nn (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root n x :=
  Real.rpow_nonneg (by positivity) _

private theorem root_pow (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : root n x ^ 64 = x / n :=
  Real.rpow_inv_natCast_pow (by positivity) (by decide : (64 : ℕ) ≠ 0)

private theorem scale_pos (n : ℕ) (x : ℝ) : 0 < scale n x := Real.exp_pos _

private theorem scale_upper {n : ℕ} {x : ℝ} (hn : 0 < (n : ℝ)) (hx : 0 ≤ x) (hxn : x ≤ n) :
    scale n x ^ 10000 ≤ (n : ℝ) := by
  have hz : root n x ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (root_nn n hx) zero_le_one (n := 64) (by decide)).mp
    rw [root_pow n hx, one_pow, div_le_one hn]; exact hxn
  calc scale n x ^ 10000 = Real.exp (10000 * (Real.log n / 10000 * root n x)) := (Real.exp_nat_mul ..).symm
       _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr (by
          linarith only [mul_le_mul_of_nonneg_left hz (Real.log_natCast_nonneg n)])
       _ = n := Real.exp_log hn

private theorem scale_gap {n : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : gap * x ≤ y) :
    scale n x ^ 64 ≤ scale n y := by
  have hz : 64 * root n x ≤ root n y := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (root_nn n hx)) (root_nn n hy)
      (n := 64) (by decide)).mp
    rw [mul_pow, root_pow n hx, root_pow n hy, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    simpa only [gap, Nat.cast_pow, Nat.cast_ofNat] using hg
  rw [scale, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hz (div_nonneg (Real.log_natCast_nonneg n) (by norm_num : (0:ℝ) ≤ 10000))]

private structure Sizes (n : ℕ) : Prop where
  pos : 0 < (n : ℝ)
  logBig : 10^6 + 16 * (thinFactor : ℝ) ≤ logSize n
  order : logSize n ^ 64 ≤ n
  fast : ∀ x : ℝ, 0 ≤ x → (n : ℝ) ≤ x * logSize n ^ 32 → logSize n ^ 64 ≤ scale n x

open Filter in
private theorem sizes_eventually : ∃ N : ℕ, ∀ n ≥ N, Sizes n := by
  have ht : Tendsto (fun n : ℕ => logSize n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [logSize]; linarith)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound
    (c := 1 / (64 * 20000)) (by norm_num)
  apply eventually_atTop.mp
  filter_upwards [ht.eventually hlog, ht.eventually_ge_atTop (10^6 + 16 * (thinFactor : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hz hbig hn
  let L := logSize n
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL : 2 ≤ L := by dsimp only [L]; linarith [Nat.cast_nonneg thinFactor (α := ℝ)]
  have hL0 : 0 < L := by linarith
  have hlogs : Real.log L ≤ 1 / (64 * 20000) * √L := by
    change ‖Real.log L‖ ≤ _ * ‖L ^ (1 / 2 : ℝ)‖ at hz
    simpa only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ L))] using hz
  have hExp : L ^ 64 ≤ Real.exp (√L / 20000) := by
    calc L ^ 64 = Real.exp (64 * Real.log L) := by
          rw [show (64 : ℝ) * Real.log L = Real.log (L^64) from (Real.log_pow L 64).symm, Real.exp_log (by positivity)]
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hlogs])
  have hlogn : L ≤ 2 * Real.log n := by dsimp [L,logSize] at hL ⊢; linarith
  have hsqrt : √L ≤ L := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hL0.le).mp
    rw [Real.sq_sqrt hL0.le]; nlinarith only [hL, sq_nonneg (L - 1)]
  refine ⟨hn0, hbig, hExp.trans ((Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hn0)), ?_⟩
  · linarith only [hsqrt, hlogn, hL0]
  · intro x hx hcut
    have hz0 := root_nn n hx
    have hroot : 1 ≤ root n x * √L := by
      apply (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg hz0 (Real.sqrt_nonneg _))
        (n := 64) (by decide)).mp
      rw [one_pow, mul_pow, root_pow n hx, show √L ^ 64 = L^32 by
        rw [show 64 = 2 * 32 by decide, pow_mul, Real.sq_sqrt hL0.le], div_mul_eq_mul_div,
        le_div_iff₀ hn0, one_mul]; exact hcut
    have hh := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg L)
    rw [one_mul, mul_assoc, Real.mul_self_sqrt hL0.le] at hh
    apply hExp.trans (Real.exp_le_exp.mpr ?_)
    linarith only [hh, mul_le_mul_of_nonneg_right hlogn hz0]

private theorem Sizes.Lbig {n : ℕ} (z : Sizes n) : (10:ℝ)^6 ≤ logSize n := by
  linarith only [z.logBig, Nat.cast_nonneg thinFactor (α := ℝ)]

private theorem Sizes.Bsmall {n : ℕ} (z : Sizes n) : 16 * (thinFactor : ℝ) ≤ logSize n := by
  linarith only [z.logBig]

private theorem Sizes.Lone {n : ℕ} (z : Sizes n) : 1 ≤ logSize n := by linarith only [z.Lbig]

private theorem factor_two : 2 ≤ thinFactor := by
  unfold thinFactor
  calc 2 ≤ (64 * 1)^2 * 1 := by decide
       _ ≤ _ := by gcongr <;> omega

private theorem expands_weaken {E : Edges} {P : Finset ℕ} {a b : ℝ} (he : Expands E P b)
    (hab : a ≤ b) : Expands E P a := fun X hX hsmall =>
  (mul_le_mul_of_nonneg_right hab (by positivity)).trans (he X hX hsmall)

private theorem inc_bound {E : Edges} {X Y : Finset ℕ} {b : ℝ}
    (hb : ∀ v ∈ X, deg E v Y ≤ b) : inc E X Y ≤ sz X * b := by
  rw [inc_sum]; calc _ ≤ ∑ _v ∈ X, b := Finset.sum_le_sum hb
                     _ = _ := by simp

private structure Guard (V : Finset ℕ) (E : Edges) (P W : Finset ℕ) : Prop where
  psub : P ⊆ V
  wsub : W ⊆ V
  disj : Disjoint P W
  cutoff : sz V ≤ sz P * logSize V.card ^ 32
  expands : Expands E P (h V.card (sz P))
  jump : gap * P.card < W.card
  layer : ∀ v ∈ W, d V.card (sz P) ≤ deg E v P

private theorem seed_growth {E : Edges} {V : Finset ℕ} (z : Sizes V.card)
    (hd : Dense V.card E.card) (hv : Valid V E) :
    ∃ (s : Seed E V (1 / logSize V.card ^ 4)) (P : Finset ℕ),
      P ⊆ s.S ∧ (thinFactor : ℝ) * sz P ≤ sz s.S ∧
      sz V ≤ sz s.S * logSize V.card ^ 8 ∧ sz V ≤ sz P * logSize V.card ^ 32 ∧
      Expands E P (h V.card (sz P)) := by
  let L := logSize V.card
  let μ := 1 / L^4
  let B : ℝ := thinFactor
  have hL : (1:ℝ) ≤ L := z.Lone
  have hL0 : 0 < L := by linarith
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hB : 2 ≤ B := by dsimp only [B]; exact_mod_cast factor_two
  have hB' : 0 < thinFactor := by linarith only [factor_two]
  have dens : μ * sz V^2 ≤ inc E V V := by
    calc μ * sz V^2 = sz V ^ 2 / L^4 := by dsimp only [μ]; field_simp
         _ ≤ (E.card : ℝ) := (div_le_iff₀ (by positivity)).mpr hd
         _ ≤ _ := by exact_mod_cast card_le_inc hv
  obtain ⟨s⟩ := seed z.pos hμ dens
  have hs : sz V ≤ sz s.S * L^8 := calc
    sz V = (μ^2 * sz V) * L^8 := by dsimp only [μ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right s.big (by positivity)
  have hsB : 2 * B ≤ sz s.S := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < L^8)
    calc 2 * B * L^8 ≤ L^56 * L^8 := by
          gcongr; exact (show 2 * B ≤ L by linarith only [z.Bsmall, hB]).trans (le_self_pow₀ hL (by decide))
         _ = L^64 := by ring
         _ ≤ _ := z.order.trans hs
  let k := s.S.card / thinFactor
  have hk2 : 2 ≤ k := (Nat.le_div_iff_mul_le hB').mpr (by dsimp only [B,sz] at hsB; exact_mod_cast hsB)
  have hk : B * (k : ℝ) ≤ sz s.S := by dsimp only [B,k,sz]; exact_mod_cast Nat.mul_div_le s.S.card thinFactor
  have hk' : sz s.S ≤ 2 * B * (k : ℝ) := by
    have hk0 : (2:ℝ) ≤ k := by exact_mod_cast hk2
    have hlt : sz s.S < B * ((k:ℝ) + 1) := by
      dsimp only [sz,B,k]; exact_mod_cast Nat.lt_mul_div_succ s.S.card hB'
    nlinarith only [hlt, mul_nonneg (by linarith : 0 ≤ B) (by linarith : 0 ≤ (k:ℝ) - 1)]
  have hdS : μ * sz s.S * (sz s.S - 1) ≤ inc E s.S s.S := by
    rw [s.mass]
    linarith only [mul_le_mul_of_nonneg_right s.rate (by positivity : 0 ≤ sz s.S),
      mul_nonneg hμ.le (by positivity : 0 ≤ sz s.S)]
  obtain ⟨T,hTS,hTk,hdT⟩ := thin E s.S k hk2 (Nat.div_le_self ..) μ hdS
  have hT2 : (2:ℝ) ≤ sz T := by exact_mod_cast (hTk ▸ hk2 : 2 ≤ T.card)
  have hdT' : (μ/2) * sz T^2 ≤ inc E T T := by
    apply le_trans _ hdT
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [hT2] : sz T/2 ≤ sz T-1)
      (mul_nonneg hμ.le (by positivity : 0 ≤ sz T))]
  obtain ⟨p⟩ := seed (by linarith : 0 < sz T) (by positivity : 0 < μ/2) hdT'
  have hT : sz T ≤ sz p.S * (4 * L^8) := calc
    sz T = ((μ/2)^2 * sz T) * (4 * L^8) := by dsimp only [μ]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right p.big (by positivity)
  have hkT : sz T = (k : ℝ) := by exact_mod_cast hTk
  have hP : sz V ≤ sz p.S * L^32 := calc
    sz V ≤ sz s.S * L^8 := hs
    _ ≤ (2*B*(sz p.S * (4*L^8))) * L^8 := by
      gcongr; rw [← hkT] at hk'; exact hk'.trans (by gcongr)
    _ = sz p.S * ((8*B) * L^16) := by ring
    _ ≤ sz p.S * (L^16 * L^16) := by
      gcongr; exact (show 8*B ≤ L by linarith only [z.Bsmall, hB]).trans (le_self_pow₀ hL (by decide))
    _ = _ := by ring
  refine ⟨s, p.S, p.sub.trans hTS, ?_, hs, hP, expands_weaken p.expands ?_⟩
  · rw [← hkT] at hk
    exact (mul_le_mul_of_nonneg_left (sz_mono p.sub) (by linarith : 0 ≤ B)).trans hk
  · have hR := z.fast (sz p.S) (by positivity) hP
    have h16 : 16 * L^36 ≤ scale V.card (sz p.S) := calc
      16 * L^36 ≤ L * L^36 := by gcongr; linarith only [z.Lbig]
      _ = L^37 := by ring
      _ ≤ L^64 := pow_le_pow_right₀ hL (by decide)
      _ ≤ _ := hR
    apply (div_le_iff₀ (scale_pos ..)).mpr
    calc sz V ≤ sz p.S * L^32 := hP
         _ = (μ/2 * sz p.S / 8) * (16 * L^36) := by dsimp only [μ]; field_simp; ring
         _ ≤ (p.a * √(sz p.S) / 8) * scale V.card (sz p.S) := by
           have ha := p.apos
           exact mul_le_mul (by linarith only [p.rate]) h16 (by positivity) (by positivity)

/-- Vertices outside `U` with at least `b` neighbors in it. -/
private def outside (E : Edges) (S U : Finset ℕ) (b : ℝ) : Finset ℕ :=
  (S \ U).filter (fun v => b ≤ deg E v U)

private theorem outside_sub (E : Edges) (S U : Finset ℕ) (b : ℝ) :
    outside E S U b ⊆ S \ U := Finset.filter_subset _ _

private theorem outside_light (E : Edges) (S U : Finset ℕ) {b : ℝ} (hb : 0 ≤ b) :
    inc E U (S \ (U ∪ outside E S U b)) ≤ sz S * b := by
  rw [inc_swap]
  apply le_trans (inc_bound (b := b) ?_) (mul_le_mul_of_nonneg_right (sz_mono Finset.sdiff_subset) hb)
  intro v hv
  obtain ⟨hvS,hvU⟩ := Finset.mem_sdiff.mp hv
  apply le_of_not_ge
  intro hvb
  exact hvU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨hvS,fun hv' => hvU (Finset.mem_union_left _ hv')⟩,hvb⟩))

private theorem initial_guard {E : Edges} {V : Finset ℕ} (z : Sizes V.card)
    (hd : Dense V.card E.card) (hv : Valid V E) : ∃ P W, Guard V E P W := by
  classical
  let L := logSize V.card
  have hL : 1 ≤ L := z.Lone
  have hL0 : 0 < L := by linarith
  obtain ⟨s,P,hPS,hthin,hs,hp,hexp⟩ := seed_growth z hd hv
  let b := d V.card (sz P)
  let W := outside E s.S P b
  let Y := P ∪ W
  let C : ℝ := 64 * (1 + (gap : ℝ))
  let r := s.a * √(sz s.S)
  have hb0 : 0 ≤ b := div_nonneg z.pos.le (pow_nonneg (scale_pos ..).le _)
  have hp0 : 0 < sz P := by
    by_contra! hc
    linarith only [hp, z.pos, mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg hL0.le 32)]
  have hs0 := hp0.trans_le (sz_mono hPS)
  have hr : 0 < r := mul_pos s.apos (Real.sqrt_pos_of_pos hs0)
  have hW := outside_sub E s.S P b
  have hWs : W ⊆ s.S := hW.trans Finset.sdiff_subset
  have hYs : Y ⊆ s.S := Finset.union_subset hPS hWs
  refine ⟨P,W,hPS.trans s.sub,hWs.trans s.sub,Finset.disjoint_sdiff.mono_right hW,hp,hexp,?_,
    fun v hv => (Finset.mem_filter.mp hv).2⟩
  by_contra! hsmall
  have hw : sz W ≤ (gap:ℝ) * sz P := by exact_mod_cast hsmall
  have hy : sz Y ≤ (1+(gap:ℝ)) * sz P := by
    have hcard : sz Y ≤ sz P + sz W := by dsimp only [sz,Y]; exact_mod_cast Finset.card_union_le P W
    linarith only [hcard, hw]
  have hB : (2 : ℝ) ≤ thinFactor := by exact_mod_cast factor_two
  have hhalf : 2 * P.card ≤ s.S.card := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hB hp0.le).trans hthin
  have hsrc : r / 8 * sz P ≤ inc E P s.S :=
    (s.expands P hPS hhalf).trans (inc_mono E (by rfl) Finset.sdiff_subset)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hroot : C * √(sz Y) ≤ √(sz s.S) := by
    apply (sq_le_sq₀ (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs0.le]
    calc C^2 * sz Y ≤ C^2 * ((1+(gap:ℝ))*sz P) := mul_le_mul_of_nonneg_left hy (sq_nonneg _)
         _ = (thinFactor:ℝ) * sz P := by simp only [thinFactor, C, Nat.cast_mul, Nat.cast_pow,
                                            Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
         _ ≤ _ := hthin
  have hY : inc E Y Y ≤ r * sz P / 64 := calc
    inc E Y Y ≤ s.a * sz Y * √(sz Y) := s.maximal Y (hYs.trans s.sub)
    _ ≤ s.a * ((1+(gap:ℝ))*sz P) * √(sz Y) := by gcongr; exact s.apos.le
    _ = s.a * sz P / 64 * (C * √(sz Y)) := by dsimp only [C]; ring
    _ ≤ s.a * sz P / 64 * √(sz s.S) := mul_le_mul_of_nonneg_left hroot (by have := s.apos; positivity)
    _ = _ := by dsimp only [r]; ring
  -- The complementary boundary costs at most `n*d(p)`, well below the seed cut.
  have hrate : sz V ≤ r * L^12 := calc
    sz V ≤ sz s.S * L^8 := hs
    _ = (1/L^4 * sz s.S) * L^12 := by field_simp
    _ ≤ r * L^12 := mul_le_mul_of_nonneg_right s.rate (by positivity)
  have hR := z.fast (sz P) hp0.le hp
  have hR1 : 1 ≤ scale V.card (sz P) := (one_le_pow₀ hL).trans hR
  have h44 : 64 * L^44 ≤ scale V.card (sz P)^4 := calc
    64 * L^44 ≤ L * L^44 := by gcongr; linarith only [z.Lbig]
    _ = L^45 := by ring
    _ ≤ L^64 := pow_le_pow_right₀ hL (by decide)
    _ ≤ scale V.card (sz P) := hR
    _ ≤ _ := le_self_pow₀ hR1 (by decide)
  have hcost : sz V * b ≤ r * sz P / 64 := by
    change sz V * (sz V / scale V.card (sz P)^4) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (scale_pos ..) _)]
    calc sz V * sz V ≤ (r * L^12) * (sz P * L^32) := mul_le_mul hrate hp z.pos.le (by positivity)
         _ = r * sz P / 64 * (64 * L^44) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left h44 (by positivity)
  have hrem : inc E P (s.S \ Y) ≤ r * sz P / 64 :=
    (outside_light E s.S P hb0).trans ((mul_le_mul_of_nonneg_right (sz_mono s.sub) hb0).trans hcost)
  have hleft : inc E P Y ≤ r * sz P / 64 := (inc_mono E Finset.subset_union_left (by rfl)).trans hY
  linarith only [hsrc, inc_split_right E P hYs, hrem, hleft, mul_pos hr hp0]

/- One expansion step. Use the side with fewer core vertices, even when this
is the larger side of the full cut. -/

private theorem deg_mono (E : Edges) (x : ℕ) {S T : Finset ℕ} (hs : S ⊆ T) :
    deg E x S ≤ deg E x T := sz_mono (Finset.filter_subset_filter _ hs)

private theorem core_degree {E : Edges} {P : Finset ℕ} {b : ℝ} (he : Expands E P b)
    (hp : 2 ≤ P.card) {v : ℕ} (hv : v ∈ P) : b ≤ deg E v P := by
  have h1 := he {v} (Finset.singleton_subset_iff.mpr hv) (by simpa using hp)
  have h2 : b ≤ inc E {v} (P \ {v}) := by simpa using h1
  rw [inc_single] at h2
  exact h2.trans (deg_mono E v Finset.sdiff_subset)

private theorem layer_side {E : Edges} {P U Z : Finset ℕ} {b n : ℝ} (hn : 0 < n)
    (hb : 0 ≤ b) (hbn : b ≤ n) (hun : sz U ≤ n) (hzu : Z ⊆ U) (hpu : P ⊆ U)
    (hhalf : 2 * (Z ∩ P).card ≤ P.card) (he : Expands E P b)
    (hd : ∀ v ∈ U, b ≤ deg E v P) : b^2 / (2*n) * sz Z ≤ inc E Z (U \ Z) := by
  let K := Z ∩ P
  have hkP : K ⊆ P := Finset.inter_subset_right
  have hop : P \ K ⊆ U \ Z := by
    intro v hv
    obtain ⟨hvP, hvK⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨hpu hvP,fun hvZ => hvK (Finset.mem_inter.mpr ⟨hvZ,hvP⟩)⟩
  by_cases hx : b / 2 ≤ sz K
  · calc b^2 / (2*n) * sz Z ≤ b^2 / (2*n) * n := by gcongr; exact (sz_mono hzu).trans hun
         _ = b^2/2 := by field_simp
         _ ≤ b * sz K := by linarith only [mul_le_mul_of_nonneg_left hx hb]
         _ ≤ inc E K (P \ K) := he K hkP hhalf
         _ ≤ _ := inc_mono E Finset.inter_subset_left hop
  · have hfac : b^2 / (2*n) ≤ b/2 := (div_le_iff₀ (by positivity)).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hbn hb])
    rw [inc_sum]
    calc b^2 / (2*n) * sz Z ≤ (b/2) * sz Z := mul_le_mul_of_nonneg_right hfac (by positivity)
         _ = ∑ _v ∈ Z, b/2 := by simp [mul_comm]
         _ ≤ _ := by
           apply Finset.sum_le_sum; intro v hv
           have hsplit := inc_split_right E {v} hkP
           simp only [inc_single] at hsplit
           linarith only [hd v (hzu hv), hsplit, deg_le E v K, deg_mono E v hop, not_le.mp hx]

private theorem layer_expand {E : Edges} {P U : Finset ℕ} {b n : ℝ} (hn : 0 < n)
    (hb : 0 ≤ b) (hbn : b ≤ n) (hun : sz U ≤ n) (hpu : P ⊆ U) (he : Expands E P b)
    (hd : ∀ v ∈ U, b ≤ deg E v P) : Expands E U (b^2 / (2*n)) := by
  intro X hx hh
  by_cases hc : 2*(X ∩ P).card ≤ P.card
  · exact layer_side hn hb hbn hun hx hpu hc he hd
  · have hpart : P \ (X ∩ P) = (U \ X) ∩ P := by
      ext v; simp only [Finset.mem_sdiff,Finset.mem_inter]; specialize @hpu v; tauto
    have hk := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := X) (s₂ := P))
    rw [hpart] at hk
    have hhalf : 2 * ((U \ X) ∩ P).card ≤ P.card := by omega
    have hcomp := layer_side hn hb hbn hun Finset.sdiff_subset hpu hhalf he hd
    rw [Finset.sdiff_sdiff_eq_self hx, inc_swap] at hcomp
    apply le_trans (mul_le_mul_of_nonneg_left _ (by positivity)) hcomp
    have hsz := Finset.card_sdiff_add_card_eq_card hx
    exact_mod_cast (by omega : X.card ≤ (U \ X).card)

private theorem Guard.scale_large {V P W : Finset ℕ} {E : Edges} (g : Guard V E P W)
    (z : Sizes V.card) : (10:ℝ)^6 ≤ scale V.card (sz P) :=
  z.Lbig.trans ((le_self_pow₀ z.Lone (by decide : 64 ≠ 0)).trans
    (z.fast _ (by positivity) g.cutoff))

private theorem Guard.scale_jump {V P W : Finset ℕ} {E : Edges} (g : Guard V E P W) :
    scale V.card (sz P)^64 ≤ scale V.card (sz (P ∪ W)) := by
  apply scale_gap (by positivity) (by positivity)
  exact_mod_cast g.jump.le.trans (Finset.card_le_card (Finset.subset_union_right (s₁ := P)))

private theorem Guard.grown {V P W : Finset ℕ} {E : Edges} (g : Guard V E P W) (z : Sizes V.card) :
    Expands E (P ∪ W) (h V.card (sz (P ∪ W))) := by
  let R := scale V.card (sz P)
  let b := d V.card (sz P)
  have hR2 : 2 ≤ R := by linarith only [g.scale_large z]
  have hR : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hb : 0 ≤ b := div_nonneg z.pos.le (pow_nonneg hR0.le _)
  have hbn : b ≤ sz V := (div_le_iff₀ (pow_pos hR0 4)).mpr
    (le_mul_of_one_le_right z.pos.le (one_le_pow₀ hR))
  have he : Expands E P b := expands_weaken g.expands
    (div_le_div_of_nonneg_left z.pos.le hR0 (le_self_pow₀ hR (by decide : 4 ≠ 0)))
  have hp2 : 2 ≤ P.card := by
    have hl32 : (2 : ℝ) ≤ logSize V.card ^ 32 :=
      (by linarith only [z.Lbig] : (2:ℝ) ≤ logSize V.card).trans (le_self_pow₀ z.Lone (by decide))
    have hl : 0 < logSize V.card := zero_lt_one.trans_le z.Lone
    have h₂ : (2 : ℝ) ≤ sz P := by
      apply le_of_mul_le_mul_right _ (pow_pos hl 32)
      calc 2 * logSize V.card ^ 32 ≤ logSize V.card ^ 32 * logSize V.card ^ 32 := by gcongr
           _ = logSize V.card ^ 64 := by ring
           _ ≤ _ := z.order.trans g.cutoff
    exact_mod_cast h₂
  have eu := layer_expand z.pos hb hbn (sz_mono (Finset.union_subset g.psub g.wsub))
    Finset.subset_union_left he (fun v hv => (Finset.mem_union.mp hv).elim (core_degree he hp2) (g.layer v))
  apply expands_weaken eu
  have hgap : 2 * R^8 ≤ scale V.card (sz (P ∪ W)) := calc
    2 * R^8 ≤ R * R^8 := by gcongr
    _ = R^9 := by ring
    _ ≤ R^64 := pow_le_pow_right₀ hR (by decide)
    _ ≤ _ := g.scale_jump
  calc h V.card (sz (P ∪ W)) ≤ sz V / (2 * R^8) := div_le_div_of_nonneg_left z.pos.le (by positivity) hgap
       _ = (sz V / R^4)^2 / (2 * sz V) := by have := z.pos; field_simp

private theorem maximal_guard {E : Edges} {V : Finset ℕ} (z : Sizes V.card)
    (hd : Dense V.card E.card) (hv : Valid V E) : ∃ P W, Guard V E P W ∧
      ∀ P' W', Guard V E P' W' → (P' ∪ W').card ≤ (P ∪ W).card := by
  classical
  let F := (V.powerset ×ˢ V.powerset).filter (fun i => Guard V E i.1 i.2)
  have hin {P W : Finset ℕ} (g : Guard V E P W) : (P,W) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr g.psub,
      Finset.mem_powerset.mpr g.wsub⟩,g⟩
  obtain ⟨P,W,g⟩ := initial_guard z hd hv
  obtain ⟨⟨P',W'⟩,hw,hmax⟩ := F.exists_max_image (fun i => (i.1 ∪ i.2).card) ⟨(P,W), hin g⟩
  exact ⟨P',W',(Finset.mem_filter.mp hw).2,fun _ _ g' => hmax _ (hin g')⟩

private theorem finish {E : Edges} {V : Finset ℕ} (z : Sizes V.card)
    (hd : Dense V.card E.card) (hv : Valid V E) : Nonempty (Spot V E (2*gap)) := by
  classical
  obtain ⟨P,W,g,hm⟩ := maximal_guard z hd hv
  let U := P ∪ W
  let T := scale V.card (sz U)
  let R := scale V.card (sz P)
  let H := outside E V U (d V.card (sz U))
  have hu : U ⊆ V := Finset.union_subset g.psub g.wsub
  have hh : H ⊆ V \ U := outside_sub ..
  have hUH : Disjoint U H := Finset.disjoint_sdiff.mono_right hh
  have hH : H.card ≤ gap * U.card := by
    by_contra! hlarge
    have hL0 := zero_lt_one.trans_le z.Lone
    have g' : Guard V E U H := ⟨hu, hh.trans Finset.sdiff_subset, hUH,
      g.cutoff.trans (mul_le_mul_of_nonneg_right (sz_mono Finset.subset_union_left) (by positivity)),
      g.grown z,hlarge,fun _ hv => (Finset.mem_filter.mp hv).2⟩
    have hm' : (U ∪ H).card ≤ U.card := hm U H g'
    rw [Finset.card_union_of_disjoint hUH] at hm'; omega
  have h1000 : 1000 ≤ gap := by decide
  have hsmall : 1000*P.card ≤ W.card := (Nat.mul_le_mul_right _ h1000).trans g.jump.le
  have hpw : P.card ≤ W.card := by omega
  have huw : U.card ≤ 2*W.card := by
    change (P ∪ W).card ≤ _
    rw [Finset.card_union_of_disjoint g.disj]; omega
  have hH' : H.card ≤ (2*gap)*W.card := by
    calc H.card ≤ gap * U.card := hH
         _ ≤ gap * (2*W.card) := Nat.mul_le_mul_left _ huw
         _ = _ := by ring
  have hRbig : (10:ℝ)^6 ≤ R := g.scale_large z
  have hR : 1 ≤ R := by linarith
  have hR2 : 2 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T := scale_pos ..
  let q := ⌈R^5⌉₊
  have hql : R^5 ≤ (q:ℝ) := Nat.le_ceil _
  have hqR : R ≤ (q:ℝ) := (le_self_pow₀ hR (by decide)).trans hql
  have hq0 := hR0.trans_le hqR
  have hqu : (q:ℝ) ≤ R^6 := calc
    (q:ℝ) ≤ R^5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ R^5 + R^5 := add_le_add le_rfl (one_le_pow₀ hR)
    _ ≤ R^6 := by rw [pow_succ]; linarith only [mul_le_mul_of_nonneg_left hR2 (by positivity : 0 ≤ R^5)]
  have hroom : (q:ℝ)^1000 ≤ sz V := calc
    (q:ℝ)^1000 ≤ (R^6)^1000 := pow_le_pow_left₀ (by positivity) hqu _
    _ = R^6000 := (pow_mul R 6 1000).symm
    _ ≤ R^10000 := pow_le_pow_right₀ hR (by decide)
    _ ≤ _ := scale_upper z.pos (by positivity) (sz_mono g.psub)
  have hwlarge : sz V ≤ (q:ℝ)*sz W := calc
    sz V ≤ sz P * logSize V.card^32 := g.cutoff
    _ ≤ sz W * (q:ℝ) := by
      apply mul_le_mul (by exact_mod_cast hpw) _ (pow_nonneg (zero_le_one.trans z.Lone) _) (by positivity)
      exact (pow_le_pow_right₀ z.Lone (by decide : 32 ≤ 64)).trans ((z.fast _ (by positivity) g.cutoff).trans hqR)
    _ = _ := mul_comm ..
  refine ⟨⟨P,W,H,q,g.psub,g.wsub,hh.trans Finset.sdiff_subset,g.disj,
    hUH.symm.mono_right Finset.subset_union_right,hUH.symm.mono_right Finset.subset_union_left,
    ?_,?_,?_,hsmall,hH',expands_weaken g.expands (div_le_div_of_nonneg_left z.pos.le hR0 hqR),?_,?_⟩⟩
  · exact_mod_cast hRbig.trans hqR
  · exact_mod_cast hroom
  · exact_mod_cast hwlarge
  · intro v hvW
    have hb := (div_le_iff₀ (pow_pos hR0 4)).mp (g.layer v hvW)
    have hn : sz V ≤ (q:ℝ)*deg E v P := by
      calc sz V ≤ deg E v P * R^4 := hb
           _ ≤ deg E v P * (q:ℝ) := mul_le_mul_of_nonneg_left
              ((pow_le_pow_right₀ hR (by decide : 4 ≤ 5)).trans hql) (by positivity)
           _ = _ := mul_comm ..
    exact_mod_cast hn
  · have hq30 : (q:ℝ)^30 ≤ T^4 := calc
      (q:ℝ)^30 ≤ (R^6)^30 := pow_le_pow_left₀ (by positivity) hqu _
      _ = R^180 := (pow_mul R 6 30).symm
      _ ≤ R^256 := pow_le_pow_right₀ hR (by decide)
      _ = (R^64)^4 := pow_mul R 64 4
      _ ≤ _ := pow_le_pow_left₀ (by positivity) g.scale_jump _
    have hlight : inc E W (V \ (U ∪ H)) ≤ sz V * (sz V / T^4) :=
      (inc_mono E Finset.subset_union_right (by rfl)).trans
        (outside_light E V U (div_nonneg z.pos.le (pow_nonneg hT0.le _)))
    have hb : inc E W (V \ (U ∪ H)) * (q:ℝ)^30 ≤ sz V^2 := calc
      _ ≤ (sz V * (sz V / T^4)) * T^4 := mul_le_mul hlight hq30 (by positivity) (by positivity)
      _ = _ := by field_simp
    exact_mod_cast hb

end
end SpotProof

/-- Every sufficiently large dense valid graph admits a guarded dense spot
with a diffuse boundary and a uniform exceptional-set constant. -/
theorem spot_exists : ∃ A N₀ : ℕ, ∀ (V : Finset ℕ) (E : Edges), Valid V E →
    N₀ ≤ V.card → Dense V.card E.card → Nonempty (Spot V E A) := by
  obtain ⟨N,hN⟩ := SpotProof.sizes_eventually
  exact ⟨_,N,fun V E hv hn hd => SpotProof.finish (hN _ hn) hd hv⟩

end EG
