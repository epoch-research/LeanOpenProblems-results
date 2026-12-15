import Submission.Lists
import Submission.Weyl

/-! # A dense family of dilations forces linearity

We first find a line separately on every progression `t * [-Q,Q]` with `tQ ≤ M`.
To join these lines we use overlaps of length `R` in the progression parameter.
On such an overlap, affine inversion gives the extra `1/R` in the slope error
which keeps the precision unchanged when passing to the next power of `R`.
-/

noncomputable section
open Filter Finset
open scoped Pointwise
namespace E773
namespace DilLin

/-! ## A short monochromatic pair common to many rows -/

private theorem popular {α β : Type*} {S : Finset α} {B : Finset β}
    {f : α → β} (hs : S.Nonempty) (hf : ∀ x ∈ S, f x ∈ B) :
    ∃ b ∈ B, ∃ T ⊆ S, S.card ≤ B.card * T.card ∧ ∀ x ∈ T, f x = b := by
  classical
  obtain ⟨a, ha⟩ := hs
  let F (b : β) := S.filter fun x => f x = b
  obtain ⟨b, hb, hmax⟩ := B.exists_max_image (fun y => (F y).card) ⟨_, hf a ha⟩
  refine ⟨b, hb, F b, filter_subset _ _, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  calc
    _ = ∑ y ∈ B, (F y).card := card_eq_sum_card_fiberwise (f := f) fun x hx => hf x hx
    _ ≤ ∑ _y ∈ B, (F b).card := sum_le_sum hmax
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- One block of moderate length contains more points than there are colors. -/
private theorem cluster {S : Finset ℤ} {q d : ℕ} (hq : 0 < q) (hd : q ≤ d * S.card)
    (hL : 3*d^2 ≤ q) (hs : ∀ s ∈ S, 0 < s ∧ s ≤ (q : ℤ)) :
    ∃ T ⊆ S, d < T.card ∧ T.card ≤ 3*d^2 ∧ ∀ x ∈ T, ∀ y ∈ T, (x-y).natAbs ≤ 3*d^2 := by
  let L := 3*d^2
  have hL0 : 0 < L := by
    have : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hd; omega
    unfold L; positivity
  have hb : (range (q/L + 1)).card * d < S.card := by
    rw [card_range]
    by_contra! he
    have h1 : 3*q ≤ (q/L + 1) * L := by
      calc
        _ ≤ 3 * (d * ((q/L + 1) * d)) := Nat.mul_le_mul_left 3 (hd.trans (Nat.mul_le_mul_left _ he))
        _ = _ := by unfold L; ring
    have h2 : (q/L + 1) * L ≤ q + q := by
      rw [add_mul, one_mul]; exact Nat.add_le_add (Nat.div_mul_le_self _ _) hL
    omega
  have hm (s : ℤ) (h : s ∈ S) : s.toNat / L ∈ range (q/L + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by have := hs s h; omega)))
  obtain ⟨j, _, hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hb
  let T := S.filter fun x => x.toNat / L = j
  have hi : T ⊆ Ico (↑(j*L) : ℤ) (↑(j*L) + ↑L) := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    have := hs x hx
    have ha := (Nat.le_div_iff_mul_le hL0).mp he.ge
    have hb := (Nat.div_lt_iff_lt_mul hL0).mp (Nat.lt_succ_of_le he.le)
    rw [Nat.succ_mul] at hb
    exact mem_Ico.mpr (by omega)
  refine ⟨T, filter_subset _ _, hj, (card_le_card hi).trans ?_, ?_⟩
  · rw [Int.card_Ico]; change _ ≤ L; omega
  intro x hx y hy
  have := mem_Ico.mp (hi hx)
  have := mem_Ico.mp (hi hy)
  change _ ≤ L; omega

/-- Compare the dilation rules at `sp` in the two orders. For each row `p`,
find two columns agreeing in its own list. Fixing these columns on a popular
set of rows leaves only the two *column* lists to account for. -/
private theorem compare_rows {S : Finset ℤ} {q d : ℕ} {f : ℤ → Tor} {E : ℝ}
    (hq : 0 < q) (hd : q ≤ d * S.card) (hL : 3*d^2 ≤ q)
    (h : ∀ s ∈ S, 0 < s ∧ s ≤ (q : ℤ) ∧ ∃ A : Finset Tor, A.card ≤ d ∧
      ∀ p ∈ S, ∃ a ∈ A, ‖f (s*p) - s • f p - a‖ ≤ E) :
    ∃ (P : Finset ℤ) (l : ℤ) (a : Tor) (A : Finset Tor),
      P ⊆ bs q ∧ S.card ≤ (3*d^2)^2 * P.card ∧ l ≠ 0 ∧ l.natAbs ≤ 3*d^2 ∧
      A.card ≤ d^2 ∧ ∀ p ∈ P, ∃ b ∈ A, ‖l • f p - p • a - b‖ ≤ E+E+(E+E) := by
  have hs (s : ℤ) (hs : s ∈ S) := And.intro (h s hs).1 (h s hs).2.1
  obtain ⟨T, hT, ht, ht', hclose⟩ := cluster hq hd hL hs
  choose! A hA hA' using fun s hs => (h s hs).2.2
  choose! c hc hc' using hA'
  let B := (T ×ˢ T).filter fun z => z.1 ≠ z.2
  have hpair (p : ℤ) (hp : p ∈ S) : ∃ z ∈ B, c p z.1 = c p z.2 := by
    obtain ⟨x, hx, y, hy, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (lt_of_le_of_lt (hA p hp) ht) (f := c p) fun s h => hc p hp s (hT h)
    exact ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, hne⟩, he⟩
  choose! pair hpair₁ hpair₂ using hpair
  have sne : S.Nonempty := (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ht)).mono hT
  obtain ⟨⟨x,y⟩, hxy, P, hP, hpop, heq⟩ := popular sne hpair₁
  obtain ⟨hxy, hne⟩ := mem_filter.mp hxy
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  have hB : B.card ≤ (3*d^2)^2 := (card_filter_le _ _).trans (by
    rw [card_product, sq]; exact Nat.mul_le_mul ht' ht')
  refine ⟨P, x-y, f x - f y, A y - A x, fun p hp => mem_bs_bounds.mpr ?_,
    hpop.trans (Nat.mul_le_mul_right _ hB), sub_ne_zero.mpr hne, hclose x hx y hy,
    card_sub_le.trans ?_, ?_⟩
  · have := hs p (hP hp); omega
  · rw [sq]; exact Nat.mul_le_mul (hA y (hT hy)) (hA x (hT hx))
  intro p hp
  have hps := hP hp
  have hx' := hT hx
  have hy' := hT hy
  have ep : c p x = c p y := by simpa only [heq p hp] using hpair₂ p hps
  refine ⟨_, sub_mem_sub (hc y hy' p hps) (hc x hx' p hps), ?_⟩
  let u (s t : ℤ) := f (s*t) - s • f t - c s t
  rw [show (x-y) • f p - p • (f x - f y) - (c y p - c x p) =
      (u p x - u x p) - (u p y - u y p) by
    unfold u; rw [sub_smul, smul_sub, ep, mul_comm p x, mul_comm p y]; abel]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hc' p hps x hx') (hc' x hx' p hps)))
    ((norm_sub_le _ _).trans (add_le_add (hc' p hps y hy') (hc' y hy' p hps))))

variable [Scale] {I : TF} {E : H} {s : Dom}

/-- Remove a moderate multiplier on a listed line, taking any root of its slope. -/
private theorem lin_of_smul {l : ℕ → ℤ} (hl : ∀ᶠ i in U, l i ≠ 0)
    (hm : Mild (vz l)) (h : Lin E s (l • I)) : Lin E s I := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun i => DivisibleBy.div (a i) (l i), Listed.of_smul ?_ hl hm⟩
  apply ha.congr
  filter_upwards [hl] with i hi x _
  change l i • I i x - x • a i = l i • (I i x - x • DivisibleBy.div (a i) (l i))
  rw [smul_sub, smul_comm (l i) x, DivisibleBy.div_cancel _ hi]

private theorem soft_error {K : ℕ → ℝ} (hK : Mild (val K)) :
    (val fun i => K i * Q i / N i) ≪ₛ qH/nH := by
  change val K * qH / nH ≪ₛ qH / nH
  rw [mul_div_assoc]
  exact SLe.smul hK (SLe.refl _)

/-- One step size at a time: after comparison and division, flatness extends
from a dense set of good parameters to all of `[-Q,Q]`. -/
private theorem step (h : Dilates I) (hf : Flat I) {t : ℕ → ℕ}
    (ht : ∀ᶠ i in U, t i * Q i ≤ M i) :
    Lin (qH/nH) (fun i => bs (Q i)) (fun i p => I i (t i * p)) := by
  obtain ⟨S,K,hd,hK,hS⟩ := h
  obtain ⟨B,hB,h0,hb⟩ := hd.bound
  rw [abs_of_pos qH_pos, abs_of_nonneg (sz_nonneg _)] at hb
  obtain ⟨d,hm,hd'⟩ := mild_majorant (hB.max hK)
  have hmax := (le_abs_self _).trans hd'
  have hdK : val K ≤ vn d := (le_max_right _ _).trans hmax
  have hds : ∀ᶠ i in U, Q i ≤ d i * (S i).card := by
    rw [← vn_le, vn_mul]
    exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hmax) (sz_nonneg _))
  let L (i : ℕ) := 3 * d i ^ 2
  have hmL : Mild (vn L) := by
    rw [show vn L = 3 * vn d ^ 2 by to_ev; simp [L]]
    exact (mild_num 3).mul (hm.pow 2)
  have hL : ∀ᶠ i in U, L i ≤ Q i := by
    filter_upwards [vn_le.mp hmL.lt_rH.le] with i hi
    exact hi.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  let F : TF := fun i p => I i (t i * p)
  let ε (i : ℕ) := K i * Q i / N i
  have hp : ∀ᶠ i in U, ∃ (P : Finset ℤ) (l : ℤ) (a : Tor) (A : Finset Tor),
      P ⊆ bs (Q i) ∧ (S i).card ≤ (L i)^2 * P.card ∧ l ≠ 0 ∧ l.natAbs ≤ L i ∧
      A.card ≤ (d i)^2 ∧ ∀ p ∈ P, ∃ b ∈ A, ‖l • F i p - p • a - b‖ ≤
        ε i + ε i + (ε i + ε i) := by
    filter_upwards [Q_pos, hds, hL, hS, vle.mp hdK, ht] with i hq hi hiL hsi hki hti
    apply compare_rows hq hi hiL
    intro s hs
    obtain ⟨h1,h2,A,hA,hA'⟩ := hsi s hs
    refine ⟨h1,h2,A,Nat.cast_le.mp (hA.trans hki),?_⟩
    intro p hp
    have htp : (t i : ℤ) * p ∈ bM i := by
      have h1 := (hsi p hp).1
      have h2 := (hsi p hp).2.1
      rw [bM, mem_bs, Int.natAbs_mul, Int.natAbs_natCast]
      exact (Nat.mul_le_mul_left _ (by omega : p.natAbs ≤ Q i)).trans hti
    dsimp only [F]
    rw [mul_left_comm (t i : ℤ) s p]
    exact hA' _ htp
  obtain ⟨P, hp⟩ := ev_ex.mp hp
  obtain ⟨l, hp⟩ := ev_ex.mp hp
  obtain ⟨a, hp⟩ := ev_ex.mp hp
  obtain ⟨A, hp⟩ := ev_ex.mp hp
  have hml : Mild (vz l) := by
    apply hmL.mono_abs
    rw [abs_of_nonneg (vn_nonneg _)]
    to_ev
    filter_upwards [hp] with i hi
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr hi.2.2.2.1
  have hdP : qH ≪ₛ sz P := by
    apply hd.trans
    apply SLe.intro (hmL.pow 2) (sz_nonneg _)
    rw [← vn_pow, sz, sz, ← vn_mul]
    exact vn_le.mpr (hp.mono fun _ h => h.2.1)
  have hma : Mild (sz A) := by
    apply (hm.pow 2).mono (sz_nonneg _)
    rw [← vn_pow]
    exact vn_le.mpr (hp.mono fun _ h => h.2.2.2.2.1)
  have he := soft_error hK
  apply Lin.expand (b := Q) _ (hf.comp (fun i => (t i : ℤ))) (hp.mono fun _ h => h.1) hdP
  apply lin_of_smul (hp.mono fun _ h => h.2.2.1) hml
  exact ⟨a, fun i => ε i + ε i + (ε i + ε i), A,
    (he.add he).add (he.add he), hma, hp.mono fun _ h => h.2.2.2.2.2⟩

/-! ## Slope repair on an overlap -/

omit [Scale] in
/-- Pigeonhole to one affine condition. Inversion saves a factor of the
length `X` in the distance of a multiple of the slope from zero. -/
private theorem slope_finite {δ : Tor} {X : ℕ} {A : Finset Tor} {K ε : ℝ}
    (hK : 2 ≤ K) (hx : 2*K ≤ X) (ha : (A.card : ℝ) ≤ K) (htiny : ε * K^8 ≤ 1)
    (h : ∀ p ∈ bs X, ∃ a ∈ A, ‖p • δ - a‖ ≤ ε) :
    ∃ q : ℤ, 0 < q ∧ (q : ℝ) ≤ K^8 ∧ ‖q • δ‖ * X ≤ K^8 * ε := by
  have hx0 : 0 < X := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  let J := Ico (0 : ℤ) (0 + X)
  have hj : J.Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hsub : J ⊆ bs X := fun _ h => mem_bs_bounds.mpr (by have := mem_Ico.mp h; omega)
  choose! f hf he using fun p hp => h p (hsub hp)
  obtain ⟨b, _, T, hT, hd, hb⟩ := popular hj hf
  have hd' : (X : ℝ) ≤ K * T.card := by
    rw [show J.card = X by unfold J; rw [Int.card_Ico]; omega] at hd
    exact (show (X : ℝ) ≤ (A.card : ℝ) * T.card by exact_mod_cast hd).trans (by gcongr)
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective δ
  obtain ⟨β, hβ⟩ := QuotientAddGroup.mk_surjective (-b)
  have hnear (p : ℤ) (hp : p ∈ T) : ∃ z : ℤ, |α * (p : ℝ) + β - z| ≤ ε := by
    have hv := he p (hT hp)
    rw [hb p hp, sub_eq_add_neg, ← hβ, ← AddCircle.coe_zsmul, ← AddCircle.coe_add,
      zsmul_eq_mul, mul_comm (p : ℝ), UnitAddCircle.norm_eq] at hv
    exact ⟨_, hv⟩
  have hε := (norm_nonneg _).trans (he 0 (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  obtain ⟨q,hq,hq',a,_,ha,_⟩ := Weyl.affine_inverse hK hx hε htiny hT hd' hnear
  refine ⟨q, by omega, by exact_mod_cast hq', ?_⟩
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, UnitAddCircle.norm_eq]
  exact (mul_le_mul_of_nonneg_right (round_le _ a) (Nat.cast_nonneg _)).trans ha

omit [Scale] in
/-- Take the root of the new slope nearest the old slope, after multiplying
both by `q`. The cost on the entire old interval is bounded by `ε`. -/
private theorem repair {α β : Tor} {t X : ℕ} {q : ℤ} {ε : ℝ} (ht : 0 < t)
    (hδ : ‖q • ((t : ℤ) • α - β)‖ * X ≤ ε) :
    ∃ γ : Tor, (t : ℤ) • γ = q • β ∧
      ∀ x ∈ bs (t * X), ‖x • (q • α - γ)‖ ≤ ε := by
  obtain ⟨γ, hγ, he⟩ := Tor.exists_close_root (by omega : (t : ℤ) ≠ 0) (q • β) (q • α)
  rw [smul_comm (t : ℤ) q, ← smul_sub, Int.cast_natCast, Nat.abs_cast] at he
  refine ⟨γ, hγ, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ (t : ℝ) * X := by
    change |(x : ℝ)| ≤ _
    exact_mod_cast mem_bs_abs.mp hx
  refine (norm_zsmul_le _ _).trans ((mul_le_mul hx' he (norm_nonneg _) (by positivity)).trans ?_)
  rwa [show (t : ℝ) * X * (‖q • ((t : ℤ) • α - β)‖ / t) =
    ‖q • ((t : ℤ) • α - β)‖ * X by field_simp]

private theorem adjust {t : ℕ → ℕ} {α β : ℕ → Tor} (ht : ∀ᶠ i in U, 0 < t i)
    (h : Listed (qH/nH) (fun i => bs (R i)) (fun i p => p • ((t i : ℤ) • α i - β i))) :
    ∃ (q : ℕ → ℤ) (γ : ℕ → Tor), Mild (vz q) ∧
      (∀ᶠ i in U, q i ≠ 0 ∧ (t i : ℤ) • γ i = q i • β i) ∧
      Listed (qH/nH) (fun i => bs (t i * R i)) (fun i x => x • (q i • α i - γ i)) := by
  obtain ⟨ε,A,he,hA,h⟩ := h
  let K (i : ℕ) := (A i).card + (2 : ℝ)
  have hm : Mild (val K) := hA.add (mild_num 2)
  have hr : 2 * val K ≤ rH := ((mild_num 2).mul hm).lt_rH.le
  have htiny : Tiny (qH/nH) := by rw [qH_eq]; exact tiny_rH_div_nH (by decide)
  have ht' : val ε * val K ^ 8 ≤ 1 :=
    (le_abs_self _).trans (((he.tiny htiny).mul (hm.pow 8)).lt_one.le)
  have hv : ∀ᶠ i in U, ∃ q : ℤ, 0 < q ∧ (q : ℝ) ≤ K i ^ 8 ∧
      ‖q • ((t i : ℤ) • α i - β i)‖ * R i ≤ K i ^ 8 * ε i := by
    filter_upwards [h, vle.mp hr, vle.mp ht'] with i hi hri hti
    exact slope_finite (by unfold K; simp) hri (by unfold K; simp) hti hi
  obtain ⟨q,hq⟩ := ev_ex.mp hv
  obtain ⟨γ,hγ⟩ := ev_ex.mp ((ht.and hq).mono fun i hi => repair hi.1 hi.2.2.2)
  have hmq : Mild (vz q) := by
    apply (hm.pow 8).mono _ (vle.mpr (hq.mono fun _ hi => hi.2.1))
    to_ev
    filter_upwards [hq] with i hi
    exact_mod_cast hi.1.le
  refine ⟨q, γ, hmq, (hq.and hγ).mono fun _ hi => ⟨hi.1.1.ne', hi.2.1⟩,
    fun i => K i ^ 8 * ε i, _, SLe.smul (hm.pow 8) he, Mild.sz_singleton (fun _ => (0 : Tor)), ?_⟩
  filter_upwards [hγ] with i hi x hx
  exact ⟨0, mem_singleton_self _, by rw [sub_zero]; exact hi.2 x hx⟩

/-- A `t`-spaced progression and a remainder interval fill the product interval.
This also works for negative arguments, using Euclidean division. -/
private theorem mix {t n : ℕ → ℕ} {F : TF} (hf : Flat F) (ht : ∀ᶠ i in U, 0 < t i)
    (hr : Listed E (fun i => bs (t i)) F)
    (hp : Listed E (fun i => bs (n i)) (fun i p => F i (t i * p))) :
    Listed E (fun i => bs (t i * n i)) F := by
  have hi := Listed.image (F := F) (x := fun i p => (t i : ℤ) * p) hp
  apply (hi.add_set hr hf).subset
  filter_upwards [ht] with i hti x hx
  have ht' : (0 : ℤ) < t i := by omega
  rw [mem_bs_bounds, Nat.cast_mul] at hx
  refine mem_add.mpr ⟨_, mem_image.mpr ⟨x / (t i : ℤ), ?_, rfl⟩,
    x % (t i : ℤ), ?_, Int.mul_ediv_add_emod _ _⟩
  · rw [mem_bs_bounds, Int.le_ediv_iff_mul_le ht', Int.ediv_le_iff_le_mul ht', neg_mul,
      mul_comm (n i : ℤ)]
    exact ⟨hx.1, hx.2.trans_lt (lt_add_of_pos_right _ ht')⟩
  · exact mem_bs_bounds.mpr ⟨le_trans (by omega) (Int.emod_nonneg _ ht'.ne'),
      (Int.emod_lt_of_pos _ ht').le⟩

/-- Match slopes on the overlap and combine progressions. No factor `R` is
lost in the error at this induction step. -/
private theorem glue {t : ℕ → ℕ} (hf : Flat I) (ht : ∀ᶠ i in U, 0 < t i)
    (h₁ : Lin (qH/nH) (fun i => bs (t i * R i)) I)
    (h₂ : Lin (qH/nH) (fun i => bs (Q i)) (fun i p => I i (t i * p))) :
    Lin (qH/nH) (fun i => bs (t i * Q i)) I := by
  obtain ⟨α, ha⟩ := h₁
  obtain ⟨β, hb⟩ := h₂
  let J := fun i => bs (R i)
  have hA := ha.comp (t := J) (fun i p => (t i : ℤ) * p) (by
    filter_upwards with i p hp
    rw [mem_bs, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (mem_bs.mp hp))
  have hB := hb.subset (t := J) (.of_forall fun _ =>
    bs_mono (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have hov : Listed (qH/nH) J (fun i p => p • ((t i : ℤ) • α i - β i)) := by
    apply (hB.sub hA).congr
    filter_upwards with i p _
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left, smul_sub,
      mul_comm (t i : ℤ) p, mul_smul]
  obtain ⟨q,γ,hm,hq,hs⟩ := adjust ht hov
  apply lin_of_smul (hq.mono fun _ h => h.1) hm
  refine ⟨γ, ?_⟩
  apply mix ((hf.smul q).sub (Flat.linear γ)) ht
  · apply (((ha.smul_mild hm).add hs).subset ?_).congr
    · filter_upwards with i x _
      change q i • (I i x - x • α i) + x • (q i • α i - γ i) = q i • I i x - x • γ i
      rw [smul_sub, smul_sub, smul_comm (q i) x]; abel
    · filter_upwards [R_pos] with i hi
      exact bs_mono (Nat.le_mul_of_pos_right _ hi)
  · apply (hb.smul_mild hm).congr
    filter_upwards [hq] with i hi p _
    change q i • (I i (t i * p) - p • β i) = q i • I i (t i * p) - (t i * p) • γ i
    rw [smul_sub, mul_comm (t i : ℤ) p, mul_smul, hi.2, smul_comm (q i) p]

private theorem bound_power {k : ℕ} (hk : k ≤ 2*(D-1)) :
    ∀ᶠ i in U, R i ^ k ≤ M i := by
  filter_upwards [R_pos] with i hi
  rw [M, Q, ← pow_mul]
  exact Nat.pow_le_pow_right hi hk

/-- Induct only on a standard natural number, keeping all list sizes moderate. -/
private theorem powers (h : Dilates I) (hf : Flat I) (k : ℕ) (hk : k+2 ≤ 2*(D-1)) :
    Lin (qH/nH) (fun i => bs (R i ^ (k+2))) I := by
  induction k with
  | zero =>
    have ht : ∀ᶠ i in U, 1 * Q i ≤ M i := by simpa only [one_mul, Q, Nat.zero_add] using bound_power hk
    simpa only [Nat.cast_one, one_mul, Q, Nat.zero_add] using step h hf (t := fun _ => 1) ht
  | succ k ih =>
    let t (i : ℕ) := R i ^ (k+1)
    have ht : ∀ᶠ i in U, 0 < t i := R_pos.mono fun _ hi => pow_pos hi _
    have ht₁ (i : ℕ) : R i ^ (k+2) = t i * R i := pow_succ _ _
    have ht₂ (i : ℕ) : R i ^ (k.succ+2) = t i * Q i := pow_add _ _ _
    have hi := ih (by omega)
    simp only [ht₁] at hi
    have hb := bound_power hk
    simp only [ht₂] at hb ⊢
    exact glue hf ht hi (step h hf hb)

private theorem on_M (h : Dilates I) (hf : Flat I) : Lin (qH/nH) bM I := by
  have he : 2*(D-1)-2+2 = 2*(D-1) := by have := D_big; omega
  change Lin (qH/nH) (fun i => bs (M i)) I
  simpa only [he, pow_mul, bM, M, Q] using powers h hf _ he.le

/-! ## The last dilation -/

/-- The largest admissible dilation is at least the cardinality of the family. -/
private theorem large (h : Dilates I) :
    ∃ t : ℕ → ℕ, qH ≪ₛ vn t ∧ (∀ᶠ i in U, 0 < t i ∧ t i ≤ Q i) ∧
      Listed (qH/nH) bM (fun i x => I i (t i * x) - (t i : ℤ) • I i x) := by
  obtain ⟨S,K,hd,hK,hS⟩ := h
  have hpos : 0 < sz S := lt_of_le_of_ne (sz_nonneg S) fun he =>
    hd.not_tiny not_tiny_qH (he ▸ tiny_zero)
  have hne : ∀ᶠ i in U, (S i).Nonempty :=
    (vlt.mp hpos).mono fun _ hi => card_pos.mp (Nat.cast_pos.mp hi)
  obtain ⟨s,hs,hmax⟩ := ev_max hne (fun _ x => x)
  let t (i : ℕ) := (s i).toNat
  have ht : ∀ᶠ i in U, (t i : ℤ) = s i ∧ 0 < t i ∧ t i ≤ Q i := by
    filter_upwards [hs, hS] with i hi hsi
    obtain ⟨h1,h2,_⟩ := hsi _ hi
    unfold t; omega
  have hc : sz S ≤ vn t := by
    apply vn_le.mpr
    filter_upwards [hmax, hS, ht] with i hm hi hti
    have hi' : S i ⊆ Icc 1 (t i : ℤ) := by
      intro x hx
      exact mem_Icc.mpr ⟨(hi x hx).1, (hm x hx).trans_eq hti.1.symm⟩
    exact (card_le_card hi').trans (by rw [Int.card_Icc]; omega)
  obtain ⟨A,hA⟩ := ev_ex.mp ((hS.and hs).mono fun _ hi => (hi.1 _ hi.2).2.2)
  refine ⟨t, hd.trans (SLe.of_le (sz_nonneg _) hc), ht.mono fun _ hi => hi.2,
    fun i => K i * Q i / N i, A, soft_error hK,
    hK.mono (sz_nonneg _) (vle.mpr (hA.mono fun _ hi => hi.1)), ?_⟩
  filter_upwards [ht,hA] with i hti hi x hx
  rw [hti.1]
  exact hi.2 x hx

end DilLin

open DilLin in
/-- A flat circle-valued function with a dense set of dilation rules agrees
with a line up to moderate lists at the required precision on `bN`. -/
theorem Dilates.linear [Scale] {I : TF} (h : Dilates I) (hf : Flat I) :
    Lin (rH^10/nH) bN I := by
  obtain ⟨t,hd,ht,hstep⟩ := large h
  obtain ⟨α,ha⟩ := on_M h hf
  have htq : vz (fun i => (t i : ℤ)) ≪ₛ qH := by
    rw [show vz (fun i => (t i : ℤ)) = vn t by to_ev; simp]
    exact SLe.of_le (vn_nonneg _) (vn_le.mpr (ht.mono fun _ hi => hi.2))
  have hE : qH/nH ≪ₛ rH^10/nH := by
    apply SLe.div_right _ (SLe.of_le qH_pos.le _)
    rw [qH_eq]; exact pow_le_pow_right₀ rH_gt_one.le (by decide)
  have hE' : qH*(qH/nH) ≪ₛ rH^10/nH := by
    rw [← mul_div_assoc, ← sq, qH_eq, ← pow_mul]
    exact (SLe.of_le (pow_nonneg rH_pos.le _)
      (pow_le_pow_right₀ rH_gt_one.le (by decide : 2*2 ≤ 10))).div_right _
  -- The remainder uses the old line, and the quotient costs a single factor of Q.
  have hbig : Lin (rH^10/nH) (fun i => bs (t i * M i)) I := by
    refine ⟨α, mix (n := M) (hf.sub (Flat.linear α)) (ht.mono fun _ hi => hi.1) ?_ ?_⟩
    · apply (ha.mono hE).subset
      filter_upwards [ht,bound_power (k := 2) (by have := D_big; omega)] with i hi hm
      exact bs_mono (hi.2.trans hm)
    · apply ((hstep.mono hE).add ((ha.smul htq).mono hE')).congr
      filter_upwards with i x _
      change (I i (t i * x) - (t i : ℤ) • I i x) + (t i : ℤ) • (I i x - x • α i) =
        I i (t i * x) - (t i * x) • α i
      rw [smul_sub, sub_add_sub_cancel, mul_smul]
  apply hbig.expand (b := fun i => 2*N i) hf
  · filter_upwards [ht] with i hi
    apply bs_mono
    rw [N_eq]
    exact (Nat.mul_le_mul_right _ hi.2).trans (Nat.le_mul_of_pos_left _ (by decide))
  · have hd' : nH ≪ₛ vn (fun i => t i * M i) := by
      rw [vn_mul, nH_mul]
      exact hd.mul_right _
    rw [show vn (fun i => 2*N i) = 2*nH by to_ev; simp]
    apply (SLe.smul (mild_num 2) hd').trans
    apply SLe.of_le (vn_nonneg _)
    apply vn_le.mpr
    filter_upwards with i
    rw [card_bs]; omega

end E773
