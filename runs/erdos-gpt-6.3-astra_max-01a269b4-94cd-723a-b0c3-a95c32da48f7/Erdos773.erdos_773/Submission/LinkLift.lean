import Submission.GraphInterfaces
import Submission.PairCountSoft

/-! # From matched ambiguity coefficients to a pair of flat functions

Project the matches to one horizontal shift at a time. Both projections have
moderate multiplicity, so we can apply `AmbFlat` twice while keeping the same
matches on a dense set of triples. On large time fibres, Ruzsa covering then
extends the resulting list estimate to the whole interval.
-/

noncomputable section
open Filter Finset
namespace E773
namespace LinkLift

def pr (a : Triple) : ZZ := (a.1, a.2.1)
def shift (w : ZZ → ℤ) (a : Triple) : ℤ := w (pr a) * a.2.2

/-! ## Horizontal multiplicities -/

theorem shift_mem {n : ℕ} {f : Fn} {h : ℤ} {α k : ℝ} (hf : Supported n f)
    (ha : 1 ≤ k * ‖amb n f h α‖) : h ∈ bs (2*n) := by
  by_contra hn
  have hz : amb n f h α = 0 := by
    unfold amb ft
    rw [sum_eq_zero, mul_zero]
    intro x hx
    have ht : x + h ∉ bs n := by
      intro he
      rw [mem_bs_bounds] at hx he hn
      omega
    simp [diff, hf _ ht]
  norm_num [hz] at ha

theorem card_le {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (k : ℝ)
    (hk : ∀ p ∈ S.image f, ((S.filter fun a => f a = p).card : ℝ) ≤ k) :
    (S.card : ℝ) ≤ k * (S.image f).card := by
  rw [card_eq_sum_card_image f S, Nat.cast_sum]
  refine (sum_le_sum fun p hp => hk p hp).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Factor a nonzero horizontal shift into `(w(c,d),t)`, then count the
representations of the first factor by the relevant quadratic form. -/
theorem shift_fibre {A : ℕ} {k : ℝ} (hk : 1 ≤ k)
    (hb : ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ A → ∀ S : Finset ZZ,
      ((∀ p ∈ S, p.1 * p.2 = n) ∨ (∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = n) ∨
        (∀ p ∈ S, p.1 ^ 2 - p.2 ^ 2 = n)) → (S.card : ℝ) ≤ k)
    {w : ZZ → ℤ} (hw : w = pyU ∨ w = pyV) {h : ℤ} (hn : h ≠ 0) (hr : h.natAbs ≤ A)
    (S : Finset Triple) (hs : ∀ a ∈ S, shift w a = h) : (S.card : ℝ) ≤ k^2 := by
  let f (a : Triple) : ZZ := (w (pr a), a.2.2)
  have hprod : ∀ p ∈ S.image f, p.1 * p.2 = h := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact hs a ha
  have him := hb _ hn hr _ (.inl hprod)
  rw [sq]
  refine (card_le S f k ?_).trans (mul_le_mul_of_nonneg_left him (zero_le_one.trans hk))
  intro p hp
  have he := hprod p hp
  have hne : p.1 * p.2 ≠ 0 := he ▸ hn
  have hA : p.1.natAbs ≤ A := calc
    _ ≤ p.1.natAbs * p.2.natAbs := Nat.le_mul_of_pos_right _
      (Int.natAbs_pos.mpr (right_ne_zero_of_mul hne))
    _ = h.natAbs := by rw [← Int.natAbs_mul, he]
    _ ≤ A := hr
  let T := S.filter fun a => f a = p
  have ht (a) (ha : a ∈ T) : f a = p := (mem_filter.mp ha).2
  have hi : Set.InjOn pr T := by
    intro a ha b hb hab
    have h₁ := congrArg Prod.fst hab
    have h₂ := congrArg Prod.snd hab
    have h₃ := congrArg Prod.snd ((ht a ha).trans (ht b hb).symm)
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  have hv : ∀ z ∈ T.image pr, w z = p.1 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact congrArg Prod.fst (ht a ha)
  change (T.card : ℝ) ≤ k
  rw [← card_image_iff.mpr hi]
  apply hb _ (left_ne_zero_of_mul hne) hA
  right
  rcases hw with rfl | rfl
  · exact .inl hv
  · exact .inr hv

theorem dense_shifts [Scale] {w : ZZ → ℤ} (hw : w = pyU ∨ w = pyV)
    {S : ℕ → Finset Triple} (hd : nH ≪ₛ sz S)
    (hs : ∀ᶠ i in U, ∀ a ∈ S i, shift w a ≠ 0 ∧ shift w a ∈ bN i) :
    nH ≪ₛ sz (fun i => (S i).image (shift w)) := by
  obtain ⟨k,hk,hb⟩ := reps_mild (2*D+1)
  refine hd.trans (SLe.intro (hk.pow 2) (sz_nonneg _) ?_)
  apply vle.mpr
  filter_upwards [hs,hb,R_atTop 2] with i hi hbi hri
  have hN : 2 * N i ≤ R i ^ (2*D+1) := by
    rw [pow_succ, pow_mul, mul_comm 2]
    exact Nat.mul_le_mul_left _ hri
  apply card_le (S i) (shift w) (k i ^ 2)
  intro h hh
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
  exact shift_fibre hbi.1 hbi.2 hw (hi a ha).1 ((mem_bs.mp (hi a ha).2).trans hN)
    _ fun _ hx => (mem_filter.mp hx).2

/-- Keep one assigned match per shift, compress with `AmbFlat`, and lift the
surviving shifts back to triples with their original assigned coefficients. -/
theorem compress [Scale] (ha : AmbFlat) {f : Fam} (hf : Bdd f) {w : ZZ → ℤ}
    (hw : w = pyU ∨ w = pyV) {S : ℕ → Finset Triple} (hd : nH ≪ₛ sz S)
    {K : ℕ → ℕ} (hK : Mild (vn K)) {α : ℕ → Triple → ℝ}
    (hs : ∀ᶠ i in U, ∀ a ∈ S i, shift w a ≠ 0 ∧
      1 ≤ (K i : ℝ) * ‖amb (N i) (f i) (shift w a) (α i a)‖) :
    ∃ (T : ℕ → Finset Triple) (F : TF) (b : ℕ → ℝ),
      nH ≪ₛ sz T ∧ Flat F ∧ NearAmb f F ∧ Mild (val b) ∧
      ∀ᶠ i in U, T i ⊆ S i ∧ ∀ a ∈ T i, ‖(α i a : Tor) - F i (shift w a)‖ ≤ b i / N i := by
  let X (i : ℕ) := (S i).image (shift w)
  have hr : ∀ i h, h ∈ X i → ∃ a ∈ S i, shift w a = h := fun _ _ hh => mem_image.mp hh
  choose! x hx using hr
  have hX : nH ≪ₛ sz X := by
    apply dense_shifts hw hd
    filter_upwards [hs, hf.1] with i hi hfi a ha'
    exact ⟨(hi a ha').1, shift_mem hfi (hi a ha').2⟩
  let γ (i : ℕ) (h : ℤ) := α i (x i h)
  have hc : ∀ᶠ i in U, ∀ h ∈ X i, h ∈ bN i ∧
      1 ≤ (K i : ℝ) * ‖amb (N i) (f i) h (γ i h)‖ := by
    filter_upwards [hs,hf.1] with i hi hfi h hh
    obtain ⟨hm,he⟩ := hx i h hh
    have hv := (hi _ hm).2
    rw [he] at hv
    exact ⟨shift_mem hfi hv, hv⟩
  obtain ⟨Y,F,b,hdY,hb,hY,hF⟩ := ha hf hX (α := γ) hK hc
  have hnear : NearAmb f F := by
    refine ⟨Y, fun i => max (K i : ℝ) (b i), hdY, hK.max hb, ?_⟩
    filter_upwards [hY,hc] with i hi hci h hh
    obtain ⟨hm,hv⟩ := hci h (hi.1 hh)
    exact ⟨hm, γ i h, hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      (hi.2 h hh).trans (div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))⟩
  refine ⟨fun i => (Y i).image (x i), F, b, hdY.trans (SLe.of_le (sz_nonneg _) ?_),
    hF, hnear, hb, ?_⟩
  · apply vn_le.mpr
    filter_upwards [hY] with i hi
    refine le_of_eq (card_image_iff.mpr ?_).symm
    intro h hh h' hh' he
    exact (hx i h (hi.1 hh)).2.symm.trans
      ((congrArg (shift w) he).trans (hx i h' (hi.1 hh')).2)
  · filter_upwards [hY] with i hi
    constructor
    · intro a ha'
      obtain ⟨h,hh,rfl⟩ := mem_image.mp ha'
      exact (hx i h (hi.1 hh)).1
    · intro a ha'
      obtain ⟨h,hh,rfl⟩ := mem_image.mp ha'
      rw [(hx i h (hi.1 hh)).2]
      exact hi.2 h hh

/-! ## Many pairs have large time fibres -/

def times (S : Finset Triple) (p : ZZ) : Finset ℤ :=
  (S.filter fun a => pr a = p).image fun a => a.2.2

theorem sum_times (S : Finset Triple) :
    (S.card : ℝ) = ∑ p ∈ S.image pr, ((times S p).card : ℝ) := by
  rw [card_eq_sum_card_image pr S, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  have hi : Set.InjOn (fun a : Triple => a.2.2) (S.filter fun a => pr a = p) := by
    intro a ha b hb ht
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext h₁ (Prod.ext h₂ ht)
  rw [times, card_image_iff.mpr hi]

/-- At most `81*r^2` possible pairs and at most `5*m` times per pair.
Throw away fibres contributing in total at most half of the required mass. -/
theorem large_fibres {r m : ℕ} (hr : 0 < r) (hm : 0 < m) {d : ℝ} (hd : 0 ≤ d)
    {S : Finset Triple} (hs : ∀ a ∈ S, pr a ∈ box (4*r) ∧ a.2.2 ∈ bs (2*m))
    (hmass : ((r^2 : ℕ) : ℝ) * m ≤ d * S.card) :
    ∃ P : Finset ZZ, ((r^2 : ℕ) : ℝ) ≤ 10*d*P.card ∧
      ∀ p ∈ P, p ∈ box (4*r) ∧ times S p ⊆ bs (2*m) ∧
        ((2*m : ℕ) : ℝ) ≤ 324*d*(times S p).card := by
  let B := S.image pr
  have hB : B ⊆ box (4*r) := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact (hs _ ha).1
  have hc : (B.card : ℝ) ≤ 81 * ((r^2 : ℕ) : ℝ) := by
    have hh : B.card ≤ 81 * r^2 := by
      refine (card_le_card hB).trans ?_
      rw [card_box, show 81*r^2 = (9*r)^2 by ring]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hh
  have ht (p : ZZ) : times S p ⊆ bs (2*m) := by
    intro t h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact (hs _ (mem_filter.mp ha).1).2
  let ok (p : ZZ) := 2 * (m : ℝ) ≤ 324*d*(times S p).card
  let P := B.filter ok
  have hbound (p : ZZ) : d * (times S p).card ≤
      (m : ℝ) / 162 + if ok p then d * (5*m) else 0 := by
    split
    · have h : (times S p).card ≤ 5*m := by
        refine (card_le_card (ht p)).trans ?_
        rw [card_bs]; omega
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h : ((times S p).card : ℝ) ≤ 5*m) hd).trans
        (le_add_of_nonneg_left (by positivity))
    · next h => unfold ok at h; linarith only [h]
  have hsum : ((r^2 : ℕ) : ℝ) * m ≤
      81*((r^2 : ℕ) : ℝ)*((m : ℝ)/162) + P.card * (d * (5*m)) := calc
    _ ≤ d * S.card := hmass
    _ = ∑ p ∈ B, d * ((times S p).card : ℝ) := by rw [sum_times S, Finset.mul_sum]
    _ ≤ ∑ p ∈ B, ((m : ℝ)/162 + if ok p then d * (5*m) else 0) :=
      sum_le_sum fun p _ => hbound p
    _ = (B.card : ℝ)*((m : ℝ)/162) + P.card * (d * (5*m)) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl
  refine ⟨P, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
    linarith only [hsum]
  · intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact ⟨hB hp,ht p,by push_cast; exact h⟩

/-! ## A common small list for the matched triples -/

def SmallDenom (K : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ z : ℤ, (q : ℝ) * x = (z : ℝ)

def fractions (K : ℕ) : Finset Tor :=
  image₂ (fun m q : ℕ => (((m : ℝ) / (q+1 : ℕ) * 1 : ℝ) : Tor)) (range K) (range K)

theorem small_fractions [Scale] {K : ℕ → ℕ} (hK : Mild (vn K)) :
    Mild (sz fun i => fractions (K i)) := by
  have h : Mild (sz fun i => range (K i)) := by simpa only [sz, card_range] using hK
  exact h.sz_image₂ h (fun _ m q => (((m : ℝ) / (q+1 : ℕ) * 1 : ℝ) : Tor))

theorem mem_fractions {K : ℕ} {x : ℝ} (h : SmallDenom K x) : (x : Tor) ∈ fractions K := by
  obtain ⟨q,hq,hK,z,he⟩ := h
  have hz : q • (x : Tor) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, he]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨z, by rw [zsmul_eq_mul, mul_one]⟩
  obtain ⟨m,hm,heq⟩ := (AddCircle.nsmul_eq_zero_iff hq).mp hz
  cases q with
  | zero => omega
  | succ q => exact mem_image₂.mpr ⟨m,mem_range.mpr (hm.trans_le hK),q,mem_range.mpr hK,heq⟩

theorem coeff_bounds {r : ℕ} {p : ZZ} (hp : p ∈ box (4*r)) :
    |(pyU p : ℝ)| ≤ 32 * ((r^2 : ℕ) : ℝ) ∧ |(pyV p : ℝ)| ≤ 32 * ((r^2 : ℕ) : ℝ) := by
  have hs {x : ℤ} (hx : x ∈ bs (4*r)) : |(x : ℝ)^2| ≤ 16 * ((r^2 : ℕ) : ℝ) := by
    have hb : |(x : ℝ)| ≤ 4*r := by exact_mod_cast mem_bs_abs.mp hx
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
    push_cast; exact le_of_eq (by ring)
  obtain ⟨hc,hd⟩ := mem_box.mp hp
  have he : |(p.1 : ℝ)^2| + |(p.2 : ℝ)^2| ≤ 32 * ((r^2 : ℕ) : ℝ) := by
    linarith only [hs hc, hs hd]
  rw [pyU, pyV, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_pow]
  exact ⟨(abs_add_le _ _).trans he, (abs_sub _ _).trans he⟩

def expr (F G : ℤ → Tor) (p : ZZ) (t : ℤ) :=
  pyV p • F (pyU p * t) - pyU p • G (pyV p * t)

/-- The small-denominator identity in a hit is exact on the circle. The two
errors from compressing the coefficients cost only the size of the multipliers. -/
theorem approx {r n K : ℕ} {p : ZZ} {t : ℤ} {α β b c : ℝ} {F G : ℤ → Tor}
    (hp : p ∈ box (4*r)) (hr : SmallDenom K ((pyV p : ℝ) * α - pyU p * β))
    (hf : ‖(α : Tor) - F (pyU p * t)‖ ≤ b/n) (hg : ‖(β : Tor) - G (pyV p * t)‖ ≤ c/n) :
    ∃ a ∈ fractions K, ‖expr F G p t - a‖ ≤ (32*(b+c)) * ((r^2 : ℕ) : ℝ) / n := by
  have hmul {a : ℤ} {x : Tor} {d : ℝ} (ha : |(a : ℝ)| ≤ 32 * ((r^2 : ℕ) : ℝ))
      (hx : ‖x‖ ≤ d/n) : ‖a • x‖ ≤ 32 * ((r^2 : ℕ) : ℝ) * (d/n) :=
    (norm_zsmul_le _ _).trans (mul_le_mul ha hx (norm_nonneg _) (by positivity))
  obtain ⟨hu,hv⟩ := coeff_bounds hp
  refine ⟨pyV p • (α : Tor) - pyU p • (β : Tor), ?_, ?_⟩
  · rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      ← AddCircle.coe_sub]
    exact mem_fractions hr
  · rw [expr, norm_sub_rev, sub_sub_sub_comm, ← smul_sub, ← smul_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (hmul hv hf) (hmul hu hg)).trans ?_)
    exact le_of_eq (by ring)

/-! ## Ruzsa extension along each large fibre -/

theorem expr_defect {F G : ℤ → Tor} {B C : Finset Tor}
    (hf : ∀ x y, F (x+y) - F x - F y ∈ B) (hg : ∀ x y, G (x+y) - G x - G y ∈ C)
    (p : ZZ) : ∃ J : Finset Tor, (J.card : ℝ) ≤ (B.card : ℝ) * C.card ∧
      ∀ x y, expr F G p (x+y) - expr F G p x - expr F G p y ∈ J := by
  let φ (a b : Tor) := pyV p • a - pyU p • b
  refine ⟨image₂ φ B C, ?_, ?_⟩
  · exact_mod_cast card_image₂_le φ B C
  intro x y
  refine mem_image₂.mpr ⟨_, hf (pyU p * x) (pyU p * y), _, hg (pyV p * x) (pyV p * y), ?_⟩
  simp only [φ, expr, mul_add, smul_sub]
  abel

theorem extend [Scale] {F G : TF} (hf : Flat F) (hg : Flat G)
    {S : ℕ → Finset Triple} (hd : nH ≪ₛ sz S) {A : ℕ → Finset Tor} (hA : Mild (sz A))
    {b : ℕ → ℝ} (hb : Mild (val b))
    (hs : ∀ᶠ i in U, ∀ a ∈ S i, pr a ∈ box (4*R i) ∧ a.2.2 ∈ bs (2*M i) ∧
      ∃ z ∈ A i, ‖expr (F i) (G i) (pr a) a.2.2 - z‖ ≤ b i * Q i / N i) : TRel F G := by
  obtain ⟨B,hB,hf'⟩ := hf
  obtain ⟨C,hC,hg'⟩ := hg
  obtain ⟨D',hD,hd0,hmass⟩ := hd.bound
  obtain ⟨d,rfl⟩ : ∃ d, val d = D' := Quot.exists_rep _
  rw [abs_of_pos nH_pos, abs_of_nonneg (sz_nonneg _), nH_mul] at hmass
  have hev : ∀ᶠ i in U, ∃ P : Finset ZZ, (Q i : ℝ) ≤ 10*d i*P.card ∧
      ∀ p ∈ P, p ∈ box (4*R i) ∧ times (S i) p ⊆ bs (2*M i) ∧
        ((2*M i : ℕ) : ℝ) ≤ 324*d i*(times (S i) p).card := by
    filter_upwards [R_pos,M_pos,vle.mp hd0,vle.mp hmass,hs] with i hr hm hd' hm' hi
    exact large_fibres hr hm hd' (S := S i) (fun a ha => ⟨(hi a ha).1,(hi a ha).2.1⟩) hm'
  obtain ⟨P,hP⟩ := ev_ex.mp hev
  -- The cardinality and precision losses are uniform over the selected pairs.
  let L (i : ℕ) := max (5*(324*d i)*((A i).card : ℝ)^2 *
    (((B i).card : ℝ) * (C i).card)^2) (b i+b i)
  have hL : Mild (val L) := by
    have hnum := (mild_num 5).mul ((mild_num 324).mul hD)
    exact ((hnum.mul (hA.pow 2)).mul ((hB.mul hC).pow 2)).max (hb.add hb)
  refine ⟨P, L, SLe.intro ((mild_num 10).mul hD) qH_pos.le ?_, hL, ?_⟩
  · exact vle.mpr <| hP.mono fun _ hi => hi.1
  filter_upwards [hP,hs,hf',hg',M_pos,vle.mp hd0] with i hpi hi hfi hgi hm hdi p hp
  obtain ⟨hp',hsub,hden⟩ := hpi.2 p hp
  have ht : ∀ t ∈ times (S i) p, ∃ z ∈ A i,
      ‖expr (F i) (G i) p t - z‖ ≤ b i * Q i / N i := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨ha',rfl⟩ := mem_filter.mp ha
    exact (hi a ha').2.2
  obtain ⟨J,hJ,hdef⟩ := expr_defect hfi hgi p
  obtain ⟨W,hW,hw⟩ := Listed.expand_finite ht hdef (by omega) hsub hden
  refine ⟨hp', W, hW.trans (le_trans ?_ (le_max_left _ _)), ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2) (by positivity)
  · intro t ht'
    obtain ⟨z,hz,he⟩ := hw t (bs_mono (show M i ≤ 2*M i by omega) ht')
    refine ⟨z,hz,he.trans ?_⟩
    rw [← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Fix the two frequencies together before making either selection. -/
structure Match (r m n K : ℕ) (f g : Fn) (a : Triple) (α β : ℝ) : Prop where
  pair_mem : pr a ∈ box (4*r)
  time_mem : a.2.2 ∈ bs (2*m)
  left : shift pyU a ≠ 0 ∧ 1 ≤ (K : ℝ) * ‖amb n f (shift pyU a) α‖
  right : shift pyV a ≠ 0 ∧ 1 ≤ (K : ℝ) * ‖amb n g (shift pyV a) β‖
  rat : SmallDenom K ((pyV (pr a) : ℝ) * α - pyU (pr a) * β)

theorem assign {r m n K : ℕ} {f g : Fn} {S : Finset Triple}
    (h : ∀ a ∈ S, HitAt r m n K f g a) :
    ∃ α β : Triple → ℝ, ∀ a ∈ S, Match r m n K f g a (α a) (β a) := by
  have hw : ∀ a ∈ S, ∃ α β, Match r m n K f g a α β := by
    intro a ha
    obtain ⟨hp,ht,ht',hu,hv,α,β,hα,hβ,he⟩ := h a ha
    exact ⟨α,β,hp,ht,⟨mul_ne_zero hu ht',hα⟩,⟨mul_ne_zero hv ht',hβ⟩,he⟩
  choose! α β hαβ using hw
  exact ⟨α,β,hαβ⟩

end LinkLift

open LinkLift in
/-- Lift linked ambiguity data to two flat functions. Their rational relation
holds up to a small list on every time in `bM` for a dense set of pairs. -/
theorem lift_linked [Scale] (ha : AmbFlat) {f g : Fam} (hf : Bdd f) (hg : Bdd g)
    (h : Linked f g) :
    ∃ F G : TF, Flat F ∧ Flat G ∧ NearAmb f F ∧ NearAmb g G ∧ TRel F G := by
  obtain ⟨S,K,hK,hd,hs⟩ := h
  obtain ⟨α,hα⟩ := ev_ex.mp (hs.mono fun _ hi => assign hi)
  obtain ⟨β,hw⟩ := ev_ex.mp hα
  obtain ⟨T,F,b,hT,hF,hnF,hb,ht⟩ := compress ha hf (w := pyU) (.inl rfl) hd hK (α := α)
    (hw.mono fun _ hi a ha' => (hi a ha').left)
  obtain ⟨V,G,c,hV,hG,hnG,hc,hv⟩ := compress ha hg (w := pyV) (.inr rfl) hT hK (α := β)
    ((hw.and ht).mono fun _ hi a ha' => (hi.1 a (hi.2.1 ha')).right)
  refine ⟨F,G,hF,hG,hnF,hnG,?_⟩
  refine LinkLift.extend hF hG hV (small_fractions hK) (b := fun i => 32 * (b i + c i))
    ((mild_num 32).mul (hb.add hc)) ?_
  filter_upwards [hw,ht,hv] with i hwi hti hvi a ha'
  have hta := hvi.1 ha'
  have hi := hwi a (hti.1 hta)
  exact ⟨hi.pair_mem,hi.time_mem,approx (F := F i) (G := G i) (t := a.2.2)
    hi.pair_mem hi.rat (hti.2 a hta) (hvi.2 a ha')⟩

end E773
