import Submission.Local
import Submission.Control

/-! # Coarse estimate for diagonal raw contributions, independent of the hue table

For a diagonal slot the two endpoint labels agree. At a fixed pair of carry
bits the sum and quadratic sum of the two `x` coordinates determine those roots
as an unordered pair; hence at most eight first `x` coordinates counting all
carry options. The first `y` is forced by the root and nonzero slope. This
counts diagonal contributions before masking, including all possible hues.
-/
namespace Erdos66.Roll.Diag4
open Finset

lemma low_options {a b n L : ℕ} (hL : 0 < L) (hab : a+b=n) (h : a%L=b%L) :
    a % L ∈ ({n % L / 2, (n % L + L) / 2} : Finset ℕ) := by
  have hr := Nat.mod_lt a hL
  have hs : (a%L + a%L)%L = n%L := by rw [← hab, Nat.add_mod a b, ← h]
  by_cases ht : a%L+a%L<L
  · rw [Nat.mod_eq_of_lt ht] at hs
    simp only [mem_insert, mem_singleton]; omega
  · have hle := le_of_not_gt ht
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega : a%L+a%L-L<L)] at hs
    simp only [mem_insert, mem_singleton]; omega

lemma high_option {a b n U : ℕ} (hU : 0 < U) (hab : a+b=n) (h : a/U=b/U) :
    a/U=n/U/2 := by
  rw [←hab, Nat.add_div hU, ←h]; split <;> omega

section plane
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def planarX (X Y : K) : Finset K := univ.filter (fun x ↦ x^2 + (X-x)^2 = Y)

theorem card_planarX (X Y : K) (h2 : (2:K) ≠ 0) : #(planarX X Y) ≤ 2 := by
  rcases (planarX X Y).eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [h]
  · refine (card_le_card (t:={z,X-z}) ?_).trans card_le_two
    intro x hx
    have hz' := (mem_filter.mp hz).2
    have hx' := (mem_filter.mp hx).2
    have h : 2*(x-z)*(x+z-X) = 0 := by linear_combination hx' - hz'
    rcases mul_eq_zero.mp h with hh|hh
    · rcases mul_eq_zero.mp hh with hh|hh
      · exact (h2 hh).elim
      · simp [sub_eq_zero.mp hh]
    · have xs : x=X-z := by linear_combination hh
      simp [xs]

end plane

private lemma target (p D a b n : ℕ) (hD : 0 < D) (hab : a+b=n) :
    ∃ e < 2, ((a/D%p : ℕ) : ZMod p) + (b/D%p : ℕ) = (n/D%p : ℕ) - (e:ℕ) := by
  subst n; rw [Nat.add_div hD]
  split
  · exact ⟨1,by decide,by simp⟩
  · exact ⟨0,by decide,by simp⟩

private lemma x_sum (M : Model) (c a b n : ℕ) (hU : 0 < M.U c) (hab : a+b=n) :
    ∃ d < 2, ((M.x c a) : ZMod (M.p c)) + M.x c b = M.x c n - (d : ℕ) := by
  unfold Model.x Model.block
  simp only [Nat.div_div_eq_div_mul]
  exact target _ _ _ _ _ (Nat.mul_pos hU (M.b_pos _)) hab

private lemma y_sum (M : Model) (c a b n : ℕ) (hU : 0 < M.U c) (hab : a+b=n) :
    ∃ e < 2, ((M.y c a) : ZMod (M.p c)) + M.y c b = M.y c n - (e : ℕ) := by
  unfold Model.y Model.block
  simp only [Nat.div_div_eq_div_mul]
  exact target _ _ _ _ _ (Nat.mul_pos hU (Nat.mul_pos (Nat.mul_pos (M.b_pos _) (M.prime_p _).pos) (M.b_pos _))) hab

private lemma raw_ZMod {M : Model} {c t a : ℕ} (ha : M.raw t a) (hc : c∈M.wall t) :
    (M.y c a : ZMod (M.p c)) * M.slope c (M.label t a) = M.x c a^2 := by
  have h := congrArg (Nat.cast (R:=ZMod (M.p c))) (ha c hc)
  simpa using h

private def pack (b p u v x y : ℕ) : ℕ := u+b*(x+p*(v+b*y))

private lemma pack_eq (M : Model) (c a : ℕ) :
    pack (M.b c) (M.p c) (M.buf₀ c a) (M.buf₁ c a) (M.x c a) (M.y c a) = M.block c a % M.rad c := by
  have h : M.rad c = M.b c * (M.p c * (M.b c * M.p c)) := by unfold Model.rad; ring
  simp only [h, Nat.mod_mul, pack, Model.buf₀, Model.buf₁, Model.x, Model.y, Nat.div_div_eq_div_mul]

/-- All possible first endpoint field digits with fixed label `i`, ignoring all
hues. We need only sets and cardinality bounds here, not equality to the raw pairs. -/
noncomputable def chartChoices (M : Model) (c n i : ℕ) : Finset ℕ := by
  letI : Fact (M.p c).Prime := ⟨M.prime_p c⟩
  let u := (M.slope c i : ZMod (M.p c))
  exact (range 2 ×ˢ range 2).biUnion fun h ↦
    ((range (M.b c) ×ˢ range (M.b c)) ×ˢ
      planarX ((M.x c n : ZMod (M.p c)) - h.1) (u * ((M.y c n : ZMod (M.p c)) - h.2))).image
      fun k ↦ pack (M.b c) (M.p c) k.1.1 k.1.2 k.2.val ((k.2^2) / u).val

theorem card_chartChoices (M : Model) (c n i : ℕ) (hp : (2:ZMod (M.p c)) ≠ 0) :
    #(chartChoices M c n i) ≤ 8*(M.b c)^2 := by
  let : Fact (M.p c).Prime := ⟨M.prime_p c⟩
  unfold chartChoices
  apply (card_biUnion_le_card_mul _ _ (M.b c * M.b c * 2) fun h _ ↦ ?_).trans
  · simp; ring_nf; rfl
  · apply card_image_le.trans
    simp only [card_product, card_range]
    gcongr
    exact card_planarX _ _ hp

private lemma chartChoices_mem (M : Model) (c n t a b i : ℕ) (hU : 0 < M.U c) (hab : a+b=n)
    (ha : M.raw t a) (hb : M.raw t b) (hc : c∈M.wall t)
    (hia : M.label t a=i) (hib : M.label t b=i) (hn : (M.slope c i : ZMod (M.p c)) ≠ 0) :
    M.block c a % M.rad c ∈ chartChoices M c n i := by
  let : Fact (M.p c).Prime := ⟨M.prime_p c⟩
  have ha' := raw_ZMod ha hc
  have hb' := raw_ZMod hb hc
  rw [hia] at ha'
  rw [hib] at hb'
  obtain ⟨d,hd,hxd⟩ := x_sum M c a b n hU hab
  obtain ⟨e,he,hye⟩ := y_sum M c a b n hU hab
  unfold chartChoices
  apply mem_biUnion.mpr
  refine ⟨(d,e), mem_product.mpr ⟨mem_range.mpr hd, mem_range.mpr he⟩,?_⟩
  apply mem_image.mpr
  refine ⟨((M.buf₀ c a,M.buf₁ c a),(M.x c a : ZMod (M.p c))),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (M.b_pos _)),mem_range.mpr (Nat.mod_lt _ (M.b_pos _))⟩
  · apply mem_filter.mpr ⟨mem_univ _,?_⟩
    dsimp only; rw [← hxd, add_sub_cancel_left, ←ha', ←hb', ←hye]; ring
  · dsimp only
    rw [← (eq_div_iff hn).mpr ha', ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show M.x c a < _ from Nat.mod_lt _ (M.prime_p _).pos),
      Nat.mod_eq_of_lt (show M.y c a < _ from Nat.mod_lt _ (M.prime_p _).pos)]
    exact pack_eq ..


/-- Encodes possible successive quotients between places `l` and `l+d`.
The upper quotient is prescribed to equal `q`. -/
def words (M : Model) (C : ℕ→Finset ℕ) (q : ℕ) : ℕ → ℕ → Finset ℕ
  | _l, 0 => {q}
  | l, d+1 => ((C l) ×ˢ words M C q (l+1) d).image (fun k ↦ k.1 + M.rad l * k.2)

lemma words_mem (M : Model) (C : ℕ→Finset ℕ) (q a l d : ℕ)
    (hhi : a/M.U (l+d)=q)
    (hc : ∀ c∈Ico l (l+d), M.block c a % M.rad c ∈ C c) : a/M.U l ∈ words M C q l d := by
  induction d generalizing l with
  | zero => simpa [words] using hhi
  | succ d ih =>
    have hq : a/M.U (l+1+d)=q := by rw [show l+1+d=l+(d+1) by omega]; exact hhi
    refine mem_image.mpr ⟨(M.block l a % M.rad l, a/M.U (l+1)), mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact hc _ (mem_Ico.mpr (by omega))
    · apply ih (l+1) hq
      intro c h; exact hc _ (mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp h; omega))
    · dsimp only [Model.U, Model.block]; rw [← Nat.div_div_eq_div_mul, Nat.mod_add_div]

lemma card_words (M : Model) (C : ℕ→Finset ℕ) (q l d W : ℕ)
    (hc : ∀ c∈Ico l (l+d), #(C c) ≤ W) : #(words M C q l d) ≤ W^d := by
  induction d generalizing l with
  | zero => simp [words]
  | succ d ih =>
    apply card_image_le.trans
    rw [card_product, pow_succ']
    apply Nat.mul_le_mul (hc _ (mem_Ico.mpr (by omega)))
    apply ih
    intro c h; exact hc _ (mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp h; omega))

private lemma all_U_pos (M : Model) (c : ℕ) : 0 < M.U c := by
  induction c with
  | zero => exact M.seed_pos
  | succ c ih => exact Nat.mul_pos ih (pow_pos (Nat.mul_pos (M.b_pos _) (M.prime_p _).pos) _)

/-- Uniform, unconditional-in-the-mask raw diagonal estimate for one epoch.
If a slot agrees but the keys themselves differ, it is included as well. -/
theorem pairs_diag_le (M : Model) (n s B : ℕ)
    (hk : M.k s ∣ M.L s) (hb : ∀ c ∈ M.wall s, M.b c ≤ B)
    (hp : ∀ c ∈ M.wall s, (2:ZMod (M.p c)) ≠ 0)
    (hu : ∀ c ∈ M.wall s, ∀ i<M.k s, (M.slope c i : ZMod (M.p c)) ≠ 0) :
    #(M.pairs n s s (M.diag s s)) ≤ 2 * (8*B^2)^(s-M.left s) := by
  classical
  let l := M.left s
  let d := s-l
  let L := M.L s
  let U := M.U s
  let q := n/U/2
  let lows : Finset ℕ := {n%L/2,(n%L+L)/2}
  let C := fun (r : ℕ) ↦ fun c ↦ chartChoices M c n (r%M.k s)
  let E := fun r ↦ (words M (C r) q l d).image fun k ↦ (r+L*k, n-(r+L*k))
  have hlen : l+d=s := by dsimp only [d,l]; have := M.left_le s; omega
  have hwall : Ico l (l+d)=M.wall s := by rw [hlen]; rfl
  have hC (r c : ℕ) (hc : c∈Ico l (l+d)) : #((C r) c) ≤ 8*B^2 := by
    rw [hwall] at hc
    apply (card_chartChoices M c n _ (hp c hc)).trans; gcongr; exact hb c hc
  calc #(M.pairs n s s (M.diag s s)) ≤ #(lows.biUnion E) := by
          apply card_le_card
          rintro ⟨a,b⟩ h
          have hh := mem_filter.mp h
          have hab : a+b=n := by simpa using hh.1
          rcases hh.2 with ⟨_,_,_,_,ha,hb',_,hl,hq'⟩
          have hqa : a/U=q := high_option (all_U_pos M _) hab hq'
          have hilb : M.label s b = a%L % M.k s := by
            unfold Model.label; dsimp only [L]; rw [hl,Nat.mod_mod_of_dvd _ hk]
          refine mem_biUnion.mpr ⟨a%L, low_options (all_U_pos M _) hab hl,?_⟩
          refine mem_image.mpr ⟨a/L,?_,?_⟩
          · apply words_mem M (C (a%L)) q a l d (hlen ▸ hqa)
            intro c hc; rw [hwall] at hc
            exact chartChoices_mem M c n s a b _ (all_U_pos M _) hab ha hb' hc
              (Nat.mod_mod_of_dvd _ hk).symm hilb (hu c hc _ (Nat.mod_lt _ (M.k_pos _)))
          · simp [Nat.mod_add_div,hab.symm]
       _ ≤ #lows * (8*B^2)^d := by
          apply card_biUnion_le_card_mul; intro r _; exact card_image_le.trans (card_words M (C r) q l d _ (hC r))
       _ ≤ _ := Nat.mul_le_mul_right _ card_le_two

open Filter Finset

/-- Buffer envelope for all epochs inside the schedule's current window. -/
def bMax (j : ℕ) : ℕ := 2^(j+2)

/-- Uniform raw cardinality allowance. Width ≤ d+1 is sufficient. -/
def rawMax (d j : ℕ) : ℕ := 2 * (8*(bMax j)^2)^(d+1)

def stageGood : Test := fun d j ell ↦ (rawMax d j : ℝ) * (d+2:ℝ)^10 ≤ ell

theorem stageGood_admissible : stageGood.admissible := by
  apply Eventually.of_forall; intro d
  apply Eventually.of_forall; intro j
  exact eventually_ge_atTop _

theorem mixed_diag_empty (M : Model) (n r s : ℕ) (h : r ≠ s) :
    M.pairs n r s (M.diag r s) = ∅ := by classical simp [Model.pairs,Model.diag,h]

/-- All number-theoretic hypotheses on a near slice. The nonlinear size constraint
is separate (`stageGood`); these are eventual *structural* features of the grid. -/
structure NearStruct (M : Model) (d j s : ℕ) : Prop where
  width_le : s-M.left s ≤ d+1
  buffer_le : ∀ c ∈ M.wall s, M.b c ≤ bMax j
  k_dvd : M.k s ∣ M.L s
  odd : ∀ c ∈ M.wall s, (2 : ZMod (M.p c)) ≠ 0
  slope_ne : ∀ c ∈ M.wall s, ∀ i < M.k s, (M.slope c i : ZMod (M.p c)) ≠ 0

lemma NearStruct.diag_le {M : Model} {d j s : ℕ} (h : NearStruct M d j s) (n : ℕ) :
    #(M.pairs n s s (M.diag s s)) ≤ rawMax d j := by
  refine (pairs_diag_le M n s (bMax j) h.k_dvd h.buffer_le h.odd h.slope_ne).trans ?_
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by unfold bMax; positivity) h.width_le

theorem diag_le_of_stageGood {M : Model} {n d j r s : ℕ} {ell : ℝ}
    (h : NearStruct M d j r) (he : stageGood d j ell) :
    (#(M.pairs n r s (M.diag r s)):ℝ) ≤ ell / (d+2:ℝ)^10 := by
  have hraw : #(M.pairs n r s (M.diag r s)) ≤ rawMax d j := by
    rcases eq_or_ne r s with rfl|hrs
    · exact h.diag_le n
    · simp [mixed_diag_empty _ _ _ _ hrs]
  refine (le_div_iff₀ (by positivity)).mpr ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hraw) (by positivity)).trans he

private lemma prefix_lower (M : Model) {u t : ℕ} (hut : u ≤ t) :
    Real.log (M.U u) ≤ Real.log (M.N t) := by
  have mono : Monotone M.U := monotone_nat_of_le_succ (fun c ↦
    Nat.le_mul_of_pos_right (M.U c) (show 0 < M.rad c from pow_pos (Nat.mul_pos (M.b_pos _) (M.prime_p _).pos) _))
  apply Real.log_le_log (by exact_mod_cast all_U_pos M u)
  exact_mod_cast (mono hut).trans (Nat.le_mul_of_pos_right (M.U t) (show 0<M.L t from all_U_pos M _))

/-- A universal actual-stage wrapper. Uses only the announced fields of `Grid9`:
its width-round-local structural assertions and the joint clock-meets condition. -/
theorem eventual_diag {M : Model} {D J : ℕ → ℕ}
    (hs : ∀ᶠ t in atTop, ∀ r ∈ Icc (t-1) t, NearStruct M (D t) (J t) r)
    (hm : M.meets D J stageGood) :
    ∀ᶠ t in atTop, ∀ n r s : ℕ, r ∈ Icc (t-1) t →
      (#(M.pairs n r s (M.diag r s)):ℝ) ≤ Real.log (M.N t) / (D t+2:ℝ)^10 := by
  have hlo : ∀ᶠ t in atTop, Real.log (M.U (t-6*D t-10)) ≤ Real.log (M.N t) :=
    Eventually.of_forall (fun t ↦ prefix_lower M (by omega))
  filter_upwards [M.meets_self hm _ hlo, hs] with t ht hst
  intro n r s hr
  exact diag_le_of_stageGood (hst r hr) ht

end Erdos66.Roll.Diag4

