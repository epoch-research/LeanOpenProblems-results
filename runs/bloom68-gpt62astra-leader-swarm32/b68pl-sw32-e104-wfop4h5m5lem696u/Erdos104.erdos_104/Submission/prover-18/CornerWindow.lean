import Submission.CuttingSample
import Submission.OctantCaps

/-! Linear-complexity double sampling and sparse octant tiles. -/

namespace Erdos104.CornerWindow
open Finset Cutting
noncomputable section

/-- Double sampling with a *linear* catalogue bound. Each conflict label carries at
most `M` true marks. The parameter `p` is the independent sampling probability. -/
theorem linear_cell {I X T : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype T]
    {δ M p : ℝ} {d h : ℕ} (hδ : 0<δ) (hM : 0<M) (hp : 0<p) (hp' : p≤1)
    (hn : 1 ≤ Fintype.card I * p) (hH : h*p ≤ 1/2)
    (D L : T → Finset I) (hDL : ∀ t, Disjoint (D t) (L t)) (hD : ∀ t, (D t).card≤d)
    (H : X → Finset I) (hh : ∀ x, (H x).card ≤ h)
    (μ : T → ℝ) (hm : ∀ t, μ t ≤ M*(L t).card)
    (hd : δ*M*Fintype.card I ≤ Fintype.card X)
    (hN : ∀ R : Finset I, (∑ t : T, if Cutting.present (D t) (L t) R then 1 else 0 : ℝ) ≤ 2*R.card+1)
    (hC : ∀ R : Finset I, (∑ x : X, if Disjoint R (H x) then 1 else 0 : ℝ) ≤
      ∑ t : T, if Cutting.present (D t) (L t) R then μ t else 0) :
    ∃ t, p*(L t).card ≤ max 1 (cutoff (δ/(20*2^d))) ∧ δ*M/20 < p*μ t := by
  classical
  let n : ℝ := Fintype.card I
  let x : ℝ := Fintype.card X
  let β := δ/20
  let η := δ/(20*2^d)
  have hη : 0<η := by dsimp [η]; positivity
  have hβ : 0<β := by dsimp [β]; positivity
  have hηβ : (2:ℝ)^d * η = β := by dsimp [η,β]; field_simp
  have hnp : 1 ≤ n*p := hn
  have hn' : 0 ≤ n := by dsimp [n]; positivity
  have Hcard (q : ℝ) (hq : 0 ≤ q) (hle : q ≤ p) : ∑ t, prob q (D t) (L t) ≤ 3*(n*p) := by
    have hh' := count_expect q D L hDL (fun _ => 1)
    simp only [mul_one] at hh'
    calc
      _ ≤ ∑ R : Finset I, wt q R * (2*R.card+1) := by
        rw [← hh']; exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hN R) (wt_nonneg hq (hle.trans hp') R)
      _ = 2*(n*q)+1 := by simp_rw [mul_add,mul_one, mul_left_comm (wt q _) 2, sum_add_distrib,←mul_sum]; rw [expect_card,sum_wt]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hle hn']
  have Hmass : x/2 ≤ ∑ t, prob p (D t) (L t) * μ t := by
    calc
      x/2 = ∑ _ : X, (1/2:ℝ) := by simp [x]; ring
      _ ≤ ∑ i, (1-p)^(H i).card := by
        apply sum_le_sum; intro i _
        have HL := one_add_mul_le_pow (a := -p) (show -2 ≤ -p by linarith) (H i).card
        have HH : (↑(H i).card:ℝ)*p ≤ h*p := mul_le_mul_of_nonneg_right (by exact_mod_cast hh i) hp.le
        rw [sub_eq_add_neg]; linarith
      _ ≤ _ := by
        rw [← avoidance_expect, ← count_expect p D L hDL]; exact sum_le_sum fun R _ =>
          mul_le_mul_of_nonneg_left (hC R) (wt_nonneg hp.le hp' R)
  by_contra! hf
  have hp2 : 0 ≤ p/2 := by positivity
  have hple : p/2 ≤ p := by linarith
  have Hsingle (t : T) : p*(prob p (D t) (L t)*μ t) ≤
      β*M*(prob p (D t) (L t) + prob (p/2) (D t) (L t)) := by
    let z := p*(L t).card
    have hp1' := prob_nonneg hp.le hp' (D t) (L t)
    have hp2' := prob_nonneg hp2 (hple.trans hp') (D t) (L t)
    by_cases hg : z ≤ max 1 (cutoff η)
    · have hlow : p*μ t ≤ β*M := by simpa [β, mul_div_right_comm] using hf t hg
      nlinarith [mul_le_mul_of_nonneg_right hlow hp1', mul_nonneg (mul_nonneg hβ.le hM.le) hp2']
    · have hz1 : 1 ≤ z := (le_max_left ..).trans (le_of_not_ge hg)
      have hzz : z * Real.exp (-(z/2)) ≤ η := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (cutoff_spec hη ((le_max_right ..).trans (le_of_not_ge hg)))
        nlinarith
      have hhpow : (2:ℝ)^(D t).card ≤ 2^d := pow_le_pow_right₀ (by norm_num) (hD t)
      have hdec : prob p (D t) (L t) ≤ 2^d*Real.exp (-(z/2))*prob (p/2) (D t) (L t) :=
        (prob_decay hp hp' _ _).trans (by gcongr)
      calc
        _ ≤ M*z*prob p (D t) (L t) := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left (hm t) (mul_nonneg hp.le hp1')]
        _ ≤ M*z*(2^d*Real.exp (-(z/2))*prob (p/2) (D t) (L t)) := mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = M*(2^d*(z*Real.exp (-(z/2))))*prob (p/2) (D t) (L t) := by ring
        _ ≤ M*(2^d*η)*prob (p/2) (D t) (L t) := by gcongr
        _ ≤ _ := by rw [hηβ]; nlinarith [mul_nonneg (mul_nonneg hβ.le hM.le) hp1']
  have HS := sum_le_sum (s := univ) (fun t _ => Hsingle t)
  simp only [← mul_sum,sum_add_distrib] at HS
  have hbig := mul_le_mul_of_nonneg_left Hmass hp.le
  have hv := add_le_add (Hcard p hp.le le_rfl) (Hcard (p/2) hp2 hple)
  have hv' := mul_le_mul_of_nonneg_left hv (mul_nonneg hβ.le hM.le)
  change δ*M*n ≤ x at hd
  dsimp [β] at hv' HS
  nlinarith [mul_le_mul_of_nonneg_right hd hp.le, mul_pos (mul_pos hδ hM) (lt_of_lt_of_le (by norm_num) hnp)]

open OctantCaps
variable {A B E : Type*}

/-- Rank the column labels distinctly, but put the query *before* its ties, preserving
all strict comparisons between data labels and queries. -/
private def base [Fintype B] (f : B → ℝ) (x : ℝ) : ℕ := (univ.filter (fun i => f i < x)).card
private def cut [Fintype B] (f : B → ℝ) (x : ℝ) : ℕ := base f x * Fintype.card B
private def rank [Fintype B] (f : B → ℝ) (b : B) : ℕ := cut f (f b) + ((Fintype.equivFin B b).val)

private lemma rank_inj [Fintype B] (f : B → ℝ) : Function.Injective (rank f) := by
  intro i j hij
  have he := congrArg (· % Fintype.card B) hij
  apply (Fintype.equivFin B).injective; apply Fin.ext
  simpa only [rank,cut,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (Fintype.equivFin B i).isLt,
    Nat.mod_eq_of_lt (Fintype.equivFin B j).isLt] using he

private lemma rank_lt_cut [Fintype B] (f : B → ℝ) (b : B) (x : ℝ) : rank f b < cut f x ↔ f b < x := by
  have hs {s t : ℝ} (h : s ≤ t) : univ.filter (fun i => f i < s) ⊆ univ.filter (fun i => f i < t) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le h⟩
  by_cases h : f b < x
  · have hlt : base f (f b) < base f x := card_lt_card ((ssubset_iff_of_subset (hs h.le)).mpr
      ⟨b, by simp [h], by simp⟩)
    have hm := Nat.mul_le_mul_right (Fintype.card B) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hm
    exact iff_of_true ((Nat.add_lt_add_left (Fintype.equivFin B b).isLt _).trans_le hm) h
  · have hh := Nat.mul_le_mul_right (Fintype.card B) (card_le_card (hs (le_of_not_gt h)))
    have : cut f x ≤ cut f (f b) := hh
    exact iff_of_false (not_lt.mpr (this.trans (Nat.le_add_right ..))) h

/-- Convert any strict three-coordinate query table into the tie-free octant representation. -/
def ranked [Fintype B] (g : B → ℝ × ℝ × ℝ) : Chart B :=
  ⟨fun b => ((rank (fun i => (g i).1) b : ℤ) : V),
   fun b => ((rank (fun i => (g i).2.1) b : ℤ) : V),
   fun b => ((rank (fun i => (g i).2.2) b : ℤ) : V)⟩

def query [Fintype B] (g : B → ℝ × ℝ × ℝ) (t : ℝ × ℝ × ℝ) : Box :=
  (((cut (fun i => (g i).1) t.1 : ℤ) : V), ((cut (fun i => (g i).2.1) t.2.1 : ℤ) : V),
   ((cut (fun i => (g i).2.2) t.2.2 : ℤ) : V))

lemma ranked_hit [Fintype B] (g : B → ℝ × ℝ × ℝ) (t : ℝ × ℝ × ℝ) (b : B) :
    (ranked g).hit (query g t) b ↔ (g b).1 < t.1 ∧ (g b).2.1 < t.2.1 ∧ (g b).2.2 < t.2.2 := by
  simp only [ranked,query,Chart.hit,WithTop.coe_lt_coe,Int.ofNat_lt,rank_lt_cut]

lemma ranked_injs [Fintype B] (g : B → ℝ × ℝ × ℝ) :
    Function.Injective (ranked g).x ∧ Function.Injective (ranked g).y ∧ Function.Injective (ranked g).z := by
  have H (f : B → ℝ) : Function.Injective (fun b => ((rank f b : ℤ) : V)) :=
    WithTop.coe_injective.comp (Int.ofNat_injective.comp (rank_inj _))
  exact ⟨H _,H _,H _⟩

set_option maxHeartbeats 1500000 in
/-- A dense collection of shallow queries has a box containing many complete query
stars, with a controlled number of data points. -/
theorem octant_cell [Fintype E] [Fintype B] [DecidableEq B] (g : B → ℝ × ℝ × ℝ)
    (q : E → ℝ × ℝ × ℝ) (b : E → B)
    (covered : ∀ e, (ranked g).hit (query g (q e)) (b e))
    {δ p : ℝ} {M h : ℕ} (hδ : 0<δ) (hM : 0<M) (hp : 0<p) (hp' : p ≤ 1)
    (hn : 1 ≤ Fintype.card B * p) (hsmall : h*p ≤ 1/2)
    (hQ : ∀ e, ((ranked g).conflict univ (query g (q e))).card ≤ h)
    (hcap : ∀ y, (univ.filter fun e => b e = y).card ≤ M)
    (hd : δ*M*Fintype.card B ≤ Fintype.card E) :
    ∃ c : Box,
      p*((ranked g).conflict univ c).card ≤ max 1 (cutoff (δ/(20*2^3))) ∧
      δ*M/20 < p*(univ.filter (fun e => query g (q e) ≤ c)).card := by
  classical
  let P := ranked g
  let Q := fun e => query g (q e)
  let U := (univ : Finset B)
  let Z := P.catalogue U
  let D := fun z : Z => P.definers U z
  let L := fun z : Z => P.conflict U z
  let H := fun e => P.conflict U (Q e)
  let allQ := fun c : Box => (univ : Finset E).filter (Q · ≤ c)
  let μ := fun z : Z => (↑(allQ z).card : ℝ)
  obtain ⟨hx,hy,hz⟩ := ranked_injs g
  have Hμ (z : Z) : μ z ≤ M*(L z).card := by
    change ((allQ z).card:ℝ) ≤ M*(L z).card
    exact_mod_cast card_le_mul_card_image_of_maps_to (f := b) (s := allQ z) (t := L z) (fun e he => by
      have hh := (mem_filter.mp he).2
      have h0 := covered e
      exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le h0.1 hh.1,
        lt_of_lt_of_le h0.2.1 hh.2.1,lt_of_lt_of_le h0.2.2 hh.2.2⟩) M
      (fun y _ => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hcap y))
  have hn' (R : Finset B) : (∑ z : Z, if Cutting.present (D z) (L z) R then 1 else 0 : ℝ) ≤ 2*R.card+1 := by
    have hval : (P.present U R).card = ∑ z : Z, if Cutting.present (D z) (L z) R then 1 else 0 := by
      rw [Chart.present,card_filter]
      convert! (sum_attach Z (fun z => if Cutting.present (P.definers U z) (P.conflict U z) R then (1:ℕ) else 0)).symm using 1
      apply sum_congr rfl; intro z _; by_cases h : Cutting.present (P.definers U z) (P.conflict U z) R <;>
        simp_all only [Cutting.present, if_false]
    have hbound := P.present_card (subset_univ R) hx.injOn hy.injOn hz.injOn
    rw [hval] at hbound
    exact_mod_cast hbound
  have hcov (R : Finset B) : (∑ e : E, if Disjoint R (H e) then 1 else 0 : ℝ) ≤
      ∑ z : Z, if Cutting.present (D z) (L z) R then μ z else 0 := by
    let S := P.present U R
    let Pts := (univ : Finset E).filter (fun e => Disjoint R (H e))
    have hsub : Pts ⊆ S.biUnion allQ := by
      intro e he
      have hdj := (mem_filter.mp he).2
      obtain ⟨z,hz',hq'⟩ := P.present_cover (subset_univ R) hx.injOn hy.injOn hz.injOn (q := Q e) (fun y hy H =>
        Finset.disjoint_left.mp hdj hy (mem_filter.mpr ⟨mem_univ _,H⟩))
      exact mem_biUnion.mpr ⟨z,hz',mem_filter.mpr ⟨mem_univ _,hq'⟩⟩
    have hbound := (card_le_card hsub).trans card_biUnion_le
    have hvals : (∑ z∈S, (allQ z).card) = ∑ z : Z, if Cutting.present (D z) (L z) R then (allQ z).card else 0 := by
      dsimp [S, Chart.present]
      rw [sum_filter]
      convert! (sum_attach Z (fun z => if Cutting.present (P.definers U z) (P.conflict U z) R then (allQ z).card else 0)).symm using 1
      apply sum_congr rfl; intro z _; by_cases h : Cutting.present (P.definers U z) (P.conflict U z) R <;>
        simp_all only [Cutting.present, if_false]
    rw [hvals, show Pts.card = _ from card_filter _ _] at hbound
    dsimp only [μ]; exact_mod_cast hbound
  obtain ⟨z,hh,hh'⟩ := linear_cell (h := h) (d := 3) hδ (by exact_mod_cast hM) hp hp' hn hsmall D L
    (fun z => P.disjoint_lists U z) (fun z => P.card_definers U z hx.injOn hy.injOn hz.injOn)
    H hQ μ Hμ hd hn' hcov
  exact ⟨z,hh,hh'⟩

/-- After assigning one query to each row, the box captures its rows in their entirety.
In particular a minimum row degree `m` controls the number of active rows. -/
theorem tile [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [DecidableEq A]
    (g : B → ℝ × ℝ × ℝ) (q : A → ℝ × ℝ × ℝ) (a : E → A) (b : E → B)
    (covered : ∀ e, (ranked g).hit (query g (q (a e))) (b e))
    {δ p : ℝ} {M m h : ℕ} (hδ : 0 < δ) (hM : 0 < M) (hp : 0 < p) (hp' : p ≤ 1)
    (hn : 1 ≤ Fintype.card B * p) (hsmall : h*p ≤ 1/2)
    (hQ : ∀ e, ((ranked g).conflict univ (query g (q (a e)))).card ≤ h)
    (hcap : ∀ y, (univ.filter fun e => b e = y).card ≤ M)
    (hmin : ∀ e, m ≤ (univ.filter fun e' => a e'=a e).card)
    (hd : δ*M*Fintype.card B ≤ Fintype.card E) :
    ∃ S : Finset E, δ*M/20 < p*S.card ∧
      p*(S.image b).card ≤ max 1 (cutoff (δ/160)) ∧
      p*(m*(S.image a).card) ≤ M * max 1 (cutoff (δ/160)) := by
  classical
  obtain ⟨c,hc,hc'⟩ := octant_cell g (fun e => q (a e)) b covered hδ hM hp hp' hn hsmall hQ hcap hd
  norm_num only [Nat.cast_ofNat, Nat.reducePow, Nat.reduceMul, Nat.cast_pow] at hc
  let S := univ.filter fun e => query g (q (a e)) ≤ c
  let L := (ranked g).conflict univ c
  have hSb : ∀ e ∈ S, b e ∈ L := by
    intro e he
    have h := covered e
    have hs := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,h.1.trans_le hs.1,h.2.1.trans_le hs.2.1,h.2.2.trans_le hs.2.2⟩
  have hmuc := card_le_mul_card_image_of_maps_to hSb M (fun i _ =>
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hcap i))
  have hm' : m*(S.image a).card ≤ S.card := by
    calc
      _ = ∑ _ ∈ S.image a, m := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ S.image a, (S.filter (fun e => a e=i)).card := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨e,he,rfl⟩ := mem_image.mp hi
        apply (hmin e).trans (card_le_card _)
        intro e' he'
        have heq := (mem_filter.mp he').2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,heq ▸ (mem_filter.mp he).2⟩,heq⟩
      _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_le_card (filter_subset ..)
  have Starget := mul_le_mul_of_nonneg_left (show ((S.image b).card:ℝ) ≤ L.card by
    exact_mod_cast card_le_card (image_subset_iff.mpr hSb)) hp.le
  change p*(L.card:ℝ) ≤ _ at hc
  refine ⟨S,hc',Starget.trans hc,?_⟩
  calc
    _ ≤ p*(M*(L.card:ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hm'.trans hmuc) hp.le
    _ = M * (p*L.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

private lemma sub_count {s : Finset E} (v : E → Prop) [DecidablePred v] :
    (univ.filter (fun e : s => v e)).card = (s.filter v).card := by
  rw [card_filter,card_filter]; exact sum_attach s (fun e => if v e then (1:ℕ) else 0)

/-- Apply the same shallow-query extraction to a subset of the original mark list;
there is no need to reconstruct the sample geometry after each deletion. -/
theorem tile_on [Fintype B] [DecidableEq B] [DecidableEq E] [DecidableEq A]
    (S : Finset E) (g : B → ℝ × ℝ × ℝ) (q : A → ℝ × ℝ × ℝ) (a : E → A) (b : E → B)
    (covered : ∀ e ∈ S, (ranked g).hit (query g (q (a e))) (b e))
    {δ p : ℝ} {M m h : ℕ} (hδ : 0 < δ) (hM : 0 < M) (hp : 0 < p) (hp' : p ≤ 1)
    (hn : 1 ≤ Fintype.card B * p) (hsmall : h*p ≤ 1/2)
    (hQ : ∀ e ∈ S, ((ranked g).conflict univ (query g (q (a e)))).card ≤ h)
    (hcap : ∀ y, (S.filter fun e => b e = y).card ≤ M)
    (hmin : ∀ e ∈ S, m ≤ (S.filter fun e' => a e'=a e).card)
    (hd : δ*M*Fintype.card B ≤ S.card) :
    ∃ T ⊆ S, δ*M/20 < p*T.card ∧ p*(T.image b).card ≤ max 1 (cutoff (δ/160)) ∧
      p*(m*(T.image a).card) ≤ M*max 1 (cutoff (δ/160)) := by
  let aa := fun e : S => a e
  let bb := fun e : S => b e
  obtain ⟨T,h1,h2,h3⟩ := tile g q aa bb (fun e => covered e e.prop) hδ hM hp hp' hn hsmall
    (fun e => hQ e e.prop) (fun y => (sub_count (fun e => b e=y)).le.trans (hcap y))
    (fun e => (hmin e e.prop).trans (sub_count (fun x => a x=a e)).ge) (by simpa using hd)
  let T' := T.map (Function.Embedding.subtype (· ∈ S))
  have Tsub : T' ⊆ S := by intro e he; obtain ⟨e',_,rfl⟩ := mem_map.mp he; exact e'.prop
  refine ⟨T',Tsub,by simpa [T'] using h1,?_,?_⟩
  · simpa only [T',map_eq_image,image_image,bb,Function.comp_def,Function.Embedding.subtype_apply] using h2
  · simpa only [T',map_eq_image,image_image,aa,Function.comp_def,Function.Embedding.subtype_apply] using h3

/-- Delete all rows and columns from a forbidden set and trim short rows. The total
number of removed marks is additive over previously used labels. -/
private lemma trim [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (X : Finset E) (a : E → A) (b : E → B) (u : Finset A) (v : Finset B) (K M m : ℕ)
    (h1 : ∀ i, (X.filter fun e => a e=i).card ≤ K) (h2 : ∀ j, (X.filter fun e => b e=j).card ≤ M) :
    ∃ Y ⊆ X, X.card ≤ Y.card + K*u.card + M*v.card + m*Fintype.card A ∧
      (∀ e∈Y, a e ∉ u ∧ b e ∉ v) ∧ (∀ e∈Y, m ≤ (Y.filter fun e' => a e'=a e).card) := by
  classical
  let H := X.filter fun e => a e ∉ u ∧ b e ∉ v
  let Good := fun i => m ≤ (H.filter fun e => a e=i).card
  let Y := H.filter fun e => Good (a e)
  have hH : H ⊆ X := filter_subset ..
  have hY : Y ⊆ H := filter_subset ..
  have hbad : X \ H ⊆ X.filter (fun e => a e ∈ u) ∪ X.filter (fun e => b e ∈ v) := by
    intro e he
    obtain ⟨hx,hn⟩ := mem_sdiff.mp he
    by_cases h : a e ∈ u
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, by by_contra hv; exact hn (mem_filter.mpr ⟨hx,h,hv⟩)⟩)
  have hu : (X.filter fun e => a e ∈ u).card ≤ K*u.card := by
    rw [←sum_card_fiberwise_eq_card_filter X u a]; simpa [mul_comm] using sum_le_sum (s:=u) (fun i _ => h1 i)
  have hv : (X.filter fun e => b e ∈ v).card ≤ M*v.card := by
    rw [←sum_card_fiberwise_eq_card_filter X v b]; simpa [mul_comm] using sum_le_sum (s:=v) (fun i _ => h2 i)
  let F := H.filter fun e => ¬Good (a e)
  have hf : F.card ≤ m * Fintype.card A := by
    apply card_le_mul_card_image_of_maps_to (f:=a) (t:=univ) (fun _ _ => mem_univ _) m
    intro i _
    by_cases hg : Good i
    · have he : F.filter (fun e => a e=i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro e he
        obtain ⟨hf,hei⟩ := mem_filter.mp he
        exact (mem_filter.mp hf).2 (hei ▸ hg)
      simp [he]
    · exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (le_of_not_ge hg)
  have hi : ∀ e∈Y, m ≤ (Y.filter fun e' => a e'=a e).card := by
    intro e he
    have h := (mem_filter.mp he).2
    apply h.trans (card_le_card _)
    intro x hx; obtain ⟨hxx,hs⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxx,hs ▸ h⟩,hs⟩
  have hXH := (card_le_card hbad).trans (card_union_le ..)
  have hHY := card_filter_add_card_filter_not (s:=H) (p:=fun e => Good (a e))
  change Y.card + F.card = H.card at hHY
  have hX := card_sdiff_add_card_eq_card hH
  exact ⟨Y,hY.trans hH,by omega,fun e he => (mem_filter.mp (hY he)).2,hi⟩

/-- Repeated shallow tiles in one and the same chart. The budget charges previously
used row and column labels once per tile. In the application they are `O(K)` and the
corresponding cap is `O(K)`, so any fixed number `J` is possible as `n → ∞`. -/
theorem repeated [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (X : Finset E) (g : B → ℝ × ℝ × ℝ) (q : A → ℝ × ℝ × ℝ) (a : E → A) (b : E → B)
    (covered : ∀ e∈X, (ranked g).hit (query g (q (a e))) (b e))
    {δ p : ℝ} {M K m h U V J : ℕ} (hδ : 0 < δ) (hM : 0 < M) (hm : 0 < m)
    (hp : 0 < p) (hp' : p ≤ 1) (hn : 1 ≤ Fintype.card B*p) (hsmall : h*p ≤ 1/2)
    (hQ : ∀ e∈X, ((ranked g).conflict univ (query g (q (a e)))).card ≤ h)
    (ha : ∀ i, (X.filter fun e => a e=i).card ≤ K) (hb : ∀ j, (X.filter fun e => b e=j).card ≤ M)
    (hU : M*max 1 (cutoff (δ/160)) ≤ p*(m*U)) (hV : max 1 (cutoff (δ/160)) ≤ p*V)
    (budget : δ*M*Fintype.card B + (↑(K*(J*U)+M*(J*V)+m*Fintype.card A) : ℝ) ≤ X.card) :
    ∃ W : Finset (Finset E), W.card=J ∧
      (∀ T∈W, T ⊆ X ∧ δ*M/20 < p*T.card ∧ (T.image a).card ≤ U ∧ (T.image b).card ≤ V) ∧
      ∀ S∈W, ∀ T∈W, S ≠ T → Disjoint (S.image a) (T.image a) ∧ Disjoint (S.image b) (T.image b) := by
  classical
  suffices H : ∀ k ≤ J, ∃ W : Finset (Finset E), W.card=k ∧
      (∀ T∈W, T ⊆ X ∧ δ*M/20 < p*T.card ∧ (T.image a).card ≤ U ∧ (T.image b).card ≤ V) ∧
      ∀ S∈W, ∀ T∈W, S ≠ T → Disjoint (S.image a) (T.image a) ∧ Disjoint (S.image b) (T.image b) by
    exact H _ le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨W,hW,hgood,hdis⟩ := ih (Nat.le_of_succ_le hk)
    let u := W.biUnion (image a)
    let v := W.biUnion (image b)
    have hu : u.card ≤ J*U := (card_biUnion_le_card_mul _ _ _ fun T hT => (hgood _ hT).2.2.1).trans
      (Nat.mul_le_mul_right _ (hW ▸ Nat.le_of_succ_le hk))
    have hv : v.card ≤ J*V := (card_biUnion_le_card_mul _ _ _ fun T hT => (hgood _ hT).2.2.2).trans
      (Nat.mul_le_mul_right _ (hW ▸ Nat.le_of_succ_le hk))
    obtain ⟨Y,hYX,hsize,havoid,hmin⟩ := trim X a b u v K M m ha hb
    have hd : δ*M*Fintype.card B ≤ Y.card := by
      have H : X.card ≤ Y.card + (K*(J*U)+M*(J*V)+m*Fintype.card A) := hsize.trans (by
        calc
          _ ≤ Y.card + K*(J*U) + M*(J*V) + m*Fintype.card A := by gcongr
          _ = _ := by omega)
      have h' : (X.card:ℝ) ≤ (Y.card:ℝ) + (↑(K*(J*U)+M*(J*V)+m*Fintype.card A):ℝ) := by exact_mod_cast H
      linarith
    obtain ⟨T,hTY,hrs,hbnd,hand⟩ := tile_on Y g q a b (fun e he => covered e (hYX he)) hδ hM hp hp'
      hn hsmall (fun e he => hQ e (hYX he)) (fun j => (card_le_card (filter_subset_filter _ hYX)).trans (hb j)) hmin hd
    have hasize : (T.image a).card ≤ U := by
      exact_mod_cast (le_of_mul_le_mul_left (le_of_mul_le_mul_left (hand.trans hU) hp) (by exact_mod_cast hm : (0:ℝ) < m))
    have hbsize : (T.image b).card ≤ V := by exact_mod_cast le_of_mul_le_mul_left (hbnd.trans hV) hp
    have clean (S : Finset E) (hS : S∈W) :
        Disjoint (T.image a) (S.image a) ∧ Disjoint (T.image b) (S.image b) := by
      constructor <;> rw [Finset.disjoint_left] <;> intro i hTi hSi <;> obtain ⟨e,he,rfl⟩ := mem_image.mp hTi
      · exact (havoid e (hTY he)).1 (mem_biUnion.mpr ⟨S,hS,hSi⟩)
      · exact (havoid e (hTY he)).2 (mem_biUnion.mpr ⟨S,hS,hSi⟩)
    have htne : T∉W := by
      intro ht
      obtain ⟨e,he⟩ : T.Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        have hpos : 0 < δ*(M:ℝ)/20 := by positivity
        simp [h0] at hrs
        linarith
      exact Finset.disjoint_left.mp (clean T ht).1 (mem_image_of_mem _ he) (mem_image_of_mem _ he)
    refine ⟨insert T W, by simp [htne,hW],?_,?_⟩
    · intro s hs; rcases mem_insert.mp hs with rfl|hs
      · exact ⟨hTY.trans hYX,hrs,hasize,hbsize⟩
      · exact hgood s hs
    · intro s hs t ht hst
      rcases mem_insert.mp hs with hst0|hs0
      · subst s; rcases mem_insert.mp ht with hst0|ht0
        · exact (hst hst0.symm).elim
        · exact clean _ ht0
      · rcases mem_insert.mp ht with ht0|ht0
        · subst t; exact ⟨(clean _ hs0).1.symm,(clean _ hs0).2.symm⟩
        · exact hdis _ hs0 _ ht0 hst

end
end Erdos104.CornerWindow
