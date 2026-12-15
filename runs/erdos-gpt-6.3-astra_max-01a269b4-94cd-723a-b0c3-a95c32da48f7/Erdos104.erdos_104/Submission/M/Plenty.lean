import Submission.M.Raw

/-! Fix the angular regime and then shrink in the rescaled plane. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu Face

namespace PlentyAux

/-- The fixed-density version of `Dense`, to keep the density uniform in ε. -/
def Many (δ : ℝ) (P : Draw → System → Prop) : Prop :=
  ∀ n : ℕ, ∃ d E, Good d E ∧ P d E ∧ n ≤ N E ∧ Large δ E

def keep (ι : Type) [Fintype ι] (δ : ℝ) := (Fintype.card ι + 1 : ℝ)⁻¹ * δ

variable {δ K L q ε : ℝ} {P Q U : Draw → System → Prop}

lemma keep_pos (ι : Type) [Fintype ι] (hd : 0 < δ) : 0 < keep ι δ := by
  unfold keep; positivity

/-- A non-dense exception disappears on all sufficiently large instances at
any fixed positive density. -/
lemma avoid (hd : 0 < δ) (h : Many δ P) (hn : ¬ Dense Q)
    (f : ∀ d E, Good d E → P d E → ¬ Q d E → U d E) : Many δ U := by
  have hq : ¬ Many δ Q := fun a => hn ⟨δ,hd,a⟩
  obtain ⟨m,hm⟩ := not_forall.mp hq
  intro n
  obtain ⟨d,E,hg,hp,hN,hL⟩ := h (max m n)
  refine ⟨d,E,hg,f d E hg hp ?_,(le_max_right _ _).trans hN,hL⟩
  exact fun a => hm ⟨d,E,hg,a,(le_max_left _ _).trans hN,hL⟩

open Filter in
/-- The loss in the finite-color restriction only depends on the number of
colors, not on the properties or the coloring. -/
lemma colors {ι : Type} [Fintype ι] {S : ι → Draw → System → Prop}
    (hd : 0 < δ) (h : Many δ P)
    (f : ∀ d E, Good d E → P d E → ∃ c : Edge → ι,
      ∀ i F, F ⊆ E → (∀ e ∈ F, c e = i) → S i d F) :
    ∃ i, Many (keep ι δ) (S i) := by
  classical
  let r := (Fintype.card ι + 1 : ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hδ := keep_pos ι hd
  suffices hf : ∃ᶠ n : ℕ in atTop, ∃ i d E,
      Good d E ∧ S i d E ∧ n ≤ N E ∧ Large (keep ι δ) E by
    obtain ⟨i,hi⟩ := frequently_exists.mp hf
    refine ⟨i,fun n => ?_⟩
    obtain ⟨m,hm,d,E,hg,hs,hN,hL⟩ := frequently_atTop.mp hi n
    exact ⟨d,E,hg,hs,hm.trans hN,hL⟩
  apply frequently_atTop.mpr
  intro n
  obtain ⟨m,hm⟩ := exists_nat_gt ((n:ℝ)^2 / keep ι δ)
  obtain ⟨d,E,hg,hp,hN,hL⟩ := h (m+1)
  have he : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with rfl | hx
    · simp [N] at hN
    · exact hx
  obtain ⟨c,hc⟩ := f d E hg hp
  have hb : (E.image c).card • (r * (E.card:ℝ)) ≤ (E.card:ℝ) := by
    rw [nsmul_eq_mul, ← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    unfold r
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨i,_,hi⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := c) (fun _ => Finset.mem_image_of_mem c) (he.image c) hb
  let F := E.filter fun e => c e = i
  have hs : F ⊆ E := Finset.filter_subset _ _
  have hF : keep ι δ * (N E:ℝ)^2 ≤ F.card := by
    rw [keep, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hL hr.le).trans hi
  refine ⟨n,le_rfl,i,d,F,hg.sub hs,hc i F hs (fun _ hx => (Finset.mem_filter.mp hx).2),?_,?_⟩
  · have hM : m ≤ (N E)^2 := ((Nat.le_succ m).trans hN).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have hsq : (n:ℝ)^2 ≤ (N F:ℝ)^2 := calc
      _ ≤ keep ι δ * m := by
        rw [div_lt_iff₀ hδ, mul_comm] at hm
        exact hm.le
      _ ≤ keep ι δ * (N E:ℝ)^2 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hM) hδ.le
      _ ≤ F.card := hF
      _ ≤ _ := (ratio_bounds (hg.slim.sub hs)).1.trans (ratio_bounds (hg.slim.sub hs)).2
    exact_mod_cast le_of_sq_le_sq hsq (by positivity)
  · unfold Large
    exact le_trans (mul_le_mul_of_nonneg_left (by gcongr; exact Clean.N_le hs) hδ.le) hF

variable {d : Draw} {E F : System} {b : Bool} {T : Regime}

lemma restrict (hr : Rough K q d E) (hs : F ⊆ E) : Rough K q d F :=
  ⟨hr.pos,hr.le,fun e he => hr.small e (hs he),fun e he => hr.wide e (hs he),
    fun e he => hr.left e (hs he),fun e he => hr.pair e (hs he)⟩

lemma widen_near {p x y : Pt} (hkl : K ≤ L) (hq : 0 < q) (h : near q K b p x y) :
    near q L b p x y := by
  have hle := mul_le_mul_of_nonneg_right hkl hq.le
  cases b <;> exact le_trans h hle

lemma widen (hg : Good d E) (hr : Rough K q d E) (hkl : K ≤ L) : Rough L q d E := by
  refine ⟨hr.pos,hr.le,hr.small,?_,?_,?_⟩
  · intro e he
    exact (hr.wide e he).trans (mul_le_mul_of_nonneg_right hkl (gap_pos (hg.reg e he)).le)
  · exact fun e he => (hr.left e he).trans (mul_le_mul_of_nonneg_right hkl hr.pos.le)
  · intro e he
    obtain ⟨b,hb⟩ := hr.pair e he
    exact ⟨b,widen_near hkl hr.pos hb⟩

/-- The angular information in `Raw`, before imposing a diameter bound. -/
def mark (K ε q : ℝ) (p x y : Pt) (s : Face) : Prop :=
  match s with
  | top => near q K false p x y
  | bot => near q K true p x y
  | steep => q ≤ ε * ang p x y

def Prepared (K ε q : ℝ) (d : Draw) (E : System) (T : Regime) : Prop :=
  Rough K q d E ∧ match T with
    | none => 1 ≤ K*q
    | some t => q ≤ ε ∧ t 0 = top ∧ t 1 ≠ steep ∧
      ∀ e ∈ E, ∀ i, mark K ε q (d.p e) (d.x e) (u d e i) (t i)

def Strong (K : ℝ) (T : Regime) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Many δ (fun d E => ∃ q, Prepared K ε q d E T)

def side (b : Bool) := if b then bot else top

lemma mark_side {p x y : Pt} (h : near q K b p x y) : mark K ε q p x y (side b) := by
  cases b <;> exact h

lemma prepare {s : Face} (hk : 1 ≤ K) (hr : Rough K q d E) (hq : q ≤ ε)
    (hb : Axis d E q K 1 b)
    (hc : ∀ e ∈ E, mark K ε q (d.p e) (d.x e) (d.z e) s) :
    Prepared K ε q d E (some ![top, side b, s]) := by
  refine ⟨hr,hq,rfl,?_,?_⟩
  · change side b ≠ steep
    cases b <;> decide
  · intro e he i
    fin_cases i
    · change len (d.x e - d.x e) ≤ K*q
      rw [sub_self, len_zero]
      exact mul_nonneg (zero_le_one.trans hk) hr.pos.le
    · exact mark_side (hb e he)
    · exact hc e he

/-- Fix the orientation of B before choosing any tolerance. -/
lemma second (h : Dense (fun d E => ∃ q, Rough K q d E)) :
    ∃ b, Dense (fun d E => ∃ q, Rough K q d E ∧ Axis d E q K 1 b) := by
  apply h.pass (R := fun b d E => ∃ q, Rough K q d E ∧ Axis d E q K 1 b)
  rintro d E _ _ ⟨q,hr⟩
  choose! c hc using hr.pair
  refine ⟨c,?_⟩
  intro i F hs _ hi
  refine ⟨q,restrict hr hs,?_⟩
  intro e he
  rw [← hi e he]
  exact hc e (hs he)

def Narrow (K : ℝ) (b : Bool) (M : ℝ) (d : Draw) (E : System) : Prop :=
  ∃ q, Rough K q d E ∧ Axis d E q K 1 b ∧ ∀ e ∈ E, ang (d.p e) (d.x e) (d.z e) ≤ M*q

/-- If the third angle is bounded at scale q, its face is another binary choice. -/
lemma third {M : ℝ} (h : Dense (Narrow K b M)) :
    ∃ a, Dense (fun d E => ∃ q, Rough K q d E ∧ Axis d E q K 1 b ∧
      Axis d E q (max K (2*M)) 2 a) := by
  apply h.pass (R := fun a d E => ∃ q, Rough K q d E ∧ Axis d E q K 1 b ∧
    Axis d E q (max K (2*M)) 2 a)
  rintro d E hg _ ⟨q,hr,hb,hc⟩
  have chooseSide (e : Edge) (he : e ∈ E) :
      ∃ a, near q (max K (2*M)) a (d.p e) (d.x e) (d.z e) := by
    have hle : 2 * ang (d.p e) (d.x e) (d.z e) ≤ max K (2*M) * q := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right K (2*M)) hr.pos.le)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc e he) (by norm_num)
    rcases CasesAux.short_or_anti (hg.reg e he).ia (hg.reg e he).ic with ha | ha
    · exact ⟨false,ha.trans hle⟩
    · exact ⟨true,ha.trans hle⟩
  choose! c hside using chooseSide
  refine ⟨c,?_⟩
  intro i F hs _ hi
  refine ⟨q,restrict hr hs,fun e he => hb e (hs he),?_⟩
  intro e he
  rw [← hi e he]
  exact hside e (hs he)

/-- In the absence of a dense bounded-angle case, the escaping edges
retain a fixed fraction for each ε, using the same color count throughout. -/
lemma escape (hk : 1 ≤ K) (hd : 0 < δ) (hε : 0 < ε)
    (hn : ¬ Dense (Narrow K b ε⁻¹))
    (h : Many δ (fun d E => ∃ q, Rough K q d E ∧ Axis d E q K 1 b ∧ q ≤ ε)) :
    Many (keep Bool δ) (fun d E => ∃ q, Prepared K ε q d E (some ![top, side b, steep])) := by
  let S (i : Bool) : Draw → System → Prop := if i then Narrow K b ε⁻¹ else
    fun d E => ∃ q, Prepared K ε q d E (some ![top, side b, steep])
  have pass : ∃ i, Many (keep Bool δ) (S i) := by
    apply colors hd h
    rintro d E _ ⟨q,hr,hb,hq⟩
    refine ⟨fun e => decide (ang (d.p e) (d.x e) (d.z e) ≤ ε⁻¹ * q),?_⟩
    intro i F hs hi
    have hb' : Axis d F q K 1 b := fun e he => hb e (hs he)
    cases i
    · refine ⟨q,prepare hk (restrict hr hs) hq hb' ?_⟩
      intro e he
      exact (inv_mul_le_iff₀ hε).mp (le_of_not_ge (of_decide_eq_false (hi e he)))
    · exact ⟨q,restrict hr hs,hb',fun e he => of_decide_eq_true (hi e he)⟩
  obtain ⟨i,hi⟩ := pass
  cases i
  · exact hi
  · exact False.elim (hn ⟨_,keep_pos Bool hd,hi⟩)

def Big (K a : ℝ) (d : Draw) (E : System) : Prop := ∃ q, Rough K q d E ∧ a ≤ q

lemma regimes (h : Banded) : ∃ K T δ, 1 ≤ K ∧ 0 < δ ∧ Strong K T δ := by
  obtain ⟨K,hk,hr⟩ := rough h
  by_cases hbig : ∃ a : ℝ, 0 < a ∧ Dense (Big K a)
  · obtain ⟨a,ha,δ,hd,h⟩ := hbig
    refine ⟨max K a⁻¹,none,δ,hk.trans (le_max_left _ _),hd,?_⟩
    intro ε _ n
    obtain ⟨d,E,hg,⟨q,hq,haq⟩,hN,hL⟩ := h n
    refine ⟨d,E,hg,⟨q,widen hg hq (le_max_left _ _),?_⟩,hN,hL⟩
    change 1 ≤ max K a⁻¹ * q
    calc
      1 = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
      _ ≤ max K a⁻¹ * q := mul_le_mul (le_max_right _ _) haq ha.le
        (zero_le_one.trans (hk.trans (le_max_left _ _)))
  have small (ε : ℝ) (hε : 0 < ε) : ¬ Dense (Big K ε) := fun a => hbig ⟨ε,hε,a⟩
  obtain ⟨b,hb⟩ := second hr
  by_cases hn : ∃ M, Dense (Narrow K b M)
  · obtain ⟨M,hm⟩ := hn
    obtain ⟨a,δ,hd,hc⟩ := third hm
    have hkl : K ≤ max K (2*M) := le_max_left _ _
    refine ⟨_,some ![top, side b, side a],δ,hk.trans hkl,hd,?_⟩
    intro ε hε
    apply avoid hd hc (small ε hε)
    rintro d E hg ⟨q,hq,hy,hz⟩ hnot
    have he : q ≤ ε := le_of_not_ge (fun h => hnot ⟨q,hq,h⟩)
    exact ⟨q,prepare (hk.trans hkl) (widen hg hq hkl) he
      (fun e h => widen_near hkl hq.pos (hy e h)) (fun e h => mark_side (hz e h))⟩
  · obtain ⟨δ,hd,hb⟩ := hb
    refine ⟨K,some ![top, side b, steep],_,hk,keep_pos Bool hd,?_⟩
    intro ε hε
    apply escape hk hd hε (fun h => hn ⟨ε⁻¹,h⟩)
    apply avoid hd hb (small ε hε)
    rintro d E _ ⟨q,hq,hy⟩ hnot
    exact ⟨q,hq,hy,le_of_not_ge (fun h => hnot ⟨q,hq,h⟩)⟩

lemma Prepared.sub (h : Prepared K ε q d E T) (hs : F ⊆ E) : Prepared K ε q d F T := by
  refine ⟨restrict h.1 hs,?_⟩
  cases T with
  | none => exact h.2
  | some t =>
    obtain ⟨hq,h0,h1,hm⟩ := h.2
    exact ⟨hq,h0,h1,fun e he => hm e (hs he)⟩

/-- Use the smaller diameter whenever there is a common antipodal axis.
In particular this applies whenever the selected regime is mixed. -/
lemma finish {w : ℝ} (hε : 0 < ε) (h : Prepared K ε q d E T) (hs : F ⊆ E)
    (hw : w ≤ 1) (ha : (∃ i, Axis d E q K i true) → w = q)
    (hd : ∀ e ∈ F, ∀ f ∈ F, ‖z q (d.p e) - z q (d.p f)‖ ≤ ε*w) : Raw K ε q d F T := by
  refine ⟨restrict h.1 hs,fun e he f hf =>
    (hd e he f hf).trans (mul_le_of_le_one_right hε.le hw),?_⟩
  cases T with
  | none => exact h.2
  | some t =>
    obtain ⟨hq,h0,h1,hm⟩ := h.2
    refine ⟨hq,h0,h1,?_,?_⟩
    · rintro ⟨i,hi⟩
      have axis : Axis d E q K i true := by
        intro e he
        have h' := hm e he i
        rw [hi] at h'
        exact h'
      rwa [ha ⟨i,axis⟩] at hd
    · intro e he i
      have h' := hm e (hs he) i
      cases hi : t i <;> rw [hi] at h' <;> exact h'

end PlentyAux

open PlentyAux in
theorem get_raw (h : Banded) : plenty Raw := by
  obtain ⟨K,T,δ,hk,hd,hp⟩ := regimes h
  obtain ⟨J,L,hl,hcone⟩ := cone hk
  obtain ⟨B,hb,hlocal⟩ := local_all hk
  have hb' : 0 < B := zero_lt_one.trans_le hb
  obtain ⟨η,hη,hshrink⟩ := shrink hl (keep_pos (Fin J) hd)
  refine ⟨K,T,η,hk,hη,?_⟩
  intro ε hε n
  have spread : Many (keep (Fin J) δ) (fun d E => ∃ q,
      Prepared K ε q d E T ∧ Spread L E (z q ∘ d.p)) := by
    refine (colors (S := fun _ : Fin J => fun d E => ∃ q,
      Prepared K ε q d E T ∧ Spread L E (z q ∘ d.p)) hd (hp ε hε) ?_).choose_spec
    rintro d E hg ⟨q,hr⟩
    obtain ⟨c,hc⟩ := hcone hg hr.1
    refine ⟨c,?_⟩
    intro i F hs hi
    exact ⟨q,hr.sub hs,hc F hs (fun e he f hf => (hi e he).trans (hi f hf).symm)⟩
  obtain ⟨m,hm⟩ := hshrink (ε/B) (div_pos hε hb') n
  obtain ⟨d,E,hg,⟨q,hr,hs⟩,hN,hL⟩ := spread m
  have hloc := hlocal hg hr.1
  obtain ⟨w,hw,hw1,ha,hbnd⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧
      ((∃ i, Axis d E q K i true) → w = q) ∧ Local (B*w) E (z q ∘ d.p) := by
    by_cases hax : ∃ i, Axis d E q K i true
    · exact ⟨q,hr.1.pos,hr.1.le,fun _ => rfl,hloc.2 hax⟩
    · exact ⟨1,zero_lt_one,le_rfl,fun a => False.elim (hax a),by rw [mul_one]; exact hloc.1⟩
  obtain ⟨F,hF,hn,hηF,hdiam⟩ := hm hg.slim hL hN (mul_pos hb' hw) hbnd hs
  rw [← mul_assoc, div_mul_cancel₀ _ hb'.ne'] at hdiam
  exact ⟨d,F,q,hg.sub hF,hηF,hn,finish hε hr hF hw1 ha hdiam⟩

end Erdos104.M
