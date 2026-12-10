import FormalConjecturesUtil
import Submission.FiveTurn107

/-!
The finite cups-and-caps theorem with its classical binomial upper bound, in the planar language
of the problem. The upper bound certifies nonemptiness for the definition by natural infimum.
-/

open EuclideanGeometry Filter
namespace Erdos107.Upper
noncomputable section

private abbrev Pt := ℝ²

variable {α : Type*}

private def sl (X Y : α → ℝ) (a b : α) : ℝ := (Y b - Y a) / (X b - X a)

private theorem sl_neg (X Y : α → ℝ) (a b : α) : sl (-X) (-Y) b a = sl X Y a b := by
  simp [sl, sub_eq_add_neg, add_comm]

private theorem sl_outer {X Y : α → ℝ} {a b c : α} (hl : X a < X b) (hr : X b < X c)
    (h : sl X Y a b < sl X Y b c) :
    sl X Y a b < sl X Y a c ∧ sl X Y a c < sl X Y b c := by
  have hab : (X b-X a) * sl X Y a b = Y b-Y a := by unfold sl; field_simp [(sub_pos.2 hl).ne']
  have hbc : (X c-X b) * sl X Y b c = Y c-Y b := by unfold sl; field_simp [(sub_pos.2 hr).ne']
  rw [show sl X Y a c = (Y c-Y a)/(X c-X a) from rfl]
  rw [lt_div_iff₀ (sub_pos.mpr (hl.trans hr)),div_lt_iff₀ (sub_pos.mpr (hl.trans hr))]
  constructor
  · nlinarith only [mul_lt_mul_of_pos_left h (sub_pos.2 hr),hab,hbc]
  · nlinarith only [mul_lt_mul_of_pos_left h (sub_pos.2 hl),hab,hbc]

private def Bowl (S : Finset α) (X Y : α → ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → X a < X b → X b < X c → sl X Y a b < sl X Y b c

/-- A cup with specified last edge. -/
private def Run (S : Finset α) (X Y : α → ℝ) (k : ℕ) (a b : α) : Prop :=
  ∃ T ⊆ S, T.card = k ∧ Bowl T X Y ∧ a ∈ T ∧ b ∈ T ∧ X a < X b ∧
    ∀ q ∈ T, q ≠ b → X q ≤ X a

private theorem Run.mono {S S' : Finset α} {X Y k a b} (h : Run S X Y k a b) (hs : S ⊆ S') :
    Run S' X Y k a b := by
  obtain ⟨T,hT,hr⟩ := h
  exact ⟨T,hT.trans hs,hr⟩

private theorem run_pair {S : Finset α} {X Y : α → ℝ} {a b : α} (ha : a ∈ S) (hb : b ∈ S)
    (hab : X a < X b) : Run S X Y 2 a b := by
  classical
  have hne : a ≠ b := fun e => hab.ne (congrArg X e)
  refine ⟨{a,b}, by simp [Finset.insert_subset_iff,ha,hb], by simp [hne], ?_, by simp, by simp,hab,?_⟩
  · intro p hp q hq r hr hpq hqr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq hr
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> rcases hr with rfl|rfl <;> linarith
  · intro q hq hqb
    exact (congrArg X (show q = a by simpa [hqb] using hq)).le

private theorem Run.step {S : Finset α} {X Y : α → ℝ} {k : ℕ} {a b c : α}
    (h : Run S X Y k a b) (hx : Set.InjOn X (S : Set α)) (hc : c ∈ S) (hbc : X b < X c)
    (hsl : sl X Y a b < sl X Y b c) : Run S X Y (k+1) b c := by
  classical
  obtain ⟨T,hT,hk,hcup,ha,hb,hab,hmax⟩ := h
  have hle {q} (h : q ∈ T) : X q ≤ X b := by
    by_cases e : q = b
    · simp [e]
    · exact (hmax q h e).trans hab.le
  have hcn : c ∉ T := fun hc' => hbc.not_ge (hle hc')
  have hs {q} (hq : q ∈ T) (hqb : X q < X b) : sl X Y q b < sl X Y b c := by
    by_cases e : q = a
    · simpa [e] using hsl
    have hqa : X q < X a := (hmax q hq (fun e => hqb.ne (congrArg X e))).lt_of_ne
      (mt (hx (hT hq) (hT ha)) e)
    exact ((sl_outer hqa hab (hcup hq ha hb hqa hab)).2).trans hsl
  refine ⟨insert c T, Finset.insert_subset hc hT, by simp [hcn,hk], ?_, by simp [hb],by simp,hbc,?_⟩
  · intro p hp q hq r hr hpq hqr
    simp only [Finset.mem_insert] at hp hq hr
    rcases hr with rfl | hr
    · rcases hq with rfl | hq
      · exact (lt_irrefl _ hqr).elim
      rcases hp with rfl | hp
      · exact (hpq.asymm hqr).elim
      by_cases e : q = b
      · subst q; exact hs hp hpq
      have hqb : X q < X b := (hmax q hq e).trans_lt hab
      exact (hcup hp hq hb hpq hqb).trans (sl_outer hqb hbc (hs hq hqb)).1
    · rcases hq with rfl | hq
      · exact (hqr.not_ge ((hle hr).trans hbc.le)).elim
      rcases hp with rfl | hp
      · exact (hpq.not_ge ((hle hq).trans hbc.le)).elim
      exact hcup hp hq hr hpq hqr
  · intro q hq e
    exact hle ((Finset.mem_insert.1 hq).resolve_left e)

private def NonzeroSlopes (P : Finset α) (X Y : α → ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ P → ∀ ⦃b⦄, b ∈ P → ∀ ⦃c⦄, c ∈ P → X a < X b → X b < X c →
    sl X Y a b ≠ sl X Y b c

private theorem NonzeroSlopes.mono {P Q : Finset α} {X Y : α → ℝ}
    (h : NonzeroSlopes P X Y) (hQ : Q ⊆ P) : NonzeroSlopes Q X Y :=
  fun _ ha _ hb _ hc => h (hQ ha) (hQ hb) (hQ hc)

private theorem cap_cup {X Y : α → ℝ} (u d : ℕ) (P : Finset α) (hx : Set.InjOn X (P : Set α))
    (hg : NonzeroSlopes P X Y) (h : (u+d).choose u < P.card) :
    (∃ a b, Run P X Y (u+2) a b) ∨ (∃ a b, Run P (-X) (-Y) (d+2) a b) := by
  classical
  have pair {Z W : α → ℝ} {Q : Finset α} (hinj : Set.InjOn Z (Q:Set α)) (hn : 1<Q.card) :
      ∃ a b, Run Q Z W 2 a b := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.1 hn
    rcases lt_or_gt_of_ne (mt (hinj ha hb) hab) with h|h
    · exact ⟨a,b,run_pair ha hb h⟩
    · exact ⟨b,a,run_pair hb ha h⟩
  have neg_inj {Q : Finset α} (hs : Set.InjOn X (Q : Set α)) : Set.InjOn (-X) (Q : Set α) := by
    intro a ha b hb e; apply hs ha hb; simpa using e
  induction u generalizing d P with
  | zero => exact Or.inl (pair hx (by simpa using h))
  | succ u ihu =>
    induction d generalizing P with
    | zero => exact Or.inr (pair (neg_inj hx) (by simpa using h))
    | succ d ihd =>
      let U := P.filter (fun b => ∃ a, Run P X Y (u+2) a b)
      have hU : U ⊆ P := P.filter_subset _
      have hv : P.card = (P\U).card + U.card := (Finset.card_sdiff_add_card_eq_card hU).symm
      have hh : (u+(d+1)).choose u < (P\U).card ∨ (u+1+d).choose (u+1) < U.card := by
        rw [show u+1+(d+1)=(u+d+1).succ by omega, Nat.choose_succ_succ] at h
        rw [show u+(d+1)=u+d+1 by omega,show u+1+d=u+d+1 by omega]
        simp only [Nat.succ_eq_add_one] at h
        omega
      rcases hh with hh | hh
      · obtain hh | hh := ihu _ _ (hx.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
          (hg.mono Finset.sdiff_subset) hh
        · obtain ⟨a,b,hab⟩ := hh
          obtain ⟨T,hT,_,_,_,hb,_⟩ := id hab
          obtain ⟨hP,hn⟩ := Finset.mem_sdiff.1 (hT hb)
          exact (hn (Finset.mem_filter.2 ⟨hP, a, hab.mono Finset.sdiff_subset⟩)).elim
        · obtain ⟨a,b,hh⟩ := hh
          exact Or.inr ⟨_,_,hh.mono Finset.sdiff_subset⟩
      · obtain hh | hh := ihd _ (hx.mono (Finset.coe_subset.mpr hU)) (hg.mono hU) hh
        · obtain ⟨a,b,hh⟩ := hh
          exact Or.inl ⟨_,_,hh.mono hU⟩
        · obtain ⟨c,b,hh⟩ := hh
          obtain ⟨T,hT,hk,hcap,hc,hb,hcb,hmax⟩ := id hh
          obtain ⟨a,hab⟩ := (Finset.mem_filter.1 (hT hb)).2
          obtain ⟨V,hV,hv',hcup,ha,hb',hab',hmax'⟩ := id hab
          have hbc : X b < X c := by simpa using hcb
          rcases lt_or_gt_of_ne (hg (hV ha) (hV hb') (hU (hT hc)) hab' hbc) with hsl | hsl
          · exact Or.inl ⟨_,_,hab.step hx (hU (hT hc)) hbc hsl⟩
          · exact Or.inr ⟨_,_, (hh.mono hU).step (neg_inj hx) (hV ha)
              (by simpa using hab') (by simpa only [sl_neg] using hsl)⟩


private theorem finite_sep (L R : Finset ℝ) (h : ∀ p ∈ L, ∀ q ∈ R, p < q) :
    ∃ x : ℝ, (∀ p ∈ L, p < x) ∧ ∀ q ∈ R, x < q := by
  classical
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · obtain ⟨x,h₁,h₂⟩ := exists_between (h _ (L.max'_mem hL) _ (R.min'_mem hR))
      exact ⟨x, fun p hp => (L.le_max' p hp).trans_lt h₁, fun q hq => h₂.trans_le (R.min'_le q hq)⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hR
      exact ⟨_,fun p hp => ((L.le_max' p hp).trans_lt (lt_add_one (L.max' hL))),by simp⟩
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hL
    by_cases hR : R.Nonempty
    · exact ⟨_,by simp, fun q hq => (sub_one_lt (R.min' hR)).trans_le (R.min'_le q hq)⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hR
      exact ⟨0,by simp,by simp⟩

private theorem bowl_convex {P : Finset Pt} {X Y : Pt →ₗ[ℝ] ℝ} (hx : Set.InjOn X (P : Set Pt))
    (h : Bowl P X Y) : ConvexIndep (P : Set Pt) := by
  classical
  intro p hp hbad
  let L := (P.filter fun q => X q < X p).image (fun q => sl X Y q p)
  let R := (P.filter fun q => X p < X q).image (fun q => sl X Y p q)
  obtain ⟨s,hs,hs'⟩ := finite_sep L R (by
    intro a ha b hb
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hq',hl⟩ := Finset.mem_filter.1 hq
    obtain ⟨hr',hh⟩ := Finset.mem_filter.1 hr
    exact h hq' hp hr' hl hh)
  let G := Y - s • X
  have hall : (P : Set Pt) \ {p} ⊆ {q | G p < G q} := by
    rintro q ⟨hq,hne⟩
    change Y p - s * X p < Y q - s * X q
    rw [Set.notMem_singleton_iff] at hne
    rcases lt_or_gt_of_ne (mt (hx hq hp) hne) with hh|hh
    · have h' := hs _ (Finset.mem_image_of_mem (s:=P.filter (fun q => X q<X p))
          (fun q => sl X Y q p) (Finset.mem_filter.2 ⟨hq,hh⟩))
      have h'' := (div_lt_iff₀ (sub_pos.2 hh)).1 h'
      linarith only [h'']
    · have h' := hs' _ (Finset.mem_image_of_mem (s:=P.filter (fun q => X p<X q))
          (fun q => sl X Y p q) (Finset.mem_filter.2 ⟨hq,hh⟩))
      have h'' := (lt_div_iff₀ (sub_pos.2 hh)).1 h'
      linarith only [h'']
  exact (lt_irrefl (G p)) ((convexHull_min hall (convex_halfSpace_gt G.isLinear (G p))) hbad)

private theorem axes (P : Finset Pt) :
    ∃ X Y : Pt →ₗ[ℝ] ℝ, Set.InjOn X (P : Set Pt) ∧ ∀ a b, X a = X b → Y a = Y b → a = b := by
  classical
  let A : Pt →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ 0
  let B : Pt →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ 1
  have hinj {p q : Pt} (hA : A p = A q) (hB : B p = B q) : p = q := by
    ext i; fin_cases i
    · exact hA
    · exact hB
  have he : ∀ᶠ t : ℝ in atTop, ∀ p ∈ P, ∀ q ∈ P, A p + t*B p = A q + t*B q → p=q := by
    simp only [eventually_all_finset]
    intro p _ q _
    by_cases hB : B p = B q
    · exact Eventually.of_forall fun _ h => hinj (by simpa only [hB,add_left_inj] using h) hB
    · filter_upwards [eventually_gt_atTop ((A q - A p)/(B p-B q))] with t ht hh
      have he : t = (A q - A p)/(B p-B q) := by
        apply (eq_div_iff (sub_ne_zero.mpr hB)).2
        linarith only [hh]
      exact (ht.ne he.symm).elim
  obtain ⟨t,ht⟩ := he.exists
  refine ⟨A+t•B, B,fun p hp q hq => ht p hp q hq,?_⟩
  intro a b hX hY
  apply hinj _ hY
  simpa only [LinearMap.add_apply,LinearMap.smul_apply,hY,add_left_inj] using hX

private theorem slopes {P : Finset Pt} (X Y : Pt →ₗ[ℝ] ℝ)
    (hx : ∀ p q : Pt, X p = X q → Y p = Y q → p=q) (hp : NonTrilinear (P : Set Pt)) :
    NonzeroSlopes P X Y := by
  intro a ha b hb c hc hab hbc he
  apply hp ha hb hc (fun e => hab.ne (congrArg X e)) (fun e => hbc.ne (congrArg X e))
    (fun e => (hab.trans hbc).ne (congrArg X e))
  obtain hs := (div_eq_div_iff (sub_pos.2 hab).ne' (sub_pos.2 hbc).ne').1 he
  rw [collinear_iff_of_mem (show a ∈ ({a,b,c}:Set Pt) by simp)]
  use b-a
  intro q hq
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp [vadd_eq_add]⟩
  · refine ⟨(X q-X a)/(X b-X a),hx _ _ ?_ ?_⟩
    · simp only [vadd_eq_add,map_add,map_smul,map_sub,smul_eq_mul]
      field_simp [(sub_pos.2 hab).ne']; ring
    · simp only [vadd_eq_add,map_add,map_smul,map_sub,smul_eq_mul]
      field_simp [(sub_pos.2 hab).ne']; linarith only [hs]

/-- The classical binomial upper bound on the happy-ending number. -/
theorem binomial (k : ℕ) (P : Finset ℝ²) (hP : (k+k).choose k < P.card)
    (hg : NonTrilinear (P : Set ℝ²)) : HasConvexNGon (k+2) P := by
  classical
  obtain ⟨X,Y,hX,hXY⟩ := axes P
  rcases cap_cup k k P hX (slopes X Y hXY hg) hP with ⟨a,b,T,hT,hk,hc,_⟩|⟨a,b,T,hT,hk,hc,_⟩
  · exact ⟨T,hk,hT,bowl_convex (hX.mono hT) hc⟩
  · have hX' : Set.InjOn (-X) (T : Set Pt) := by
      intro a ha b hb e
      exact hX (hT ha) (hT hb) (by simpa using e)
    exact ⟨T,hk,hT,bowl_convex (Y:=-Y) hX' hc⟩

/-- The supporting slope at a member of a finite abstract cup. -/
private theorem bowl_expose {T : Finset α} {x y : α → ℝ} (hx : Set.InjOn x T)
    (h : Bowl T x y) {a : α} (ha : a ∈ T) :
    ∃ s : ℝ, ∀ b ∈ T, b ≠ a → y a - s*x a < y b - s*x b := by
  classical
  let L := (T.filter fun b => x b < x a).image (fun b => sl x y b a)
  let R := (T.filter fun b => x a < x b).image (fun b => sl x y a b)
  obtain ⟨s,hl,hr⟩ := finite_sep L R (by
    intro v hv w hw
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hb',hbq⟩ := Finset.mem_filter.1 hb
    obtain ⟨hc',hcq⟩ := Finset.mem_filter.1 hc
    exact h hb' ha hc' hbq hcq)
  refine ⟨s,fun b hb hne => ?_⟩
  rcases lt_or_gt_of_ne (mt (hx hb ha) hne) with e|e
  · have f := hl _ (Finset.mem_image_of_mem (s := T.filter (fun b => x b < x a))
        (fun b => sl x y b a) (Finset.mem_filter.2 ⟨hb,e⟩))
    have f' := (div_lt_iff₀ (sub_pos.mpr e)).mp f
    linarith only [f']
  · have f := hr _ (Finset.mem_image_of_mem (s := T.filter (fun b => x a < x b))
        (fun b => sl x y a b) (Finset.mem_filter.2 ⟨hb,e⟩))
    have f' := (lt_div_iff₀ (sub_pos.mpr e)).mp f
    linarith only [f']

private theorem convex_support {T : Finset Pt}
    (h : ∀ a ∈ T, ∃ G : Pt →ₗ[ℝ] ℝ, ∀ b ∈ T, b ≠ a → G b < G a) :
    ConvexIndep (T : Set Pt) := by
  intro a ha hc
  obtain ⟨G,hG⟩ := h a ha
  exact lt_irrefl (G a) (convexHull_min (t := {b | G b < G a})
    (fun b hb => hG b hb.1 (Set.notMem_singleton_iff.mp hb.2))
    (convex_halfSpace_lt G.isLinear _) hc)

private theorem turn_ne {P : Finset Pt} (X Y : Pt →ₗ[ℝ] ℝ)
    (hX : Set.InjOn X P) (hXY : ∀ a b, X a = X b → Y a = Y b → a=b)
    (hp : NonTrilinear (P : Set Pt)) {a b c : Pt} (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Y c-Y a)*(X b-X a) ≠ (Y b-Y a)*(X c-X a) := by
  intro eq
  apply hp ha hb hc hab hbc hac
  have hxa := sub_ne_zero.mpr (mt (hX hb ha) hab.symm)
  rw [collinear_iff_of_mem (show a ∈ ({a,b,c} : Set Pt) by simp)]
  use b-a
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp [vadd_eq_add]⟩
  · refine ⟨(X r-X a)/(X b-X a), hXY _ _ ?_ ?_⟩
    · simp only [vadd_eq_add,map_add,map_smul,map_sub,smul_eq_mul]
      field_simp [hxa]; ring
    · simp only [vadd_eq_add,map_add,map_smul,map_sub,smul_eq_mul]
      field_simp [hxa]; linarith only [eq]

/-- A projective supporting functional. On the side `X > X p`, use the affine chart
`x=(Y-Yp)/(X-Xp)`, `y=1/(X-Xp)`. A strict lower support for `(e*x,e*y)` pulls back to a
strict upper support for `G` in the original plane, with prescribed offset `G a-G p=e`. -/
private theorem proj_expose (X Y : Pt →ₗ[ℝ] ℝ) (p : Pt) (T : Finset Pt) (e : ℝ)
    (pos : ∀ b ∈ T, 0 < X b-X p)
    (inj : Set.InjOn (fun b => e*((Y b-Y p)/(X b-X p))) T)
    (h : Bowl T (fun b => e*((Y b-Y p)/(X b-X p))) (fun b => e*(1/(X b-X p))))
    (a : Pt) (ha : a ∈ T) :
    ∃ G : Pt →ₗ[ℝ] ℝ, G a-G p=e ∧ ∀ b ∈ T, b ≠ a → G b < G a := by
  obtain ⟨s,hs⟩ := bowl_expose inj h ha
  let w : ℝ := (e - s*e*(Y a-Y p))/(X a-X p)
  let G : Pt →ₗ[ℝ] ℝ := w • X + (s*e) • Y
  have wa : w*(X a-X p)=e-s*e*(Y a-Y p) := by
    dsimp [w]; field_simp [(pos a ha).ne']
  have hga : G a-G p=e := by
    simp only [G,LinearMap.add_apply, LinearMap.smul_apply,smul_eq_mul]; linarith only [wa]
  refine ⟨G,hga,fun b hb hn => ?_⟩
  have hh := hs b hb hn
  have eval (b : Pt) : e * (1 / (X b - X p)) - s * (e * ((Y b-Y p)/(X b-X p))) =
      (e - s*e*(Y b-Y p))/(X b-X p) := by ring
  rw [eval,eval] at hh
  have hh' := (lt_div_iff₀ (pos b hb)).mp (show w < (e-s*e*(Y b-Y p))/(X b-X p) from hh)
  simp only [G,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith only [hh',wa]

/-- Place a leftmost point at infinity. A short cup in the remaining projective chart
may be augmented by the missing anchor; the opposite chain needs no augmentation. -/
theorem binomial_anchor (k : ℕ) (P : Finset ℝ²)
    (hP : (k+(k+1)).choose k + 1 < P.card) (hg : NonTrilinear (P : Set ℝ²)) :
    HasConvexNGon (k+3) P := by
  classical
  obtain ⟨X,Y,hX,hXY⟩ := axes P
  obtain ⟨p,hp,hmin⟩ := P.exists_min_image X (Finset.card_pos.mp (by omega))
  let Q := P.erase p
  let d : Pt → ℝ := fun q => X q-X p
  let o : Pt → ℝ := fun q => Y q-Y p
  let x : Pt → ℝ := fun q => o q / d q
  let y : Pt → ℝ := fun q => 1 / d q
  have sub : Q ⊆ P := Finset.erase_subset _ _
  have pos : ∀ q ∈ Q, 0<d q := by
    intro q hq
    exact sub_pos.mpr ((hmin q (sub hq)).lt_of_ne (mt (hX hp (sub hq)) (Finset.ne_of_mem_erase hq).symm))
  have inj : Set.InjOn x (Q : Set Pt) := by
    intro a ha b hb e
    by_contra hn
    apply turn_ne X Y hX hXY hg hp (sub ha) (sub hb) (Finset.ne_of_mem_erase ha).symm hn
      (Finset.ne_of_mem_erase hb).symm
    exact ((div_eq_div_iff (pos a ha).ne' (pos b hb).ne').mp e).symm
  have nz : NonzeroSlopes Q x y := by
    intro a ha b hb c hc hab hbc eq
    have ab := (div_eq_div_iff (sub_pos.mpr hab).ne' (sub_pos.mpr hbc).ne').mp eq
    apply turn_ne X Y hX hXY hg (sub ha) (sub hb) (sub hc) (mt (congrArg x) hab.ne)
      (mt (congrArg x) hbc.ne) (mt (congrArg x) (hab.trans hbc).ne)
    dsimp [x,y] at ab
    field_simp [(pos a ha).ne',(pos b hb).ne',(pos c hc).ne'] at ab
    simp only [d,o] at ab
    apply mul_left_cancel₀ (pos b hb).ne'
    change (X b-X p)*_= (X b-X p)*_
    linear_combination -ab
  have hcard : (k+(k+1)).choose k < Q.card := by
    rw [show Q.card = P.card-1 from Finset.card_erase_of_mem hp]; omega
  rcases cap_cup k (k+1) Q inj nz hcard with ⟨a,b,T,hT,hk,hcup,_⟩ | ⟨a,b,T,hT,hk,hcap,_⟩
  · have supp := proj_expose X Y p T 1 (fun q hq => pos q (hT hq))
        (by simpa only [one_mul] using inj.mono (Finset.coe_subset.mpr hT))
        (by simpa only [one_mul] using hcup)
    have hn : p ∉ T := fun h => Finset.notMem_erase p P (hT h)
    refine ⟨insert p T,by simp [hn,hk], Finset.insert_subset hp (hT.trans sub), convex_support ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · refine ⟨-X,fun q hq hn => ?_⟩
      have hx := pos q (hT ((Finset.mem_insert.mp hq).resolve_left hn))
      simpa only [LinearMap.neg_apply,neg_lt_neg_iff] using (sub_pos.mp hx)
    · obtain ⟨G,ge,hG⟩ := supp _ ha
      refine ⟨G,fun q hq hn => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl|hq
      · linarith only [ge]
      · exact hG q hq hn
  · have supp := proj_expose X Y p T (-1) (fun q hq => pos q (hT hq))
        (by intro q hq r hr he; apply inj (hT hq) (hT hr); simpa [x,o,d] using he)
        (by change Bowl T (fun b => -(o b / d b)) (fun b => -(1 / d b)) at hcap
            simpa only [neg_one_mul] using hcap)
    exact ⟨T,hk,hT.trans sub,convex_support (fun a ha => (supp _ ha).imp fun G h => h.2)⟩

private def det3 {A : Type*} (u v : A → ℝ) (a b c : A) : ℝ :=
  (u b-u a)*(v c-v a)-(v b-v a)*(u c-u a)

private theorem det3_cyc {A : Type*} (u v : A → ℝ) (a b c : A) :
    det3 u v b c a = det3 u v a b c := by unfold det3; ring

private theorem det3_rev {A : Type*} (u v : A → ℝ) (a b c : A) :
    det3 u v c b a = -det3 u v a b c := by unfold det3; ring

private theorem det3_sl {A : Type*} {u v : A → ℝ} {a b c : A} (hab : u a < u b) (hbc : u b < u c) :
    0 < det3 u v a b c ↔ sl u v a b < sl u v b c := by
  unfold sl det3
  rw [div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
  constructor <;> intro h <;> linarith only [h]

private theorem det3_join {A : Type*} {u v : A → ℝ} {a b c d : A}
    (hab : u a < u b) (hbc : u b < u c) (hcd : u c < u d)
    (f : 0 < det3 u v a b c) (g : 0 < det3 u v b c d) :
    0 < det3 u v a b d ∧ 0 < det3 u v a c d := by
  have e := (det3_sl hab hbc).mp f
  have e' := (det3_sl hbc hcd).mp g
  exact ⟨(det3_sl hab (hbc.trans hcd)).mpr (e.trans (sl_outer hbc hcd e').1),
         (det3_sl (hab.trans hbc) hcd).mpr ((sl_outer hab hbc e).2.trans e')⟩

private theorem det3_down {A : Type*} {u v : A → ℝ} {a b c d : A}
    (hab : u a < u b) (hbc : u b < u c) (hcd : u c < u d)
    (f : det3 u v a b c < 0) (g : det3 u v b c d < 0) :
    det3 u v a b d < 0 ∧ det3 u v a c d < 0 := by
  have neg (a b c : A) : det3 u (-v) a b c = -det3 u v a b c := by simp [det3]; ring
  simpa only [neg,Left.neg_pos_iff] using det3_join (v:=-v) hab hbc hcd
    (by simpa only [neg,Left.neg_pos_iff] using f) (by simpa only [neg,Left.neg_pos_iff] using g)

/-- A counterclockwise five-cycle with strictly positive triples exposes every vertex. -/
private theorem convex_five (X Y : Pt →ₗ[ℝ] ℝ) (P : Finset Pt) (a b c d e : Pt)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P)
    (p012 : 0 < det3 X Y a b c) (p013 : 0 < det3 X Y a b d) (p014 : 0 < det3 X Y a b e)
    (p023 : 0 < det3 X Y a c d) (p024 : 0 < det3 X Y a c e) (p034 : 0 < det3 X Y a d e)
    (p123 : 0 < det3 X Y b c d) (p124 : 0 < det3 X Y b c e) (p134 : 0 < det3 X Y b d e)
    (p234 : 0 < det3 X Y c d e) : HasConvexNGon 5 P := by
  classical
  let edge (a b : Pt) : Pt →ₗ[ℝ] ℝ := (X b-X a) • Y - (Y b-Y a) • X
  have corner (u v w z t : Pt) (hv : 0 < det3 X Y t u v) (hw : 0 < det3 X Y t u w)
      (hz : 0 < det3 X Y t u z) (pw : 0 < det3 X Y u v w) (pz : 0 < det3 X Y u v z)
      (pt : 0 < det3 X Y u v t) :
      ∃ G : Pt →ₗ[ℝ] ℝ, G v < G u ∧ G w < G u ∧ G z < G u ∧ G t < G u := by
    refine ⟨-(edge t u + edge u v), ?_⟩
    simp only [edge,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      smul_eq_mul,LinearMap.neg_apply]
    unfold det3 at *
    exact ⟨by linarith only [hv],by linarith only [hw,pw],by linarith only [hz,pz],by linarith only [pt]⟩
  obtain ⟨G0,g0⟩ := corner a b c d e ((det3_cyc X Y b e a).symm ▸ ((det3_cyc X Y a b e).symm ▸ p014)) ((det3_cyc X Y c e a).symm ▸ ((det3_cyc X Y a c e).symm ▸ p024)) ((det3_cyc X Y d e a).symm ▸ ((det3_cyc X Y a d e).symm ▸ p034)) p012 p013 p014
  have ne01 : a ≠ b := fun e => g0.1.ne (congrArg G0 e.symm)
  have ne02 : a ≠ c := fun e => g0.2.1.ne (congrArg G0 e.symm)
  have ne03 : a ≠ d := fun e => g0.2.2.1.ne (congrArg G0 e.symm)
  have ne04 : a ≠ e := fun e => g0.2.2.2.ne (congrArg G0 e.symm)
  obtain ⟨G1,g1⟩ := corner b c d e a p012 p013 p014 p123 p124 ((det3_cyc X Y a b c).symm ▸ p012)
  have ne12 : b ≠ c := fun e => g1.1.ne (congrArg G1 e.symm)
  have ne13 : b ≠ d := fun e => g1.2.1.ne (congrArg G1 e.symm)
  have ne14 : b ≠ e := fun e => g1.2.2.1.ne (congrArg G1 e.symm)
  obtain ⟨G2,g2⟩ := corner c d e a b p123 p124 ((det3_cyc X Y a b c).symm ▸ p012) p234 ((det3_cyc X Y a c d).symm ▸ p023) ((det3_cyc X Y b c d).symm ▸ p123)
  have ne23 : c ≠ d := fun e => g2.1.ne (congrArg G2 e.symm)
  have ne24 : c ≠ e := fun e => g2.2.1.ne (congrArg G2 e.symm)
  obtain ⟨G3,g3⟩ := corner d e a b c p234 ((det3_cyc X Y a c d).symm ▸ p023) ((det3_cyc X Y b c d).symm ▸ p123) ((det3_cyc X Y a d e).symm ▸ p034) ((det3_cyc X Y b d e).symm ▸ p134) ((det3_cyc X Y c d e).symm ▸ p234)
  have ne34 : d ≠ e := fun e => g3.1.ne (congrArg G3 e.symm)
  obtain ⟨G4,g4⟩ := corner e a b c d ((det3_cyc X Y a d e).symm ▸ p034) ((det3_cyc X Y b d e).symm ▸ p134) ((det3_cyc X Y c d e).symm ▸ p234) ((det3_cyc X Y b e a).symm ▸ ((det3_cyc X Y a b e).symm ▸ p014)) ((det3_cyc X Y c e a).symm ▸ ((det3_cyc X Y a c e).symm ▸ p024)) ((det3_cyc X Y d e a).symm ▸ ((det3_cyc X Y a d e).symm ▸ p034))
  let S : Finset Pt := {a,b,c,d,e}
  refine ⟨S, by simp [S,ne01,ne02,ne03,ne04,ne12,ne13,ne14,ne23,ne24,ne34], by change S ⊆ P; simp [S,Finset.insert_subset_iff,ha,hb,hc,hd,he], convex_support ?_⟩
  intro q hq
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · refine ⟨G0,fun q hq hn => ?_⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact (hn rfl).elim | solve_by_elim [g0.1,g0.2.1,g0.2.2.1,g0.2.2.2]
  · refine ⟨G1,fun q hq hn => ?_⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact (hn rfl).elim | solve_by_elim [g1.1,g1.2.1,g1.2.2.1,g1.2.2.2]
  · refine ⟨G2,fun q hq hn => ?_⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact (hn rfl).elim | solve_by_elim [g2.1,g2.2.1,g2.2.2.1,g2.2.2.2]
  · refine ⟨G3,fun q hq hn => ?_⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact (hn rfl).elim | solve_by_elim [g3.1,g3.2.1,g3.2.2.1,g3.2.2.2]
  · refine ⟨G4,fun q hq hn => ?_⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact (hn rfl).elim | solve_by_elim [g4.1,g4.2.1,g4.2.2.1,g4.2.2.2]

/-- Nine points in general position contain a convex pentagon. -/
theorem nine (P : Finset ℝ²) (hn : P.card = 9) (hg : NonTrilinear (P : Set ℝ²)) :
    HasConvexNGon 5 P := by
  classical
  obtain ⟨X,Y,hX,hXY⟩ := axes P
  obtain ⟨p,hp,hmin⟩ := P.exists_min_image X (Finset.card_pos.mp (by omega))
  let Q := P.erase p
  let d : Pt → ℝ := fun q => X q-X p
  let o : Pt → ℝ := fun q => Y q-Y p
  let x : Pt → ℝ := fun q => o q / d q
  let y : Pt → ℝ := fun q => 1 / d q
  have sub : Q ⊆ P := Finset.erase_subset _ _
  have pos : ∀ q ∈ Q, 0 < d q := by
    intro q hq
    exact sub_pos.mpr ((hmin q (sub hq)).lt_of_ne (mt (hX hp (sub hq)) (Finset.ne_of_mem_erase hq).symm))
  have inj : Set.InjOn x (Q : Set Pt) := by
    intro a ha b hb e
    by_contra ne
    apply turn_ne X Y hX hXY hg hp (sub ha) (sub hb) (Finset.ne_of_mem_erase ha).symm ne
      (Finset.ne_of_mem_erase hb).symm
    exact ((div_eq_div_iff (pos a ha).ne' (pos b hb).ne').mp e).symm
  let U := Q.image x
  have hU : U.card = 8 := by
    rw [Finset.card_image_of_injOn inj,show Q.card = P.card-1 from Finset.card_erase_of_mem hp,hn]
  let enum := U.orderIsoOfFin hU
  have select (i : Fin 8) : ∃ a ∈ Q, x a = (enum i).val :=
    Finset.mem_image.mp (enum i).property
  choose V hV hxV using select
  have sm : StrictMono (x ∘ V) := by
    intro i j hij
    change x (V i) < x (V j)
    rw [hxV,hxV]
    exact Subtype.coe_lt_coe.mpr (enum.strictMono hij)
  let Z : Fin 9 → Pt := Fin.cases p V
  have mem (i : Fin 9) : Z i ∈ P := by
    cases i using Fin.cases with
    | zero => exact hp
    | succ i => exact sub (hV i)
  have mem' (i : Fin 9) (hi : 0 < i) : Z i ∈ Q := by
    cases i using Fin.cases with
    | zero => exact (lt_irrefl _ hi).elim
    | succ i => exact hV i
  have sm' {i j : Fin 9} (hi : 0 < i) (ij : i < j) : x (Z i) < x (Z j) := by
    cases i using Fin.cases with
    | zero => exact (lt_irrefl _ hi).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ ij).elim
      | succ j => exact sm (Fin.succ_lt_succ_iff.mp ij)
  have neZ {i j : Fin 9} (ij : i < j) : Z i ≠ Z j := by
    by_cases e : i=0
    · subst i; exact (Finset.ne_of_mem_erase (mem' j ij)).symm
    exact mt (congrArg x) (sm' (Fin.pos_iff_ne_zero.mpr e) ij).ne
  have nonz {i j k : Fin 9} (ij : i < j) (jk : j < k) : det3 X Y (Z i) (Z j) (Z k) ≠ 0 := by
    intro e; apply turn_ne X Y hX hXY hg (mem i) (mem j) (mem k) (neZ ij) (neZ jk) (neZ (ij.trans jk))
    dsimp only [det3] at e
    linarith only [e]
  have num {a b c : Pt} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) :
      det3 X Y a b c = d a * d b * d c * det3 x y a b c := by
    simp only [det3,x,y]; field_simp [(pos a ha).ne',(pos b hb).ne',(pos c hc).ne']
    dsimp only [d,o]; ring
  have scal {a b c : Pt} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) :
      0 < det3 X Y a b c ↔ 0 < det3 x y a b c := by
    have eq := num ha hb hc
    rw [eq]; exact mul_pos_iff_of_pos_left (mul_pos (mul_pos (pos a ha) (pos b hb)) (pos c hc))
  let O (i j k : Fin 9) := 0 < det3 X Y (Z i) (Z j) (Z k)
  have same {i j k : Fin 9} (hi : 0 < i) (ij : i < j) (jk : j < k) :
      O i j k ↔ 0 < det3 x y (Z i) (Z j) (Z k) := scal (mem' _ hi) (mem' _ (hi.trans ij)) (mem' _ ((hi.trans ij).trans jk))
  have minus {i j k : Fin 9} (hi : 0 < i) (ij : i < j) (jk : j < k) (h : ¬ O i j k) :
      det3 x y (Z i) (Z j) (Z k) < 0 := by
    refine lt_of_le_of_ne (le_of_not_gt (fun h' => h ((same hi ij jk).mpr h'))) ?_
    intro e
    apply nonz ij jk
    rw [num (mem' _ hi) (mem' _ (hi.trans ij)) (mem' _ ((hi.trans ij).trans jk)),e,mul_zero]
  obtain ⟨a,b,c,d,e,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := FiveTurn.findCycle O
    (fun i j k h => by
      change 0 < det3 X Y (Z j) (Z k) (Z i)
      rw [det3_cyc X Y (Z i) (Z j) (Z k)]; exact h)
    (fun i j k ij jk h => by
      have h' : det3 X Y (Z i) (Z j) (Z k) < 0 := lt_of_le_of_ne (le_of_not_gt h) (nonz ij jk)
      change 0 < det3 X Y (Z k) (Z j) (Z i)
      rw [det3_rev X Y (Z i) (Z j) (Z k),neg_pos]; exact h')
    (fun i j hi ij => by
      have e := (div_lt_div_iff₀ (pos _ (mem' _ hi)) (pos _ (mem' _ (hi.trans ij)))).mp (sm' hi ij)
      change 0 < det3 X Y p (Z i) (Z j)
      dsimp only [d,o] at e
      dsimp only [det3]; linarith only [e])
    (fun i j k l hi ij jk kl f g => by
      have e := det3_join (sm' hi ij) (sm' (hi.trans ij) jk) (sm' ((hi.trans ij).trans jk) kl)
        ((same hi ij jk).mp f) ((same (hi.trans ij) jk kl).mp g)
      exact ⟨(same hi ij (jk.trans kl)).mpr e.1,(same hi (ij.trans jk) kl).mpr e.2⟩)
    (fun i j k l hi ij jk kl f g => by
      have e := det3_down (sm' hi ij) (sm' (hi.trans ij) jk) (sm' ((hi.trans ij).trans jk) kl)
        (minus hi ij jk f) (minus (hi.trans ij) jk kl g)
      exact ⟨fun w => e.1.not_gt ((same hi ij (jk.trans kl)).mp w),
             fun w => e.2.not_gt ((same hi (ij.trans jk) kl).mp w)⟩)
  exact convex_five X Y P _ _ _ _ _ (mem a) (mem b) (mem c) (mem d) (mem e)
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀

end
end Erdos107.Upper
