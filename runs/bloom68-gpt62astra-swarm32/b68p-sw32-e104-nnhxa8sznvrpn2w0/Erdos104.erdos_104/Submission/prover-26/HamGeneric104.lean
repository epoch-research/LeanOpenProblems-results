import Submission.HamAlign104
import Submission.HamPencil104
import Submission.HamReference104

/-! # Finite polynomial ham-sandwich by determinant crossing parity -/

namespace Erdos104.Ham.Geometry

open Erdos104.Ham.Partition (Vec GeneralPosition)
open Finset Filter Set
open scoped Classical Topology

noncomputable section
universe u

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

private def events (V W : α → Vec (n+1)) : Set ℝ := {s | ∃ H, singular (seg V W s) H}

private lemma events_finite {V W : α → Vec (n+1)} (h : IsGoodSegment V W) : (events V W).Finite := by
  let T (e : Fin (n+1) ↪ α) := {s : ℝ | minor (seg V W s) e = 0}
  have hT (e) : (T e).Subsingleton := by
    intro x hx y hy
    change minor (seg V W x) e = 0 at hx
    change minor (seg V W y) e = 0 at hy
    rw [h.affineMinor _ e.injective] at hx hy
    have h := minor_ne V h.gp₀ e e.injective
    have hc : minor W e - minor V e ≠ 0 := by
      intro hc
      have := sub_eq_zero.mp hc
      rw [this] at hx
      exact h (by linarith)
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-y)*(minor W e-minor V e) = 0 by linear_combination hx-hy)).resolve_right hc
  apply (finite_iUnion fun e => (hT e).finite).subset
  rintro s ⟨_,e,he,_,hz⟩
  exact mem_iUnion.mpr ⟨⟨e,he⟩,hz⟩

omit [DecidableEq α] in
private lemma parity_congr (col : α → Fin n) {V W : α → Vec (n+1)}
    (h : ∀ t, Flip.Rainbow col t → ∀ a, orient V t a = orient W t a) : parity col V = parity col W := by
  have he : Flip.balancedRain col (orient V) = Flip.balancedRain col (orient W) := by
    ext t; simp only [Flip.mem_balancedRain, and_congr_right_iff]
    intro ht
    unfold Flip.Balanced
    rw [show orient V t = orient W t from funext (h t ht)]
  simp only [parity,he]

private lemma isign_unit {x : ℝ} (hx : x ≠ 0) : isign x = 1 ∨ isign x = -1 := by
  rcases hx.lt_or_gt with h|h <;> simp [isign,h,h.not_gt]

private lemma affine_sign_eq (A B l r : ℝ) (x y : Icc l r)
    (hz : ∀ s ∈ Icc l r, (1-s)*A + s*B ≠ 0) :
    isign ((1-(x:ℝ))*A+(x:ℝ)*B) = isign ((1-(y:ℝ))*A+(y:ℝ)*B) := by
  let f (s : ℝ) := (1-s)*A+s*B
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h (u v : Icc l r) (hu : f u < 0) (hv : 0 < f v) : False := by
    obtain ⟨s,hs,hsf⟩ := isPreconnected_Icc.intermediate_value u.2 v.2 hc.continuousOn ⟨hu.le,hv.le⟩
    exact hz _ hs hsf
  change isign (f x) = isign (f y)
  rcases (hz x x.2).lt_or_gt with hx|hx <;> rcases (hz y y.2).lt_or_gt with hy|hy
  · change f x < 0 at hx; change f y < 0 at hy; simp [isign,hx,hy,hx.not_gt,hy.not_gt]
  · exact (h x y hx hy).elim
  · exact (h y x hy hx).elim
  · simp [isign,show 0 < f x from hx,show 0 < f y from hy]

private lemma affine_sign_flip (A B l c r : ℝ) (hl : l < c) (hr : c < r)
    (hA : A ≠ 0) (hz : (1-c)*A + c*B = 0) :
    isign ((1-r)*A+r*B) = - isign ((1-l)*A+l*B) := by
  have hAB : B-A ≠ 0 := by
    intro hh; rw [sub_eq_zero.mp hh] at hz; exact hA (by linarith)
  have hl' : (1-l)*A+l*B = (l-c)*(B-A) := by linear_combination hz
  have hr' : (1-r)*A+r*B = (r-c)*(B-A) := by linear_combination hz
  rw [hl',hr']
  rcases hAB.lt_or_gt with hd|hd
  · have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr hr) hd
    have h2 := mul_pos_of_neg_of_neg (sub_neg.mpr hl) hd
    simp [isign,h1,h1.not_gt,h2]
  · have h1 := mul_pos (sub_pos.mpr hr) hd
    have h2 := mul_neg_of_neg_of_pos (sub_neg.mpr hl) hd
    simp [isign,h1,h2,h2.not_gt]

omit [Fintype α] in
private lemma sign_stable {V W : α → Vec (n+1)} (h : IsGoodSegment V W) {t : Fin n → α} {a : α}
    (he : Function.Injective (Fin.snoc t a)) {l r : ℝ} (x y : Icc l r)
    (hz : ∀ s ∈ Icc l r, detRow (seg V W s) t a ≠ 0) : orient (seg V W x) t a = orient (seg V W y) t a := by
  simp only [orient,detRow,h.affineMinor _ he]
  apply affine_sign_eq _ _ l r x y
  intro s hs
  simpa only [detRow,h.affineMinor _ he] using hz s hs

private lemma parity_single_event (col : α → Fin n) {V W : α → Vec (n+1)} (h : IsGoodSegment V W)
    {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) (hl' : l ∉ events V W) (hr' : r ∉ events V W)
    (hs : (Icc l r ∩ events V W).Subsingleton) : parity col (seg V W l) = parity col (seg V W r) := by
  let L : Icc l r := ⟨l,le_refl _,hlr⟩
  let R : Icc l r := ⟨r,hlr,le_refl _⟩
  rcases (Icc l r ∩ events V W).eq_empty_or_nonempty with hno|⟨c,hc,hce⟩
  · apply parity_congr
    intro t ht a
    by_cases ha : a ∈ Flip.chosen t
    · simp [orient,detRow_selected ha]
    have hinj := snoc_inj (rainbow_inj ht) ha
    apply sign_stable h hinj L R
    intro s hsr hz
    have hm : s ∈ Icc l r ∩ events V W := ⟨hsr,_,_,hinj,rfl,hz⟩
    exact Set.notMem_empty _ (hno ▸ hm)
  let C : Icc l r := ⟨c,hc⟩
  obtain ⟨H,hH⟩ := hce
  have hsc := h.simple c ⟨hl.trans hc.1,hc.2.trans hr⟩
  have stab (t : Fin n → α) (ht : Flip.Rainbow col t) (a : α) (hn : ¬Flip.Hit H t a) (x y : Icc l r) :
      orient (seg V W x) t a = orient (seg V W y) t a := by
    by_cases ha : a ∈ Flip.chosen t
    · simp [orient,detRow_selected ha]
    have hinj := snoc_inj (rainbow_inj ht) ha
    apply sign_stable h hinj x y
    intro s hsr hz
    have hsz : singular (seg V W s) (tupleSet (Fin.snoc t a)) := ⟨_,hinj,rfl,hz⟩
    have he : s=c := hs ⟨hsr,_,hsz⟩ ⟨hc,H,hH⟩
    subst s
    apply hn
    exact ⟨ha,(tupleSet_snoc t a).symm.trans (hsc hsz hH)⟩
  apply Flip.card_balancedRain_mod_two (H := H)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht a ha; simp [orient,detRow_selected ha,isign]
  · intro t ht a ha; apply isign_unit
    intro hz
    exact hl' ⟨_,_,snoc_inj (rainbow_inj ht) ha,rfl,hz⟩
  · intro t ht a ha; exact stab t ht a ha R L
  · intro t ht a ha
    have hinj := snoc_inj (rainbow_inj ht) ha.1
    have hz := minor_zero_of_singular_tuple hH hinj ((tupleSet_snoc t a).trans ha.2)
    simp only [orient,detRow,h.affineMinor _ hinj] at hz ⊢
    exact affine_sign_flip _ _ l c r
      (lt_of_le_of_ne hc.1 fun he => hl' (he ▸ ⟨_,hH⟩))
      (lt_of_le_of_ne hc.2 fun he => hr' (he ▸ ⟨_,hH⟩))
      (minor_ne V h.gp₀ _ hinj) hz
  · intro t u ht hu a b hta hub
    obtain ⟨e,he,hsign⟩ := align_of_unique_singular col _ hH hsc t u ht hu a b hta hub
    refine ⟨e,he,fun z hz => ?_⟩
    have hnt (v : Fin n → α) : ¬ Flip.Hit H v z := fun h => hz (h.2 ▸ mem_insert_self ..)
    exact (stab t ht z (hnt _) L C).trans ((hsign _ hz).trans (congrArg (e * ·) (stab u hu z (hnt _) C L)))

/-- Parity is locally unchanged across the finite list of isolated critical times. -/
theorem parity_of_goodSegment (col : α → Fin n) {V W : α → Vec (n+1)} (h : IsGoodSegment V W) :
    parity col V = parity col W := by
  classical
  let T := (events_finite h).toFinset
  have hT {s : ℝ} : s ∈ T ↔ s ∈ events V W := (events_finite h).mem_toFinset
  let J (l r : ℝ) := T.filter fun z => z ∈ Icc l r
  have go (d : ℕ) : ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → l ≤ r → l ∉ events V W → r ∉ events V W →
      (J l r).card ≤ d → parity col (seg V W l) = parity col (seg V W r) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l r hl hr hlr hl' hr' hd
      by_cases he : ∃ x ∈ J l r, ∃ y ∈ J l r, x < y
      · obtain ⟨x,hx,y,hy,hxy⟩ := he
        obtain ⟨_,hxl,hxr⟩ := mem_filter.mp hx
        obtain ⟨_,hyl,hyr⟩ := mem_filter.mp hy
        obtain ⟨s,⟨hxS,hSy⟩,hnot⟩ := (Ioo_infinite hxy).exists_notMem_finite (events_finite h)
        have hls := hxl.trans hxS.le
        have hsr := hSy.le.trans hyr
        have h₁ : (J l s).card < (J l r).card := by
          apply Finset.card_lt_card
          have hs : J l s ⊆ J l r := by
            intro z hz
            obtain ⟨hz, hzl, hzs⟩ := mem_filter.mp hz
            exact mem_filter.mpr ⟨hz, hzl, hzs.trans hsr⟩
          refine (Finset.ssubset_iff_of_subset hs).2
            ⟨y,hy,fun hy' => hSy.not_ge (mem_filter.mp hy').2.2⟩
        have h₂ : (J s r).card < (J l r).card := by
          apply Finset.card_lt_card
          have hs : J s r ⊆ J l r := by
            intro z hz
            obtain ⟨hz, hzs, hzr⟩ := mem_filter.mp hz
            exact mem_filter.mpr ⟨hz, hls.trans hzs, hzr⟩
          refine (Finset.ssubset_iff_of_subset hs).2
            ⟨x,hx,fun hx' => hxS.not_ge (mem_filter.mp hx').2.1⟩
        exact (ih _ (h₁.trans_le hd) l s hl (hsr.trans hr) hls hl' hnot le_rfl).trans
          (ih _ (h₂.trans_le hd) s r (hl.trans hls) hr hsr hnot hr' le_rfl)
      · apply parity_single_event col h hl hr hlr hl' hr'
        intro x hx y hy
        have hx' : x ∈ J l r := mem_filter.mpr ⟨hT.mpr hx.2,hx.1⟩
        have hy' : y ∈ J l r := mem_filter.mpr ⟨hT.mpr hy.2,hy.1⟩
        exact le_antisymm (le_of_not_gt fun h => he ⟨y,hy',x,hx',h⟩)
          (le_of_not_gt fun h => he ⟨x,hx',y,hy',h⟩)
  have hend (z : ℝ) (hz : GeneralPosition (seg V W z)) : z ∉ events V W := by
    rintro ⟨_,e,hi,_,hn⟩; exact minor_ne _ hz _ hi hn
  simpa only [seg_zero,seg_one] using go _ 0 1 le_rfl le_rfl zero_le_one
    (hend 0 (by simpa only [seg_zero] using h.gp₀)) (hend 1 (by simpa only [seg_one] using h.gp₁)) le_rfl

private lemma oneRowParity (col : α → Fin n) (V W : α → Vec (n+1))
    (hV : GeneralPosition V) (hW : GeneralPosition W) (a : α) (h : ∀ x, x ≠ a → V x = W x) :
    parity col V = parity col W := by
  obtain ⟨z,hz,hz'⟩ := exists_two_goodSegments_update V W hV hW a h
  exact (parity_of_goodSegment col hz).trans (parity_of_goodSegment col hz')

open Polynomial

private lemma generic_update (V : α → Vec (n+1)) (a : α) (u v : Vec (n+1))
    (x : ℝ → Vec (n+1)) (hx : ∀ s j, x s j = (1-s)*u j+s*v j) (t : ℝ)
    (hgp : GeneralPosition (Function.update V a (x t))) :
    ∀ᶠ s in cofinite, GeneralPosition (Function.update V a (x s)) := by
  suffices h : ∀ᶠ s : ℝ in cofinite, ∀ e : Fin (n+1) ↪ α, minor (Function.update V a (x s)) e ≠ 0 by
    filter_upwards [h] with s hs e he
    exact Matrix.linearIndependent_rows_of_det_ne_zero (hs ⟨e,he⟩)
  apply eventually_all.mpr
  intro e
  let M := Matrix.of fun (i j : Fin (n+1)) => if e i = a then (1-X) * C (u j) + X*C (v j) else C (V (e i) j)
  have hv (s : ℝ) : M.det.eval s = minor (Function.update V a (x s)) e := by
    change evalRingHom s M.det = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j; by_cases hi : e i = a <;> (simp [M,hi, RingHom.mapMatrix_apply, Matrix.map_apply, hx]; try ring)
  have hM : M.det ≠ 0 := by
    intro hh
    exact minor_ne _ hgp e e.injective ((hv t).symm.trans (by rw [hh,eval_zero]))
  filter_upwards [(finite_setOfPred_isRoot hM).compl_mem_cofinite] with s hs
  rwa [←hv]

/-- Via paired generic one-row updates every two general configurations have equal parity. -/
theorem parity_invariant (col : α → Fin n) (V W : α → Vec (n+1))
    (hV : GeneralPosition V) (hW : GeneralPosition W) : parity col V = parity col W := by
  classical
  let sep (P Q : α → Vec (n+1)) := univ.filter fun a => P a ≠ Q a
  have go (d : ℕ) : ∀ P Q, GeneralPosition P → GeneralPosition Q → (sep P Q).card ≤ d → parity col P = parity col Q := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro P Q hp hq hd
      by_cases hPQ : P=Q
      · rw [hPQ]
      obtain ⟨a,ha⟩ := Function.ne_iff.mp hPQ
      let x (s : ℝ) (j : Fin (n+1)) := (1-s)*P a j+s*Q a j
      have hx₀ : Function.update P a (x 0) = P := by simp [x,show (fun j => P a j) = P a from rfl]
      have hx₁ : Function.update Q a (x 1) = Q := by simp [x,show (fun j => Q a j) = Q a from rfl]
      have hp' := generic_update P a (P a) (Q a) x (fun _ _ => rfl) 0 (by rw [hx₀]; exact hp)
      have hq' := generic_update Q a (P a) (Q a) x (fun _ _ => rfl) 1 (by rw [hx₁]; exact hq)
      obtain ⟨s,hsP,hsQ⟩ := (hp'.and hq').exists
      let P' := Function.update P a (x s)
      let Q' := Function.update Q a (x s)
      have hne : (sep P' Q').card < (sep P Q).card := by
        apply Finset.card_lt_card
        apply (Finset.ssubset_iff_of_subset ?_).2
        · exact ⟨a, by simpa [sep] using ha, by simp [sep,P',Q']⟩
        · intro b hb; by_cases hb' : b = a
          · subst b; simp [sep,P',Q'] at hb
          · simpa [sep,P',Q',hb'] using hb
      have hpQ := ih _ (hne.trans_le hd) _ _ hsP hsQ le_rfl
      apply (oneRowParity col P P' hp hsP a (fun _ hh => by simp [P',hh])).trans
      exact hpQ.trans (oneRowParity col Q' Q hsQ hq a (fun _ hh => by simp [Q',hh]))
  exact go _ V W hV hW le_rfl

/-- Generic ham-sandwich theorem for equally weighted finite label families. -/
theorem oddGeneric (n : ℕ) : Partition.OddGeneric.{u} n :=
  oddGeneric_of_parity_invariant n fun α _ col V W hv hw => by
    classical exact parity_invariant col V W hv hw

/-- The resulting unconditional strict sign-cell polynomial partition for planar point sets. -/
theorem polynomial_partition (A : Finset Partition.Point) (k : ℕ) :
    ∃ (t : ℕ) (P : Fin t → Partition.BP), Partition.IsPartition A k P :=
  Partition.polynomial_partition oddGeneric A k

end
end Erdos104.Ham.Geometry
