import Submission.A.Base
noncomputable section
namespace Erdos104.A
open Erdos104 D Cu

def flipD (d : Draw) : Draw := ⟨d.b,d.a,d.c,fun e => d.p (mid e, fst e, lst e)⟩
def flipE (E : System) := E.image (fun e => (mid e, fst e, lst e))
def rotD (d : Draw) : Draw := ⟨d.b,d.c,d.a,fun e => d.p (lst e, fst e, mid e)⟩
def rotE (E : System) := E.image (fun e => (mid e,lst e,fst e))

variable {P Q : Draw → System → Prop}

namespace ApiAux

lemma examples (h : Dense P) : ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, ∃ d E,
    Good d E ∧ E.Nonempty ∧ P d E ∧ L ≤ N E ∧ Large δ E := by
  obtain ⟨δ, hd, H⟩ := h
  refine ⟨δ, hd, fun L => ?_⟩
  obtain ⟨d,E,hg,hp,hn,hl⟩ := H (L + 1)
  refine ⟨d,E,hg,?_,hp,(Nat.le_succ L).trans hn,hl⟩
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [N] at hn
  · exact hE

lemma nonempty_of_fraction {E F : System} {r : ℝ} (he : E.Nonempty) (hr : 0 < r)
    (h : r * (E.card : ℝ) ≤ F.card) : F.Nonempty :=
  Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hr (Nat.cast_pos.mpr
    (Finset.card_pos.mpr he))).trans_le h))

end ApiAux

open ApiAux

theorem Dense.imp (h : Dense P) (f : ∀ d E, Good d E → E.Nonempty → P d E → Q d E) :
    Dense Q := by
  obtain ⟨δ, hd, H⟩ := examples h
  refine ⟨δ, hd, fun L => ?_⟩
  obtain ⟨d,E,hg,he,hp,hn,hl⟩ := H L
  exact ⟨d,E,hg,f d E hg he hp,hn,hl⟩

theorem Dense.sub (h : Dense P) (r : ℝ) (hr : 0 < r) (f : ∀ d E, Good d E → E.Nonempty →
    P d E → ∃ F ⊆ E, r * (E.card:ℝ) ≤ F.card ∧ Q d F) : Dense Q := by
  obtain ⟨δ, hd, H⟩ := examples h
  refine ⟨r * δ, mul_pos hr hd, fun L => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt ((L:ℝ)^2 / (r * δ))
  obtain ⟨d,E,hg,he,hp,hn,hl⟩ := H M
  obtain ⟨F,hs,hc,hq⟩ := f d E hg he hp
  have hN : N F ≤ N E := by
    unfold N
    gcongr
  have hF : r * δ * (N E:ℝ)^2 ≤ F.card := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl hr.le).trans hc
  refine ⟨d,F,hg.sub hs,hq,?_,?_⟩
  · have hM' : M ≤ (N E)^2 := hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have hL : (L:ℝ)^2 ≤ (N F:ℝ)^2 := calc
      _ ≤ r * δ * M := by
        rw [div_lt_iff₀ (mul_pos hr hd), mul_comm] at hM
        exact hM.le
      _ ≤ r * δ * (N E:ℝ)^2 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hM') (mul_pos hr hd).le
      _ ≤ F.card := hF
      _ ≤ _ := (ratio_bounds (hg.slim.sub hs)).1.trans (ratio_bounds (hg.slim.sub hs)).2
    exact_mod_cast le_of_sq_le_sq hL (by positivity)
  · unfold Large
    exact le_trans (by gcongr) hF

open Filter in
theorem Dense.pass (h : Dense P) {ι : Type} [Finite ι] {R : ι → Draw → System → Prop}
    (f : ∀ d E, Good d E → E.Nonempty → P d E → ∃ q : Edge → ι,
      ∀ i F, F ⊆ E → F.Nonempty → (∀ e ∈ F, q e = i) → R i d F) :
    ∃ i, Dense (R i) := by
  classical
  let := Fintype.ofFinite ι
  let r := (Fintype.card ι + 1 : ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hex : Dense (fun d F => ∃ i, R i d F) := by
    apply h.sub r hr
    intro d E hg he hp
    obtain ⟨q,hq⟩ := f d E hg he hp
    have hb : (E.image q).card • (r * (E.card:ℝ)) ≤ (E.card:ℝ) := by
      rw [nsmul_eq_mul, ← mul_assoc]
      apply mul_le_of_le_one_left (by positivity)
      unfold r
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨i,_,hi⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (f := q) (fun _ => Finset.mem_image_of_mem q) (he.image q) hb
    have hs := Finset.filter_subset (fun e => q e = i) E
    exact ⟨_,hs,hi,i,hq i _ hs (nonempty_of_fraction he hr hi)
      (fun _ hx => (Finset.mem_filter.mp hx).2)⟩
  obtain ⟨δ,hd,H⟩ := hex
  have hf : ∃ᶠ L : ℕ in atTop, ∃ i d E, Good d E ∧ R i d E ∧ L ≤ N E ∧ Large δ E := by
    apply frequently_atTop.mpr
    intro L
    obtain ⟨d,E,hg,⟨i,hi⟩,hn,hl⟩ := H L
    exact ⟨L,le_rfl,i,d,E,hg,hi,hn,hl⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp hf
  refine ⟨i,δ,hd,fun L => ?_⟩
  obtain ⟨M,hM,d,E,hg,hR,hn,hl⟩ := frequently_atTop.mp hi L
  exact ⟨d,E,hg,hR,hM.trans hn,hl⟩

theorem Dense.either (h : Dense P) {T : Draw → System → Prop}
    (f : ∀ d E, Good d E → E.Nonempty → P d E → ∃ q : Edge → Prop,
      ∀ F, F ⊆ E → F.Nonempty → ((∀ e ∈ F, q e) → Q d F) ∧ ((∀ e ∈ F, ¬q e) → T d F)) :
    Dense Q ∨ Dense T := by
  classical
  have h' : ∃ i : Bool, Dense (if i then Q else T) := by
    apply h.pass (R := fun i : Bool => if i then Q else T)
    intro d E hg he hp
    obtain ⟨q,hq⟩ := f d E hg he hp
    refine ⟨fun e => decide (q e), ?_⟩
    intro i F hs hn hc
    cases i
    · exact (hq F hs hn).2 fun e he => of_decide_eq_false (hc e he)
    · exact (hq F hs hn).1 fun e he => of_decide_eq_true (hc e he)
  obtain ⟨b,hb⟩ := h'
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

namespace ApiAux

lemma injImage {α : Type} {E : System} {u : Edge → Edge} {p : Edge → α}
    (h : Set.InjOn (fun e => p (u e)) ↑E) : Set.InjOn p ↑(E.image u) := by
  intro e he f hf hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hf
  exact congrArg u (h hx hy hp)

lemma revPair {E : System} {a b : Edge → ℕ}
    (h : Set.InjOn (fun e => (a e,b e)) ↑E) : Set.InjOn (fun e => (b e,a e)) ↑E :=
  fun _ hx _ hy he => h hx hy (congrArg Prod.swap he)

lemma revTr {p a b : Pt} (h : tr p a b) : tr p b a := by
  unfold tr at *
  intro ht
  apply h
  linarith only [ht]

lemma goodFlip {d : Draw} {E : System} (h : Good d E) : Good (flipD d) (flipE E) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨injImage (revPair h.slim.1), injImage (revPair h.slim.2.2),
      injImage (revPair h.slim.2.1)⟩
  · unfold flipE; rw [Finset.image_image]; exact h.ib
  · unfold flipE; rw [Finset.image_image]; exact h.ia
  · unfold flipE; rw [Finset.image_image]; exact h.ic
  · exact injImage h.ip
  · intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have t := h.reg x hx
    exact ⟨t.ib,t.ia,t.ic,revTr t.ab,revTr t.ca,revTr t.bc⟩

lemma goodRot {d : Draw} {E : System} (h : Good d E) : Good (rotD d) (rotE E) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨injImage h.slim.2.1, injImage h.slim.2.2, injImage h.slim.1⟩
  · unfold rotE; rw [Finset.image_image]; exact h.ib
  · unfold rotE; rw [Finset.image_image]; exact h.ic
  · unfold rotE; rw [Finset.image_image]; exact h.ia
  · exact injImage h.ip
  · intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have t := h.reg x hx
    exact ⟨t.ib,t.ic,t.ia,t.bc,t.ca,t.ab⟩

lemma flip_counts (E : System) : N (flipE E) = N E ∧ (flipE E).card = E.card := by
  constructor
  · unfold N flipE
    simp only [Finset.image_image]
    exact max_left_comm _ _ _
  · unfold flipE
    apply Finset.card_image_of_injective
    intro e f h
    exact congrArg (fun x : Edge => (mid x, fst x, lst x)) h

lemma rot_counts (E : System) : N (rotE E) = N E ∧ (rotE E).card = E.card := by
  constructor
  · simp only [N, rotE, Finset.image_image, Function.comp_def, fst, mid, lst,
      max_comm, max_left_comm]
  · unfold rotE
    apply Finset.card_image_of_injective
    intro e f h
    exact congrArg (fun x : Edge => (lst x, fst x, mid x)) h

end ApiAux

theorem Dense.flip (h : Dense P)
    (f : ∀ d E, Good d E → E.Nonempty → P d E → Q (flipD d) (flipE E)) : Dense Q := by
  obtain ⟨δ, hd, H⟩ := examples h
  refine ⟨δ, hd, fun L => ?_⟩
  obtain ⟨d,E,hg,he,hp,hn,hl⟩ := H L
  obtain ⟨hn',hc⟩ := flip_counts E
  refine ⟨flipD d,flipE E,goodFlip hg,f d E hg he hp,?_,?_⟩
  · rwa [hn']
  · unfold Large; rw [hn',hc]; exact hl

theorem Dense.rot (h : Dense P)
    (f : ∀ d E, Good d E → E.Nonempty → P d E → Q (rotD d) (rotE E)) : Dense Q := by
  obtain ⟨δ, hd, H⟩ := examples h
  refine ⟨δ, hd, fun L => ?_⟩
  obtain ⟨d,E,hg,he,hp,hn,hl⟩ := H L
  obtain ⟨hn',hc⟩ := rot_counts E
  refine ⟨rotD d,rotE E,goodRot hg,f d E hg he hp,?_,?_⟩
  · rwa [hn']
  · unfold Large; rw [hn',hc]; exact hl

namespace ApiAux
open Finset

def pairs (E : System) (g : Edge → ℕ) : Finset (Edge × Edge) :=
  (E ×ˢ E).filter fun p => g p.1 = g p.2

def ordered (E : System) (g : Edge → ℕ) (v : Edge → ℝ) :=
  (pairs E g).filter fun p => v p.2 ≤ v p.1

lemma mem_ordered {E : System} {g : Edge → ℕ} {v : Edge → ℝ} {p : Edge × Edge} :
    p ∈ ordered E g v ↔ p.1 ∈ E ∧ p.2 ∈ E ∧ g p.1 = g p.2 ∧ v p.2 ≤ v p.1 := by
  simp only [ordered, pairs, mem_filter, mem_product, and_assoc]

/-- Count pairs with a common label as a sum of squared fiber sizes. -/
lemma pairs_bound (E : System) (g : Edge → ℕ) :
    E.card ^ 2 ≤ (E.image g).card * (pairs E g).card := by
  let F := fun i => E.filter fun e => g e = i
  have hmap : Set.MapsTo (fun p : Edge × Edge => g p.1) ↑(pairs E g) ↑(E.image g) := by
    intro p hp
    exact mem_image_of_mem g (mem_product.mp (mem_filter.mp hp).1).1
  have he : (pairs E g).card = ∑ i ∈ E.image g, (F i).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro i _
    rw [pow_two, ← card_product]
    congr 1
    ext p
    simp only [pairs, F, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hg⟩,hi⟩
      exact ⟨⟨ha,hi⟩,hb,hg.symm.trans hi⟩
    · rintro ⟨⟨ha,hi⟩,hb,hj⟩
      exact ⟨⟨⟨ha,hb⟩,hi.trans hj.symm⟩,hi⟩
  rw [he, card_eq_sum_card_image g E]
  exact sq_sum_le_card_mul_sum_sq (s := E.image g) (f := fun i => (F i).card)

/-- Ordering by value retains at least half the pairs, including all ties. -/
lemma ordered_bound (E : System) (g : Edge → ℕ) (v : Edge → ℝ) :
    (pairs E g).card ≤ 2 * (ordered E g v).card := by
  let S := ordered E g v
  have hs : pairs E g ⊆ S ∪ S.image Prod.swap := by
    intro p hp
    obtain ⟨h,hg⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    apply mem_union.mpr
    rcases le_total (v p.2) (v p.1) with hv | hv
    · exact Or.inl (mem_ordered.mpr ⟨ha,hb,hg,hv⟩)
    · exact Or.inr (mem_image.mpr ⟨p.swap,mem_ordered.mpr ⟨hb,ha,hg.symm,hv⟩,rfl⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))

/-- Pigeonhole on the label of the smaller edge after double counting. -/
lemma many_ordered {δ : ℝ} {E : System} (hd : 0 < δ) (he : E.Nonempty) (hl : Large δ E)
    {q g : Edge → ℕ} (hq : (E.image q).card ≤ N E) (hg : (E.image g).card ≤ N E)
    (v : Edge → ℝ) : ∃ i : ℕ, δ/2 * (E.card:ℝ) ≤
      ((ordered E g v).filter fun p => q p.2 = i).card := by
  have hc : (E.card:ℝ)^2 ≤ (N E:ℝ) * (2 * ((ordered E g v).card:ℝ)) := by
    exact_mod_cast (pairs_bound E g).trans (Nat.mul_le_mul hg (ordered_bound E g v))
  have hn : (0:ℝ) < N E := Nat.cast_pos.mpr
    ((card_pos.mpr (he.image fst)).trans_le (le_max_left _ _))
  have hb : (E.image q).card • (δ/2 * (E.card:ℝ)) ≤ ((ordered E g v).card:ℝ) := by
    rw [nsmul_eq_mul]
    calc
      _ ≤ (N E:ℝ) * (δ/2 * (E.card:ℝ)) := by gcongr
      _ ≤ _ := by
        apply (mul_le_mul_iff_right₀ (show 0 < (N E:ℝ) * 2 by positivity)).mp
        calc
          _ = δ * (N E:ℝ)^2 * (E.card:ℝ) := by ring
          _ ≤ (E.card:ℝ)^2 := by
            rw [pow_two (E.card:ℝ)]
            exact mul_le_mul_of_nonneg_right hl (by positivity)
          _ ≤ _ := hc.trans_eq (by ring)
  obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun p : Edge × Edge => q p.2)
    (fun _ hp => mem_image_of_mem q (mem_ordered.mp hp).2.1) (he.image q) hb
  exact ⟨i,hi⟩

end ApiAux

theorem Dense.anchored (h : Dense P) (f : ∀ d E, Good d E → E.Nonempty →
    P d E → ∃ q : Edge → ℕ, (E.image q).card ≤ N E ∧
    ∃ val : Edge → ℝ, ∃ R : Edge → Edge → Prop,
      (∀ F ⊆ E, F.Nonempty → (∃ i, ∀ e ∈ F, ∃ f ∈ E, q f = i ∧ R e f ∧ val f ≤ val e) → Q d F) ∧
      (∃ g : Edge → ℕ, (E.image g).card ≤ N E ∧ Set.InjOn (fun e => (q e,g e)) ↑E ∧ ∀ e ∈ E, ∀ f ∈ E, g e = g f → R e f)) : Dense Q := by
  obtain ⟨δ,hd,H⟩ := h
  have h' : Dense (fun d E => P d E ∧ Large δ E) := by
    refine ⟨δ,hd,fun L => ?_⟩
    obtain ⟨d,E,hs,hp,hn,hl⟩ := H L
    exact ⟨d,E,hs,⟨hp,hl⟩,hn,hl⟩
  apply h'.sub (δ/2) (by positivity)
  intro d E hs he hp
  obtain ⟨q,hq,v,R,hQ,g,hg,hinj,hrel⟩ := f d E hs he hp.1
  obtain ⟨i,hi⟩ := many_ordered hd he hp.2 hq hg v
  let S := (ordered E g v).filter fun p => q p.2 = i
  let F := S.image Prod.fst
  have mem {p : Edge × Edge} (h : p ∈ S) :
      p.1 ∈ E ∧ p.2 ∈ E ∧ g p.1 = g p.2 ∧ v p.2 ≤ v p.1 ∧ q p.2 = i := by
    simp only [S, Finset.mem_filter, mem_ordered, and_assoc] at h
    exact h
  -- The first edge determines the common g-label. The other edge has q-label i,
  -- so projecting to the first coordinate does not lose any pairs.
  have hfirst : Set.InjOn (Prod.fst : Edge × Edge → Edge) ↑S := by
    intro p hp t ht hpt
    obtain ⟨_,hp₂,hgp,_,hqp⟩ := mem hp
    obtain ⟨_,ht₂,hgt,_,hqt⟩ := mem ht
    refine Prod.ext hpt (hinj hp₂ ht₂ ?_)
    exact Prod.ext (hqp.trans hqt.symm) (hgp.symm.trans ((congrArg g hpt).trans hgt))
  have hc : δ/2 * (E.card:ℝ) ≤ F.card := by
    unfold F
    rw [Finset.card_image_of_injOn hfirst]
    exact hi
  have hF : F ⊆ E := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    exact (mem hp).1
  refine ⟨F,hF,hc,hQ F hF (nonempty_of_fraction he (by positivity) hc) ⟨i,?_⟩⟩
  intro e he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ha,hb,hg,hv,hq⟩ := mem hp
  exact ⟨p.2,hb,hq,hrel _ ha _ hb hg,hv⟩

end Erdos104.A
