import Submission.E66FiberHost

/-!
# Counting four-mode flat masks on physical coarse slots

Only an *inactive* endpoint is tested. Each link is encoded by the two field digits
of the left site; the menu depends on which endpoints are tested. In the right-only
case the right x digit and the two actual carry poses suffice. After multiplication
by every inactive prime price (including one-sided ones), all four menus cost at
most `32*p^2`. No compatibility of the active slots across layouts is used.
-/

noncomputable section
namespace E66MixedBad
open E66Layout E66NearRow E66BadFiber Finset
open scoped E66NearRow

abbrev inactive (P : SitePlan) (s : ℕ) := (P.layout s).links \ P.active s

def Pass (P : SitePlan) (s a : ℕ) : Prop := ∀ e ∈ inactive P s, Flat P e (P.tag s a) a

def price (P : SitePlan) (s : ℕ) : ℝ := ∏ e ∈ inactive P s, (P.prime e.bits : ℝ)

def normalized (P : SitePlan) (s a : ℕ) : ℝ := open Classical in if Pass P s a then price P s else 0

theorem normalized_nonneg (P : SitePlan) (s a : ℕ) : 0 ≤ normalized P s a := by
  unfold normalized price; split_ifs <;> positivity

/-- Change the presentation or the decision procedure of the flat test. -/
theorem normalized_eq_indicator (P : SitePlan) (s a : ℕ) {ok : Prop} [Decidable ok]
    (h : ok ↔ Pass P s a) : normalized P s a = (if ok then 1 else 0) * price P s := by
  classical
  by_cases hp : ok
  · simp [normalized,hp,h.mp hp]
  · simp [normalized,hp,h.not.mp hp]

/-- The right hand side is literally the unfolded `E66MacroMean.Sites.normalized`
of f90 (up to its decision procedure). `range_of_eq_mask` in `E66MixedSites`
accepts the named f90 bridge without any relation between the active masks. -/
theorem normalized_eq_native (P : SitePlan) (s a : ℕ)
    [Decidable (∀ e ∈ (P.layout s).links \ P.active s, P.denom e (P.tag s a) * P.dat e.ys a ≡
      (P.dat e.xs a)^2 [MOD P.prime e.bits])] : normalized P s a =
    (if ∀ e ∈ (P.layout s).links \ P.active s, P.denom e (P.tag s a) * P.dat e.ys a ≡
      (P.dat e.xs a)^2 [MOD P.prime e.bits] then (1:ℝ) else 0) *
      ∏ e ∈ (P.layout s).links \ P.active s, (P.prime e.bits : ℝ) :=
  normalized_eq_indicator P s a Iff.rfl

abbrev I (L : Layout) := L.links ⊕ L.links

def slot {L : Layout} : I L → Slot := Sum.elim (fun e ↦ e.val.xs) (fun e ↦ e.val.ys)

theorem slot_mem {L : Layout} (i : I L) : slot i ∈ L.slots := by
  rcases i with e | e
  · exact mem_union_left _ (mem_image_of_mem _ e.property)
  · exact mem_union_right _ (mem_image_of_mem _ e.property)

theorem exists_slot {L : Layout} {u : Slot} (h : u ∈ L.slots) : ∃ i : I L, slot i = u := by
  rcases mem_union.mp h with hx | hy
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hx; exact ⟨.inl ⟨e,he⟩,rfl⟩
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hy; exact ⟨.inr ⟨e,he⟩,rfl⟩

private theorem placement {L : Layout} (h : L.Regular) : E66BitCylinder.Placed (2*L.half) (@slot L) := by
  let emb : I L → Index L.links ∅ := Sum.map id Sum.inl
  have he (i : I L) : window (emb i) = slot i := by cases i <;> rfl
  have hi : Function.Injective emb := Sum.map_injective.mpr ⟨Function.injective_id,Sum.inl_injective⟩
  have hp := placed_of_regular (C := L.links) (R := ∅) h (fun _ hi ↦ hi) (empty_subset _) (le_refl _)
  exact ⟨fun i ↦ (he i) ▸ hp.fits (emb i), fun i j hij ↦ by
    simpa only [he] using hp.apart (emb i) (emb j) (hi.ne hij)⟩

/-- Literal coverage by the coarse layout. `bottom` refers to one *physical* slot,
which may itself be the slot on which a repeat or pad is prescribed. -/
structure Geometry (P : SitePlan) (L : Layout) (s t M : ℕ) : Prop where
  regular : L.Regular
  left : inactive P s ⊆ L.links
  right : inactive P t ⊆ L.links
  pos : 0 < M
  leftDvd : P.tagMod s ∣ M
  rightDvd : P.tagMod t ∣ M
  bottom : ∃ u ∈ L.slots, u.start = 0 ∧ M ∣ P.guard u.bits ∧ M ∣ u.radix
  wide : ∀ u ∈ L.slots, P.guard u.bits * P.prime u.bits ≤ u.radix

variable {P : SitePlan} {L : Layout} {s t M n : ℕ}

theorem Geometry.swap (g : Geometry P L s t M) : Geometry P L t s M :=
  ⟨g.regular,g.right,g.left,g.pos,g.rightDvd,g.leftDvd,g.bottom,g.wide⟩

abbrev ltag (P : SitePlan) (s z : ℕ) := z % P.tagMod s
abbrev rtag (P : SitePlan) (t M n z : ℕ) := E66Slot.reflectDigit M n z % P.tagMod t

theorem Geometry.tags (g : Geometry P L s t M) {a b : ℕ} (hn : a+b=n) :
    P.tag s a = ltag P s (a%M) ∧ P.tag t b = rtag P t M n (a%M) := by
  refine ⟨(Nat.mod_mod_of_dvd _ g.leftDvd).symm,?_⟩
  change b % P.tagMod t = _
  rw [← Nat.mod_mod_of_dvd b g.rightDvd]; exact congrArg (· % P.tagMod t) (E66Slot.partner_pad g.pos hn)

/-- Precisely the slope tests needed in the four modes. The sum is used only
on doubly tested links, and only the reduced and reflected tags are used. -/
structure AtTags (P : SitePlan) (s t i j : ℕ) : Prop where
  left : ∀ e ∈ inactive P s, slope P e i ≠ 0
  right : ∀ e ∈ inactive P t, slope P e j ≠ 0
  sum : ∀ e ∈ inactive P s, e ∈ inactive P t → slope P e i + slope P e j ≠ 0

def Units (P : SitePlan) (s t M n : ℕ) : Prop :=
  ∀ z < M, AtTags P s t (ltag P s z) (rtag P t M n z)

theorem Units.swap (h : Units P s t M n) (hp : 0 < M) : Units P t s M n := by
  intro z hz
  have hu := h _ (E66Slot.reflectDigit_lt hp n z)
  have hr := E66Slot.reflectDigit_add hp n z
  rw [Nat.add_comm] at hr
  have he := ((E66Slot.mod_eq_reflectDigit_iff hp).mpr hr).symm.trans (Nat.mod_eq_of_lt hz)
  unfold rtag ltag at *; rw [he] at hu
  exact ⟨hu.right,hu.left,fun e hs ht ↦ (add_comm ..).trans_ne (hu.sum e ht hs)⟩

abbrev F (P : SitePlan) (e : Link) := ZMod (P.prime e.bits)

private def graph (P : SitePlan) (e : Link) (i : ℕ) (x : F P e) := (x, x^2 / slope P e i)

/-- Menu of possible first pairs of native **field** digits, at one coarse link. -/
def menu (P : SitePlan) (e : Link) (s t i j n : ℕ) : Finset (F P e × F P e) :=
  if e ∈ inactive P s then
    if e ∈ inactive P t then
      (univ : Finset (Pose × Pose)).biUnion fun q ↦ (row P e i j n q.1 q.2).image (graph P e i)
    else univ.image (graph P e i)
  else if e ∈ inactive P t then
    (univ : Finset (Pose × Pose)).biUnion fun q ↦ univ.image fun x : F P e ↦
      (targetX P e n q.1 - x, targetY P e n q.2 - x^2 / slope P e j)
  else univ

/-- Price of this physical link on just this endpoint. -/
abbrev linkPrice (P : SitePlan) (s : ℕ) (e : Link) := if e ∈ inactive P s then P.prime e.bits else 1

/-- Before normalization: both `32`, left-only `p`, right-only `16*p`, neither `p²`. -/
def dataCap (P : SitePlan) (e : Link) (s t : ℕ) : ℕ :=
  if e ∈ inactive P s then (if e ∈ inactive P t then 32 else P.prime e.bits)
  else if e ∈ inactive P t then 16 * P.prime e.bits else P.prime e.bits ^ 2

theorem card_menu_le (e : Link) (i j : ℕ) (h : AtTags P s t i j) :
    (menu P e s t i j n).card ≤ dataCap P e s t := by
  have hq : (univ : Finset (Pose × Pose)).card = 16 := by decide
  by_cases hs : e ∈ inactive P s <;> by_cases ht : e ∈ inactive P t
  · simp only [menu,dataCap,if_pos hs,if_pos ht]
    exact (card_biUnion_le_card_mul _ _ 2 (fun q _ ↦
      card_image_le.trans (card_row_le_two P e i j n q.1 q.2 (h.left e hs) (h.right e ht) (h.sum e hs ht)))).trans_eq (by decide)
  · simp only [menu,dataCap,if_pos hs,if_neg ht]
    exact card_image_le.trans_eq (by simp [ZMod.card])
  · simp only [menu,dataCap,if_neg hs,if_pos ht]
    exact (card_biUnion_le_card_mul _ _ (P.prime e.bits) (fun _ _ ↦ card_image_le.trans_eq (by simp [ZMod.card]))).trans_eq (by rw [hq])
  · simp only [menu,dataCap,if_neg hs,if_neg ht,card_univ,Fintype.card_prod,ZMod.card,pow_two,le_refl]

theorem card_menu_price (e : Link) (i j : ℕ) (h : AtTags P s t i j) :
    (menu P e s t i j n).card * linkPrice P s e * linkPrice P t e ≤ 32 * P.prime e.bits ^ 2 := by
  calc
    _ ≤ dataCap P e s t * linkPrice P s e * linkPrice P t e := by gcongr; exact card_menu_le e i j h
    _ ≤ _ := by
      by_cases hs : e ∈ inactive P s <;> by_cases ht : e ∈ inactive P t <;>
        simp [dataCap,linkPrice,hs,ht,pow_two,mul_assoc] <;> omega

theorem actual_mem_menu {a b i j : ℕ} (hn : a+b=n) (e : Link) (h : AtTags P s t i j)
    (hl : ∀ e ∈ inactive P s, Flat P e i a) (hr : ∀ e ∈ inactive P t, Flat P e j b) :
    (actualX P e a,actualY P e a) ∈ menu P e s t i j n := by
  let q := (pose P e.xs a b, pose P e.ys a b)
  have hx : actualX P e a + actualX P e b = targetX P e n q.1 := actual_add P e.xs hn
  have hy : actualY P e a + actualY P e b = targetY P e n q.2 := actual_add P e.ys hn
  by_cases hs : e ∈ inactive P s
  · have ha := (hl e hs).y_eq (h.left e hs)
    have heq : graph P e i (actualX P e a) = (actualX P e a, actualY P e a) := Prod.ext rfl ha.symm
    by_cases ht : e ∈ inactive P t
    · simp only [menu,if_pos hs,if_pos ht]; apply mem_biUnion.mpr ⟨q,mem_univ _,?_⟩
      apply mem_image.mpr ⟨_,?_,heq⟩
      rw [E66Parabola.mem_fiber,←hx,add_sub_cancel_left,←ha,←(hr e ht).y_eq (h.right e ht)]; exact hy
    · simp only [menu,if_pos hs,if_neg ht]; exact mem_image.mpr ⟨_,mem_univ _,heq⟩
  · by_cases ht : e ∈ inactive P t
    · simp only [menu,if_neg hs,if_pos ht]; apply mem_biUnion.mpr ⟨q,mem_univ _,?_⟩
      exact mem_image.mpr ⟨actualX P e b,mem_univ _,Prod.ext (sub_eq_of_eq_add hx.symm)
        (by rw [←(hr e ht).y_eq (h.right e ht)]; exact sub_eq_of_eq_add hy.symm)⟩
    · simp [menu,hs,ht]

private theorem prod_linkPrice (g : inactive P s ⊆ L.links) : (∏ e : L.links, (linkPrice P s e.val : ℝ)) = price P s := by
  classical
  rw [← prod_subtype L.links (fun _ ↦ Iff.rfl) (fun e ↦ (linkPrice P s e : ℝ))]
  simp only [linkPrice,Nat.cast_ite,Nat.cast_one,prod_ite_mem,inter_eq_right.mpr g,price]

/-- Multiply through by the **actual** two prices. Code equality recovers pads,
repeats and a legal field pair at every coarse link, hence every coarse bit.
The only macro fixed here is the first site's physical coarse quotient. -/
theorem card_cell (g : Geometry P L s t M) (hu : Units P s t M n) {E : Finset (ℕ × ℕ)} {J z : ℕ}
    (hz : z < M) (U V : I L → Finset ℕ)
    (total : ∀ x ∈ E, x.1+x.2=n) (block : ∀ x ∈ E, x.1/L.period=J)
    (tag : ∀ x ∈ E, x.1%M=z) (pass : ∀ x ∈ E, Pass P s x.1 ∧ Pass P t x.2)
    (wraps : ∀ x ∈ E, ∀ i, P.pad (slot i) x.1 ∈ U i ∧ P.rep (slot i) x.1 ∈ V i) :
    (E.card : ℝ) * (price P s * price P t) ≤ L.period * 32^L.links.card *
      ∏ i, ((P.prime (slot i).bits : ℝ) * (U i).card * (V i).card / (slot i).radix) := by
  classical
  let A (e : L.links) := menu P e.val s t (ltag P s z) (rtag P t M n z) n
  let B := ((i : I L) → ↥(U i) × ↥(V i)) × ((e : L.links) → ↥(A e))
  have legal (x : E) (e : L.links) : (actualX P e.val x.val.1,actualY P e.val x.val.1) ∈ A e := by
    have ht := g.tags (total _ x.property); rw [tag _ x.property] at ht
    exact actual_mem_menu (total _ x.property) e.val (hu z hz) (ht.1 ▸ (pass _ x.property).1) (ht.2 ▸ (pass _ x.property).2)
  let enc : E → B := fun x ↦ (fun i ↦ (⟨_,(wraps _ x.property i).1⟩,⟨_,(wraps _ x.property i).2⟩),
    fun e ↦ ⟨_,legal x e⟩)
  have h := E66BitCylinder.card_code (placement g.regular) E enc total block (by
    intro x y eq i
    have hw : wrap P (slot i) x.val.1 = wrap P (slot i) y.val.1 :=
      congrArg (fun c : B ↦ ((c.1 i).1.val,(c.1 i).2.val)) eq
    rw [←packActual_actual P _ x.val.1,←packActual_actual P _ y.val.1,hw]
    congr 1
    cases i with
    | inl e => exact congrArg (fun c : B ↦ (c.2 e).val.1) eq
    | inr e => exact congrArg (fun c : B ↦ (c.2 e).val.2) eq)
  simp only [B,Fintype.card_prod,Fintype.card_pi,Fintype.card_coe] at h
  have h' : (E.card : ℝ) * (∏ i : I L, ((slot i).radix : ℝ)) ≤
      (∏ i, ((U i).card : ℝ) * (V i).card) * (∏ e, ((A e).card : ℝ)) * L.period := by exact_mod_cast h
  have hp : (∏ e, ((A e).card : ℝ)) * (price P s * price P t) ≤ (32:ℝ)^L.links.card * ∏ i : I L, (P.prime (slot i).bits : ℝ) := by
    have local' (e : L.links) := card_menu_price (n := n) e.val _ _ (hu z hz)
    have hprod := prod_le_prod (s := (univ : Finset L.links)) (fun _ _ ↦ Nat.zero_le _) (fun e _ ↦ local' e)
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,prod_pow] at hprod
    rw [←prod_linkPrice g.left,←prod_linkPrice g.right,←mul_assoc,Fintype.prod_sum_type]
    simp only [slot,Sum.elim_inl,Sum.elim_inr,Link.xs,Link.ys,←pow_two]
    exact_mod_cast hprod
  have hW : 0 < ∏ i : I L, ((slot i).radix : ℝ) := prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Slot.radix_pos _)
  rw [prod_div_distrib,←mul_div_assoc,le_div_iff₀ hW,prod_mul_distrib,prod_mul_distrib]
  calc
    _ = ((E.card : ℝ) * (∏ i : I L, ((slot i).radix : ℝ))) * (price P s * price P t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (by unfold price; positivity)
    _ = (∏ i, ((U i).card : ℝ) * (V i).card) * L.period * ((∏ e, ((A e).card : ℝ)) * (price P s * price P t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [prod_mul_distrib]; ring

end E66MixedBad
