import FormalConjecturesUtil

/-! Finite-seed reconstruction from annular incidence windows. The input counts
    are deterministic; neither compactness nor stationarity is an assumption of
    the combinatorial lemmas. -/
namespace Erdos101.Seed

variable {L E : Type*}

/-- The indicated event is recoverable as the meet of two distinct known lines. -/
def ByMeet (I : L → E → Prop) (known : L → Prop) (e : E) : Prop :=
  ∃ a b : L, known a ∧ known b ∧ a ≠ b ∧ I a e ∧ I b e

/-- A family of known lines is closed under joining two distinct known meets. -/
def JoinClosed (I : L → E → Prop) (known : L → Prop) : Prop :=
  ∀ ⦃l : L⦄ ⦃e f : E⦄, e ≠ f → I l e → I l f →
    ByMeet I known e → ByMeet I known f → known l

/-- Distinct lines can co-occur at at most one marked event. -/
def PairLinear (I : L → E → Prop) : Prop :=
  ∀ ⦃l l' : L⦄ ⦃e f : E⦄, l ≠ l' → I l e → I l' e → I l f → I l' f → e=f

/-- Given this old catalog, a missing other line can spoil at most one event
    on the candidate. If two marks remain, they determine the candidate. -/
theorem join_of_spare [DecidableEq L] [DecidableEq E]
    {I : L → E → Prop} (hpair : PairLinear I) {known : L → Prop}
    [DecidablePred known] (hcl : JoinClosed I known)
    (A : Finset L) (l : L) (M : Finset E)
    (hcard : (A.filter (fun a => ¬ known a)).card + 2 ≤ M.card)
    (hon : ∀ e ∈ M, I l e)
    (hold : ∀ e ∈ M, ∃ a ∈ A, ∃ b ∈ A, a ≠ l ∧ b ≠ l ∧ a ≠ b ∧ I a e ∧ I b e) :
    known l := by
  classical
  let U := A.filter (fun a => ¬ known a)
  let G := M.filter (ByMeet I known)
  let B := M \ G
  have hb {e} (he : e ∈ B) : ∃ a ∈ U, a ≠ l ∧ I a e := by
    obtain ⟨heM, heG⟩ := Finset.mem_sdiff.mp he
    obtain ⟨a,ha,b,hb,hAl,hBl,hab,hae,hbe⟩ := hold e heM
    by_cases h : known a
    · by_cases h' : known b
      · exact False.elim <| heG (Finset.mem_filter.mpr ⟨heM, a,b,h,h',hab,hae,hbe⟩)
      · exact ⟨b,Finset.mem_filter.mpr ⟨hb,h'⟩,hBl,hbe⟩
    · exact ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,hAl,hae⟩
  have hBU : B.card ≤ U.card := by
    let pick := fun e : E => if he : e ∈ B then (hb he).choose else l
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro e he
      simpa [pick,show e ∈ B from he] using (hb he).choose_spec.1
    · intro e he f hf eq
      have eq' : (hb he).choose = (hb hf).choose := by simpa [pick,show e ∈ B from he,show f ∈ B from hf] using eq
      exact hpair (hb he).choose_spec.2.1 (hb he).choose_spec.2.2
        (hon e (Finset.mem_sdiff.mp he).1)
        (eq'.symm ▸ (hb hf).choose_spec.2.2) (hon f (Finset.mem_sdiff.mp hf).1)
  have hpart : B.card = M.card-G.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hG : 1 < G.card := by change U.card + 2 ≤ M.card at hcard; omega
  obtain ⟨e,he,f,hf,hef⟩ := Finset.one_lt_card.mp hG
  obtain ⟨heM,he'⟩ := Finset.mem_filter.mp he
  obtain ⟨hfM,hf'⟩ := Finset.mem_filter.mp hf
  exact hcl hef (hon e heM) (hon f hfM) he' hf'

/-- Annular telescope of incidence catalogs. `exception j` refers to new lines
    in the `j`-to-`j+1` step. Number thresholds need no monotonicity. -/
structure Telescope (I : L → E → Prop) where
  catalog : ℕ → Finset L
  exception : ℕ → Finset L
  budget : ℕ → ℕ
  window : ℕ → L → Finset E
  small (j) : (exception j).card ≤ budget (j+1)
  rich (j l) : l ∈ catalog (j+1) → l ∉ exception j → budget j + 2 ≤ (window j l).card
  on_line (j l) : ∀ e ∈ window j l, I l e
  old_pair (j l) : ∀ e ∈ window j l, ∃ a ∈ catalog j, ∃ b ∈ catalog j,
    a ≠ l ∧ b ≠ l ∧ a ≠ b ∧ I a e ∧ I b e
  covers (l) : ∃ j, l ∈ catalog (j+1) ∧ l ∉ exception j

/-- Every closed property known for the finite first catalog holds on the
    entire (possibly infinite) system. The bad list may change at each step. -/
theorem Telescope.propagate {I : L → E → Prop} (T : Telescope I) (hpair : PairLinear I)
    {known : L → Prop} (hcl : JoinClosed I known) (h0 : ∀ l ∈ T.catalog 0, known l) :
    ∀ l, known l := by
  classical
  have step {j : ℕ} (hb : ((T.catalog j).filter (fun a => ¬ known a)).card ≤ T.budget j)
      {l : L} (hl : l ∈ T.catalog (j+1)) (hg : l ∉ T.exception j) : known l :=
    join_of_spare hpair hcl _ _ _ ((Nat.add_le_add_right hb 2).trans (T.rich j l hl hg))
      (T.on_line j l) (T.old_pair j l)
  have bound (j) : ((T.catalog j).filter (fun a => ¬ known a)).card ≤ T.budget j := by
    induction j with
    | zero =>
      have h : (T.catalog 0).filter (fun a => ¬ known a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        obtain ⟨hl,hnot⟩ := Finset.mem_filter.mp hl
        exact hnot (h0 l hl)
      simp [h]
    | succ j ih =>
      refine (Finset.card_le_card (s := (T.catalog (j+1)).filter (fun a => ¬ known a))
        (t := T.exception j) ?_).trans (T.small j)
      intro l h
      by_contra hn
      exact (Finset.mem_filter.mp h).2 (step ih (Finset.mem_filter.mp h).1 hn)
  intro l
  obtain ⟨j,hl,he⟩ := T.covers l
  exact step (bound j) hl he

/-- Nonvertical line and marked node coordinates of an incidence realization
    over an arbitrary field. Injectivity is required only of the two coordinate
    vectors, not of slopes or of abscissae separately. -/
structure Chart (I : L → E → Prop) (K : Type*) [Field K] where
  slope : L → K
  offset : L → K
  time : E → K
  height : E → K
  fitted : ∀ ⦃l e⦄, I l e → height e = slope l * time e + offset l
  lines_distinct : ∀ ⦃l k⦄, slope l = slope k → offset l = offset k → l = k
  nodes_distinct : ∀ ⦃e f⦄, time e = time f → height e = height f → e = f

namespace Chart
variable {I : L → E → Prop} {K : Type*} [Field K] (C : Chart I K)

lemma slopes_apart {l k : L} {e : E} (h : l ≠ k) (he : I l e) (hf : I k e) : C.slope l ≠ C.slope k := by
  intro hab
  apply h (C.lines_distinct hab ?_)
  apply add_left_cancel (a := C.slope k * C.time e)
  rw [← hab,← C.fitted he, hab, ← C.fitted hf]

lemma meet_formula {l k : L} {e : E} (h : l ≠ k) (he : I l e) (hf : I k e) :
    C.time e = (C.offset k - C.offset l)/(C.slope l - C.slope k) := by
  apply (eq_div_iff (sub_ne_zero.mpr (C.slopes_apart h he hf))).mpr
  linear_combination C.fitted hf - C.fitted he

lemma times_apart {l : L} {e f : E} (h : e ≠ f) (he : I l e) (hf : I l f) : C.time e ≠ C.time f := by
  intro ht
  exact h (C.nodes_distinct ht (by rw [C.fitted he,C.fitted hf,ht]))

lemma join_formula {l : L} {e f : E} (h : e ≠ f) (he : I l e) (hf : I l f) :
    C.slope l = (C.height e-C.height f)/(C.time e-C.time f) ∧
    C.offset l = C.height e - C.slope l*C.time e := by
  constructor
  · apply (eq_div_iff (sub_ne_zero.mpr (C.times_apart h he hf))).mpr
    linear_combination C.fitted hf - C.fitted he
  · rw [C.fitted he]; ring

 include C in
lemma pairLinear : PairLinear I := by
  intro l k e f h hle hke hlf hkf
  apply C.nodes_distinct
  · rw [C.meet_formula h hle hke,C.meet_formula h hlf hkf]
  · rw [C.fitted hle,C.fitted hlf,C.meet_formula h hle hke,C.meet_formula h hlf hkf]

def Over (S : Subfield K) (l : L) := C.slope l ∈ S ∧ C.offset l ∈ S

lemma meet_mem {S : Subfield K} {e : E} (h : ByMeet I (C.Over S) e) : C.time e ∈ S ∧ C.height e ∈ S := by
  obtain ⟨l,k,hl,hk,hd,hle,hke⟩ := h
  have ht : C.time e ∈ S := by
    rw [C.meet_formula hd hle hke]
    exact S.div_mem (S.sub_mem hk.2 hl.2) (S.sub_mem hl.1 hk.1)
  exact ⟨ht, (C.fitted hle).symm ▸ S.add_mem (S.mul_mem hl.1 ht) hl.2⟩

lemma joinClosed (S : Subfield K) : JoinClosed I (C.Over S) := by
  intro l e f hd he hf hM hN
  obtain ⟨hse,hbe⟩ := C.meet_mem hM
  obtain ⟨hsf,hbf⟩ := C.meet_mem hN
  obtain ⟨ha,hb⟩ := C.join_formula hd he hf
  have hs : C.slope l ∈ S := ha ▸ S.div_mem (S.sub_mem hbe hbf) (S.sub_mem hse hsf)
  exact ⟨hs, hb ▸ S.sub_mem hbe (S.mul_mem hs hse)⟩

/-- The field of all line coefficients is generated by slopes and offsets from
    the finite first catalog. -/
theorem seed_field (T : Telescope I) :
    ∃ A : Finset K, (∀ z ∈ A, ∃ l ∈ T.catalog 0, z = C.slope l ∨ z = C.offset l) ∧
      ∀ l, C.Over (Subfield.closure (A : Set K)) l := by
  classical
  let A := (T.catalog 0).image C.slope ∪ (T.catalog 0).image C.offset
  refine ⟨A,?_, T.propagate C.pairLinear (C.joinClosed _) ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨l,hl,Or.inl rfl⟩
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨l,hl,Or.inr rfl⟩
  · intro l hl
    exact ⟨Subfield.subset_closure (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl)),
      Subfield.subset_closure (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl))⟩

/-- Full infinitesimal motions of the line labels, allowing an arbitrary
    common velocity for every marked concurrence point. -/
def motions : Submodule K (L → K × K) where
  carrier := {j | ∀ e, ∃ x y : K, ∀ l, I l e →
      y = (j l).1 * C.time e + C.slope l * x + (j l).2 }
  zero_mem' := by intro e; exact ⟨0,0,fun l _ => by simp⟩
  add_mem' {j k} hj hk := by
    intro e
    obtain ⟨x,y,h⟩ := hj e
    obtain ⟨x',y',h'⟩ := hk e
    refine ⟨x+x',y+y',fun l hl => ?_⟩
    change y+y' = ((j l).1+(k l).1)*_ + _*(x+x') + ((j l).2+(k l).2)
    rw [h l hl,h' l hl]; ring
  smul_mem' c {j} hj := by
    intro e
    obtain ⟨x,y,h⟩ := hj e
    refine ⟨c*x,c*y,fun l hl => ?_⟩
    change c*y = (c*(j l).1)*_ + _*(c*x)+ (c*(j l).2)
    rw [h l hl]; ring

lemma zero_motion_closed {j : L → K × K} (hj : j ∈ C.motions) :
    JoinClosed I (fun l => j l = 0) := by
  intro l e f hef he hf hm hn
  have fix (g : E) (h : ByMeet I (fun l => j l = 0) g) :
      ∀ m, I m g → (j m).1 * C.time g + (j m).2 = 0 := by
    obtain ⟨a,b,ha,hb,hab,hag,hbg⟩ := h
    obtain ⟨x,y,hy⟩ := hj g
    have hy₁ := hy a hag
    have hy₂ := hy b hbg
    simp only [ha,hb,Prod.fst_zero, Prod.snd_zero, zero_mul, zero_add, add_zero] at hy₁ hy₂
    have hx : x = 0 := (mul_eq_zero.mp (show (C.slope a - C.slope b)*x = 0 by
      linear_combination hy₂ - hy₁)).resolve_left (sub_ne_zero.mpr (C.slopes_apart hab hag hbg))
    have hy₀ : y = 0 := by simpa [hx] using hy₁
    intro m hg
    simpa [hx,hy₀] using (hy m hg).symm
  have heq := fix e hm l he
  have hfq := fix f hn l hf
  have h₁ : (j l).1 = 0 := (mul_eq_zero.mp (show (j l).1*(C.time e-C.time f)=0 by
    linear_combination heq - hfq)).resolve_right (sub_ne_zero.mpr (C.times_apart hef he hf))
  exact Prod.ext h₁ (by simpa [h₁] using heq)

/-- Restriction of motions to the finite initial seed. -/
def restrictMotion (T : Telescope I) : C.motions →ₗ[K] (T.catalog 0 → K × K) :=
  (LinearMap.funLeft K (K × K) ((↑) : T.catalog 0 → L)).domRestrict C.motions

theorem restrictMotion_injective (T : Telescope I) : Function.Injective (C.restrictMotion T) := by
  apply (LinearMap.ker_eq_bot).mp <| le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  funext l
  change x.val l = 0
  apply T.propagate C.pairLinear (C.zero_motion_closed x.property) _ l
  intro m hm
  exact congrFun (LinearMap.mem_ker.mp hx) ⟨m,hm⟩

theorem finite_motions (T : Telescope I) : Module.Finite K C.motions :=
  Module.Finite.of_injective (C.restrictMotion T) (C.restrictMotion_injective T)

theorem finrank_motions_le (T : Telescope I) : Module.finrank K C.motions ≤ (T.catalog 0).card * 2 := by
  convert LinearMap.finrank_le_finrank_of_injective (C.restrictMotion_injective T) using 1
  simp [Module.finrank_pi_fintype,Module.finrank_prod]

end Chart
end Erdos101.Seed
