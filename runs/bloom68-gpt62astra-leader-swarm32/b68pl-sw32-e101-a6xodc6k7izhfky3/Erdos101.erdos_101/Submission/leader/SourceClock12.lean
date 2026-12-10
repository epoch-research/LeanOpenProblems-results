import Submission.ShearedWeb12
import Submission.RankRows12

/-! Missing/long link accounting for the true finite rank code. One crossing
of the relative order with a test site can be charged only once per row. -/
namespace Erdos101.ShearedWeb12.Web
open Erdos101.RankRows12 Finset
variable (W : Web)

noncomputable def src : Source (Fin 4) P P := by
  classical
  exact {
    events := W.M
    row i e := if h : e ∈ W.M then W.label i ⟨e,h⟩ else (0,0)
    time i e := time i ((rnk (W.part 0) e : ℤ), (rnk (W.part 2) e : ℤ))
    time_inj := by
      intro i e he f hf hr ht
      simp [he,hf] at hr
      exact congrArg Subtype.val (W.clock_inj i ⟨e,he⟩ ⟨f,hf⟩ hr ht)
    pair_inj := by
      intro i j hij e he f hf hi hj
      simp [he,hf] at hi hj
      exact congrArg Subtype.val (W.label_pair i j hij ⟨e,he⟩ ⟨f,hf⟩ hi hj) }

lemma src_row (i : Fin 4) (e : W.M) : W.src.row i e = W.label i e := by simp [src,e.prop]
lemma src_time (i : Fin 4) (e : W.M) : W.src.time i e = time i (W.pos e) := rfl

private theorem eq_when {p e f : P} (he : On e p) (hf : On f p) (h : e.1=f.1) : e=f := by
  apply Prod.ext h; dsimp [On] at he hf; rw [h] at he; linarith

theorem time_le {i : Fin 4} {e f : W.M} (h : W.label i e = W.label i f) :
    time i (W.pos e) ≤ time i (W.pos f) ↔ e.val.1 ≤ f.val.1 := by
  constructor
  · exact fun ht => le_of_not_gt (fun hm => ht.not_gt (W.clock_lt i f e h.symm hm))
  · intro ht
    rcases ht.lt_or_eq with hs|hs
    · exact (W.clock_lt i e f h hs).le
    · have hh : e=f := Subtype.ext (eq_when (W.label_on i e) (h ▸ W.label_on i f) hs)
      exact hh ▸ le_rfl

theorem time_lt {i : Fin 4} {e f : W.M} (h : W.label i e = W.label i f) :
    time i (W.pos e) < time i (W.pos f) ↔ e.val.1 < f.val.1 := by
  simpa only [← not_le] using not_congr (W.time_le h.symm)

def Immediate (i : Fin 4) (e f : W.M) : Prop := W.label i e=W.label i f ∧ e.val.1<f.val.1 ∧
  ∀ g : W.M, W.label i e=W.label i g → e.val.1<g.val.1 → f.val.1≤g.val.1

theorem src_step (i : Fin 4) (e f : W.M) : W.src.Step i e f ↔ W.Immediate i e f := by
  simp only [Source.Step,src_row,src_time,Immediate]
  constructor
  · intro ⟨hr,ht,h⟩
    refine ⟨hr,(W.time_lt hr).mp ht,?_⟩
    intro g hsg htg
    apply (W.time_le (hr.symm.trans hsg)).mp
    exact h g g.prop (by simpa [W.src_row i g] using hsg) ((W.time_lt hsg).mpr htg)
  · rintro ⟨hr,hm,h⟩
    refine ⟨hr,(W.time_lt hr).mpr hm,?_⟩
    intro g hg hsg htg
    let g' : W.M := ⟨g,hg⟩
    have hs : W.label i e = W.label i g' := hsg.trans (W.src_row i g')
    exact (W.time_le (hr.symm.trans hs)).mpr (h g' hs ((W.time_lt hs).mp htg))

noncomputable def links (i : Fin 4) : Finset (W.M × W.M) := by classical exact univ.filter fun r => W.Immediate i r.1 r.2

def Below (e q : P) := q.2 ≤ e.1*q.1+e.2
noncomputable instance (e q : P) : Decidable (Below e q) := Classical.propDecidable _

private lemma rank_dist (A : Finset P) (e f : P) :
    ((rnk A e:ℤ)- (rnk A f:ℤ)).natAbs ≤ ∑ q ∈ A, if ¬(Below e q ↔ Below f q) then 1 else 0 := by
  classical
  let b (s q : P) : ℤ := if Below s q then 1 else 0
  have h (s:P) : (rnk A s:ℤ) = ∑ q ∈ A, b s q := (Finset.sum_boole (R:=ℤ) (Below s) A).symm
  rw [h,h,← Finset.sum_sub_distrib]
  refine (Int.natAbs_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro q _
  by_cases he : Below e q <;> by_cases hf : Below f q <;> simp [b,he,hf]

private lemma below_inc {p q e f : P} (he : On e p) (hf : On f p) (hm : e.1 ≤ f.1) (hx : p.1 ≤ q.1) :
    Below e q → Below f q := by
  dsimp [Below,On] at *; intro h
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx)]
private lemma below_dec {p q e f : P} (he : On e p) (hf : On f p) (hm : e.1 ≤ f.1) (hx : q.1 ≤ p.1) :
    Below f q → Below e q := by
  dsimp [Below,On] at *; intro h
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx)]
private lemma at_most_one {a b c d : Prop} (ab : a → b) (bc : b → c) (cd : c→d) (x : ¬(a ↔ b)) (y : ¬(c ↔ d)) : False := by tauto

private theorem ordered_no_double {i : Fin 4} {a b c d : W.M} {q : P} (ab : W.Immediate i a b)
    (cd : W.Immediate i c d) (hr : W.label i a=W.label i c) (hac : a.val.1<c.val.1)
    (u : ¬(Below a q ↔ Below b q)) (v : ¬(Below c q ↔ Below d q)) : False := by
  have bc := ab.2.2 c hr hac
  let p := W.label i a
  have ha : On a p := W.label_on i a
  have hb : On b p := by simpa only [p,ab.1] using W.label_on i b
  have hc : On c p := by simpa only [p,hr] using W.label_on i c
  have hd : On d p := by simpa only [p,hr,cd.1] using W.label_on i d
  rcases le_total p.1 q.1 with h|h
  · exact at_most_one (below_inc ha hb ab.2.1.le h) (below_inc hb hc bc h) (below_inc hc hd cd.2.1.le h) u v
  · exact at_most_one (below_dec hc hd cd.2.1.le h) (below_dec hb hc bc h) (below_dec ha hb ab.2.1.le h)
      (fun hv => v hv.symm) (fun hu => u hu.symm)

/-- Each fixed comparand q changes side on at most one immediate link per
source row of color i, including endpoints at equality. -/
theorem switch_count (i : Fin 4) (q : P) :
    ((W.links i).filter (fun r => ¬(Below r.1 q ↔ Below r.2 q))).card ≤ (W.part i).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun r => W.label i r.1) (by intro _ _; exact W.label_mem _ _)
  rintro ⟨a,b⟩ h ⟨c,d⟩ h' hr
  change W.label i a = W.label i c at hr
  obtain ⟨v,ab⟩ := Finset.mem_filter.mp h
  obtain ⟨v',cd⟩ := Finset.mem_filter.mp h'
  have f : W.Immediate i a b := (Finset.mem_filter.mp v).2
  have g : W.Immediate i c d := (Finset.mem_filter.mp v').2
  rcases lt_trichotomy a.val.1 c.val.1 with h|h|h
  · exact False.elim (W.ordered_no_double f g hr h ab cd)
  · have e : a=c := Subtype.ext (eq_when (W.label_on i a) (hr ▸ W.label_on i c) h)
    subst c
    have eq := (W.src_step i a b).mpr f |>.unique_next b.prop d.prop ((W.src_step i a d).mpr g)
    exact Prod.ext rfl (Subtype.ext eq)
  · exact False.elim (W.ordered_no_double g f hr.symm h cd ab)

/-- Total rank variation along all actual immediate links of one slot. -/
theorem rank_budget (i : Fin 4) (A : Finset P) :
    (∑ r ∈ W.links i, ((rnk A r.1:ℤ)-(rnk A r.2:ℤ)).natAbs) ≤ A.card*(W.part i).card := by
  classical
  calc
    _ ≤ ∑ r ∈ W.links i, ∑ q ∈ A, if ¬(Below r.1 q ↔ Below r.2 q) then 1 else 0 :=
      Finset.sum_le_sum (fun r _ => rank_dist A r.1 r.2)
    _ = ∑ q ∈ A, ((W.links i).filter (fun r => ¬(Below r.1 q ↔ Below r.2 q))).card := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
    _ ≤ ∑ _q ∈ A, (W.part i).card := Finset.sum_le_sum (fun q _ => W.switch_count i q)
    _ = _ := by simp

def disp (z w : ℤ×ℤ) := (z.1-w.1).natAbs + (z.2-w.2).natAbs

theorem length_budget (i : Fin 4) :
    (∑ r ∈ W.links i, disp (W.pos r.1) (W.pos r.2)) ≤ 2*W.S.card^2 := by
  change (∑ r ∈ W.links i, (((rnk (W.part 0) r.1:ℤ)-(rnk (W.part 0) r.2:ℤ)).natAbs+
    ((rnk (W.part 2) r.1:ℤ)-(rnk (W.part 2) r.2:ℤ)).natAbs)) ≤ _
  have h (j) := Nat.mul_le_mul (Finset.card_le_card (W.sub j)) (Finset.card_le_card (W.sub i))
  rw [Finset.sum_add_distrib]
  have := add_le_add ((W.rank_budget i (W.part 0)).trans (h 0)) ((W.rank_budget i (W.part 2)).trans (h 2))
  simpa [two_mul,pow_two] using this

private theorem between (i : Fin 4) {e f : W.M} (hr : W.label i e = W.label i f) (hm : e.val.1 < f.val.1) :
    (∃ g, W.Immediate i e g) ∧ ∃ g, W.Immediate i g f := by
  classical
  let U := univ.filter (fun g : W.M => W.label i e = W.label i g ∧ e.val.1 < g.val.1)
  let V := univ.filter (fun g : W.M => W.label i f = W.label i g ∧ g.val.1 < f.val.1)
  have nu : U.Nonempty := ⟨f,mem_filter.mpr ⟨mem_univ _,hr,hm⟩⟩
  have nv : V.Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,hr.symm,hm⟩⟩
  obtain ⟨u,hu,hmin⟩ := U.exists_min_image (fun g => g.val.1) nu
  obtain ⟨v,hv,hmax⟩ := V.exists_max_image (fun g => g.val.1) nv
  have u0 := (mem_filter.mp hu).2
  have v0 := (mem_filter.mp hv).2
  refine ⟨⟨u,u0.1,u0.2,fun g h hg => hmin g (mem_filter.mpr ⟨mem_univ _,h,hg⟩)⟩,
      ⟨v,v0.1.symm,v0.2,?_⟩⟩
  intro g h hg
  exact le_of_not_gt (fun he => hg.not_ge (hmax g (mem_filter.mpr ⟨mem_univ _,v0.1.trans h,he⟩)))

/-- Endpoint events missing a forward (resp. backward) mark. -/
noncomputable def ends (i : Fin 4) (forward : Bool) : Finset W.M := by
  classical exact univ.filter (fun e => if forward then ¬∃f, W.Immediate i e f else ¬∃f, W.Immediate i f e)

theorem endpoint_bound (i : Fin 4) (forward : Bool) : (W.ends i forward).card ≤ W.S.card := by
  classical
  refine (Finset.card_le_card_of_injOn (t:=W.part i) (W.label i) (by intro x _; exact W.label_mem i x) ?_).trans
    (Finset.card_le_card (W.sub i))
  intro e he f hf h
  rw [ends,Finset.mem_coe,Finset.mem_filter] at he hf
  rcases lt_trichotomy e.val.1 f.val.1 with hh|hh|hh
  · obtain ⟨u,v⟩ := W.between i h hh
    cases forward
    · exact False.elim (hf.2 v)
    · exact False.elim (he.2 u)
  · exact Subtype.ext (eq_when (W.label_on _ e) (h ▸ W.label_on _ f) hh)
  · obtain ⟨u,v⟩ := W.between i h.symm hh
    cases forward
    · exact False.elim (he.2 v)
    · exact False.elim (hf.2 u)

/-- Events lacking a short link in the requested direction. Displacement
in both cases refers to the same underlying *forward* undirected pair. -/
noncomputable def bad (i : Fin 4) (forward : Bool) (K : ℕ) : Finset W.M := by
  classical exact univ.filter fun e => if forward then ¬∃f, W.Immediate i e f ∧ disp (W.pos e) (W.pos f)<K
    else ¬∃f, W.Immediate i f e ∧ disp (W.pos f) (W.pos e)<K

/-- Summable finite-chart estimate for `Codes.weak_decode` target tightness.
Missing links cost `O(n)` event count, and the others have uniformly bounded
mean displacement per area. Applies to BOTH endpoint orientations. -/
theorem bad_bound (i : Fin 4) (forward : Bool) (K : ℕ) :
    K*(W.bad i forward K).card ≤ K*W.S.card+2*W.S.card^2 := by
  classical
  let len (r : W.M × W.M) := disp (W.pos r.1) (W.pos r.2)
  let T := (W.links i).filter (fun r => K ≤ len r)
  let project (r : W.M × W.M) := if forward then r.1 else r.2
  have hsub : W.bad i forward K ⊆ (W.ends i forward ∪ T.image project) := by
    intro e he
    by_cases h : e ∈ W.ends i forward
    · exact mem_union_left _ h
    apply mem_union_right; apply mem_image.mpr
    have bad := (mem_filter.mp he).2
    have hh : ¬(if forward then ¬∃ f, W.Immediate i e f else ¬∃f, W.Immediate i f e) :=
      fun u => h (mem_filter.mpr ⟨mem_univ _,u⟩)
    cases forward
    · simp only [Bool.false_eq_true,if_false,not_not] at hh bad
      obtain ⟨f,hf⟩ := hh
      exact ⟨(f,e),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,le_of_not_gt (fun L => bad ⟨f,hf,L⟩)⟩,rfl⟩
    · simp only [if_true,not_not] at hh bad
      obtain ⟨f,hf⟩ := hh
      exact ⟨(e,f),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,le_of_not_gt (fun L => bad ⟨f,hf,L⟩)⟩,rfl⟩
  have hcnt : (W.bad i forward K).card ≤ W.S.card + T.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (W.endpoint_bound _ _) Finset.card_image_le))
  calc
    _ ≤ K*(W.S.card + T.card) := Nat.mul_le_mul_left K hcnt
    _ = K*W.S.card + K*T.card := Nat.mul_add _ _ _
    _ ≤ _ := Nat.add_le_add_left ((long_count (W.links i) len K).trans (W.length_budget i)) _
end Erdos101.ShearedWeb12.Web
