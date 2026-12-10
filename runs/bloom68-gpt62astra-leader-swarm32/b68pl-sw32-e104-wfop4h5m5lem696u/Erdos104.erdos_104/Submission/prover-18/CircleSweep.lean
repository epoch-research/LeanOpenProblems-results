import FormalConjecturesUtil

/-! A continuous graph model of a finite marked arrangement of real unit circles. -/
namespace Erdos104.CircleSweep
open Finset
abbrev Pt := ℝ × ℝ

def circum (p q : Pt) : Prop := (q.1-p.1)^2 + (q.2-p.2)^2 = 1

noncomputable instance (p q : Pt) : Decidable (circum p q) := inferInstanceAs (Decidable (_+_= (1:ℝ)))

def sgn : Bool → ℝ
| true => 1
| false => -1

/-- Outside its circular portion, the branch is completed by two affine rays. -/
noncomputable def arc (p : Pt) (upper : Bool) (speed u : ℝ) : ℝ :=
  p.2 + sgn upper * Real.sqrt (1 - (u-p.1)^2) + speed * max 0 (|u-p.1|-1)

lemma continuous_arc (p : Pt) (upper : Bool) (speed : ℝ) : Continuous (arc p upper speed) := by
  unfold arc; fun_prop

lemma arc_active {p : Pt} {u : ℝ} (h : |u-p.1| ≤ 1) (upper : Bool) (s : ℝ) :
    arc p upper s u = p.2 + sgn upper * Real.sqrt (1 - (u-p.1)^2) := by
  simp [arc, max_eq_left (sub_nonpos.mpr h)]

lemma arc_active_on {p : Pt} {u : ℝ} (h : |u-p.1| ≤ 1) (upper : Bool) (s : ℝ) :
    circum p (u, arc p upper s u) := by
  rw [arc_active h]
  have hsq : 0 ≤ 1-(u-p.1)^2 := by nlinarith [sq_abs (u-p.1),sq_le_sq' (by linarith [abs_nonneg (u-p.1)]) h]
  have he := Real.sq_sqrt hsq
  cases upper <;> simp [circum,sgn] <;> linarith

lemma circum_active {p q : Pt} (hc : circum p q) : |q.1 - p.1| ≤ 1 := by
  unfold circum at hc
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (q.2-p.2),sq_nonneg (q.1-p.1+1)],
    by nlinarith [sq_nonneg (q.2-p.2),sq_nonneg (q.1-p.1-1)]⟩

lemma circum_has_arc {p q : Pt} (hc : circum p q) (s : Bool → ℝ) :
    ∃ t : Bool, arc p t (s t) q.1 = q.2 := by
  have h := circum_active hc
  have hroot : Real.sqrt (1-(q.1-p.1)^2) = |q.2-p.2| := by
    rw [show 1-(q.1-p.1)^2 = (q.2-p.2)^2 by linarith only [show _+_=_ from hc],Real.sqrt_sq_eq_abs]
  by_cases hq : p.2 ≤ q.2
  · exact ⟨true, by rw [arc_active h, hroot, abs_of_nonneg (sub_nonneg.mpr hq)]; simp [sgn]⟩
  · exact ⟨false, by rw [arc_active h, hroot, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hq))]; simp [sgn]⟩

lemma arc_inactive {p : Pt} {u : ℝ} (h : 1 ≤ |u-p.1|) (upper : Bool) (s : ℝ) :
    arc p upper s u = p.2 + s * (|u-p.1|-1) := by
  have h' : 1-(u-p.1)^2 ≤ 0 := by nlinarith [sq_abs (u-p.1),sq_le_sq' (by linarith [abs_nonneg (u-p.1)]) h]
  simp [arc, max_eq_right (sub_nonneg.mpr h),Real.sqrt_eq_zero_of_nonpos h']

lemma arc_no_false {p q : Pt} {s : ℝ} (hlarge : |(q.2-p.2)/(|q.1-p.1|-1)| < s)
    {t : Bool} (hit : arc p t s q.1 = q.2) : circum p q := by
  by_cases h : |q.1-p.1| ≤ 1
  · change circum p (q.1, q.2)
    rw [← hit]
    exact arc_active_on h t s
  · have h' := lt_of_not_ge h
    rw [arc_inactive h'.le] at hit
    have he : (q.2-p.2)/(|q.1-p.1|-1) = s := (div_eq_iff (ne_of_gt (sub_pos.mpr h'))).mpr (by linarith)
    exact (not_lt_of_ge (le_abs_self s) (he ▸ hlarge)).elim

/-- Slants may be chosen simultaneously for every branch, uniformly separating the linear
ray slopes from mesh-line slopes of magnitude at most two. -/
lemma choose_slants {I Q : Type*} [Fintype I] [Fintype Q] (p : I → Pt) (q : Q → Pt) :
    ∃ s : I → ℝ, Function.Injective s ∧ ∀ i, 2 < s i ∧ ∀ j t, arc (p i) t (s i) (q j).1 = (q j).2 → circum (p i) (q j) := by
  classical
  let bad (i:I) (j:Q) : ℝ := |((q j).2-(p i).2)/(|(q j).1-(p i).1|-1)|
  let M : ℝ := 3 + ∑ i, ∑ j, bad i j
  let f := Fintype.equivFin I
  let s (i:I) : ℝ := M + ((f i).val : ℝ)
  refine ⟨s,?_,?_⟩
  · intro i i' h
    apply f.injective; exact Fin.ext (by exact_mod_cast (add_left_cancel (show M+_ = M+_ from h)))
  · intro i
    have hnn (i) (j) : 0 ≤ bad i j := abs_nonneg _
    have hpos (i) : 0 ≤ ∑ j, bad i j := Finset.sum_nonneg (fun j _=>hnn i j)
    have hi := Finset.single_le_sum (s:=univ) (f:=fun i=>∑ j,bad i j) (fun i _=>hpos i) (mem_univ i)
    have hz : 0 ≤ ((f i).val : ℝ) := by positivity
    refine ⟨by dsimp [s,M]; linarith [hpos i],?_⟩
    intro j t ht
    apply arc_no_false _ ht
    have hj := Finset.single_le_sum (s:=univ) (f:=bad i) (fun j _ => hnn i j) (mem_univ j)
    change bad i j < M + _
    dsimp [M]; linarith

/-- There are at most `k` members of the specified locus. -/
def Few {α : Type*} (k : ℕ) (P : α → Prop) := ∃ S : Finset α, S.card ≤ k ∧ ∀ x, P x → x∈S

namespace Few
variable {α β : Type*} {i j : ℕ} {P Q : α → Prop}
lemma enlarge (h : Few i P) (hj : i ≤ j) : Few j P :=
  let ⟨S,hs,hS⟩ := h; ⟨S,hs.trans hj,hS⟩
lemma restrict (h : Few i P) (h' : ∀ x, Q x → P x) : Few i Q :=
  let ⟨S,hs,hS⟩ := h; ⟨S,hs,fun x hx=>hS x (h' x hx)⟩
lemma union (h : Few i P) (h' : Few j Q) : Few (i+j) (fun x=>P x ∨ Q x) := by
  classical
  obtain ⟨S,hs,hS⟩:=h; obtain ⟨T,ht,hT⟩:=h'
  exact ⟨S∪T,(card_union_le ..).trans (Nat.add_le_add hs ht),fun x e=>Finset.mem_union.mpr <| e.imp (hS _) (hT _)⟩
lemma image (f : α → β) (h : Few i P) : Few i (fun y=>∃x,P x ∧ f x=y) := by
  classical
  obtain ⟨S,hS,hs⟩:=h
  exact ⟨S.image f,card_image_le.trans hS,fun y ⟨x,hx,he⟩=>mem_image.mpr ⟨x,hs x hx,he⟩⟩
lemma of_single (p : α) (hp : ∀ q, P q → q=p) : Few 1 P := by
  classical
  exact ⟨{p},by simp,fun q hq=>Finset.mem_singleton.mpr (hp q hq)⟩
lemma finset_le (h : Few i P) (S : Finset α) (hS : ∀x∈S,P x) : S.card ≤ i :=
  let ⟨T,hT,hh⟩:=h; (Finset.card_le_card (s:=S) (t:=T) fun x hx=>hh x (hS x hx)).trans hT
end Few

private lemma quad_roots (a b c : ℝ) (ha : a ≠ 0) : Few 2 (fun x:ℝ=>a*x^2+b*x+c=0) := by
  classical
  let P : Polynomial ℝ := Polynomial.C a * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hd : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP : P ≠ 0 := fun h => by simp [h] at hd
  refine ⟨P.roots.toFinset, (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P) |>.trans hd.le, ?_⟩
  intro x hx
  exact Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hP).mpr <| by simpa [P,Polynomial.IsRoot] using hx

def affine (l : Pt) (u : ℝ) : ℝ := l.1*u + l.2

def onLine (l q : Pt) : Prop := q.2 = affine l q.1

lemma circle_line_few (p l : Pt) : Few 2 (fun q=> circum p q ∧ onLine l q) := by
  let a := 1+l.1^2
  let b := 2*(l.1*(l.2-p.2)-p.1)
  let c := p.1^2+(l.2-p.2)^2-1
  refine ((quad_roots a b c (by dsimp [a]; positivity)).image (fun u=>(u,affine l u))).restrict ?_
  intro q ⟨hc,hl⟩
  refine ⟨q.1,?_,Prod.ext rfl hl.symm⟩
  unfold circum at hc
  rw [show q.2 = l.1*q.1+l.2 from hl] at hc
  dsimp [a,b,c]; linarith only [hc]

lemma circle_vert_few (p : Pt) (u:ℝ) : Few 2 (fun q=> circum p q ∧ q.1=u) := by
  apply ((circle_line_few p.swap (0,u)).image Prod.swap).restrict
  intro q ⟨hc,hq⟩
  refine ⟨q.swap,⟨?_,?_⟩,rfl⟩
  · simpa [circum,add_comm] using hc
  · simpa [affine,onLine] using hq

lemma circle_circle_few (p r : Pt) (h : p ≠ r) : Few 2 (fun q=>circum p q ∧ circum r q) := by
  by_cases he : p.2=r.2
  · have hne : p.1-r.1≠0 := sub_ne_zero.mpr (fun he' => h (Prod.ext he' he))
    apply (circle_vert_few p ((p.1+r.1)/2)).restrict
    rintro q ⟨h1,h2⟩; refine ⟨h1,?_⟩
    unfold circum at h1 h2; rw [← he] at h2
    apply (mul_right_inj' hne).mp
    linarith only [h1,h2]
  · let l : Pt := ((r.1-p.1)/(p.2-r.2),(p.1^2+p.2^2-r.1^2-r.2^2)/(2*(p.2-r.2)))
    apply (circle_line_few p l).restrict
    rintro q ⟨h1,h2⟩; refine ⟨h1,?_⟩
    unfold circum at h1 h2
    dsimp [onLine,affine,l]; field_simp [sub_ne_zero.mpr he]; linarith only [h1,h2]

lemma line_line_few {l m : Pt} (hl : l ≠ m) : Few 1 (fun q=>onLine l q ∧ onLine m q) := by
  let u := (l.2-m.2)/(m.1-l.1)
  apply Few.of_single (u,affine l u)
  intro q ⟨hq,hm⟩
  have h : l.1*q.1+l.2=m.1*q.1+m.2 := hq.symm.trans hm
  have hd : m.1-l.1 ≠ 0 := sub_ne_zero.mpr (fun he=>hl (Prod.ext he.symm (by linarith only [show l.1*q.1+l.2=l.1*q.1+m.2 from he ▸ h])))
  have he : q.1=u := (eq_div_iff hd).mpr (by linarith only [h])
  exact Prod.ext he (he ▸ hq)

def tailR (p : Pt) (s : ℝ) : Pt := (s,p.2-s*(p.1+1))
def tailL (p : Pt) (s : ℝ) : Pt := (-s,p.2+s*(p.1-1))

/-- The arc curve lies in the union of the unit circle and two specified lines. -/
lemma arc_cases (p : Pt) (t : Bool) (s u : ℝ) :
    (|u-p.1| ≤ 1 ∧ circum p (u,arc p t s u)) ∨
      onLine (tailL p s) (u,arc p t s u) ∨ onLine (tailR p s) (u,arc p t s u) := by
  by_cases h : |u-p.1| ≤ 1
  · exact .inl ⟨h,arc_active_on h ..⟩
  · rw [arc_inactive (le_of_not_ge h)]
    by_cases hx : u ≤ p.1
    · right; left; rw [abs_of_nonpos (sub_nonpos.mpr hx)]; dsimp [onLine,affine,tailL]; ring
    · right; right; rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]; dsimp [onLine,affine,tailR]; ring

def onGraph (f : ℝ→ℝ) (q : Pt) := q.2 = f q.1

def activeHit (p : Pt) (t : Bool) (s : ℝ) (q : Pt) := |q.1-p.1| ≤ 1 ∧ onGraph (arc p t s) q

lemma activeHit_circ {p q : Pt} {t : Bool} {s : ℝ} (h : activeHit p t s q) : circum p q := by
  change circum p (q.1,q.2); rw [show q.2=_ from h.2]; exact arc_active_on h.1 ..

lemma onArc_cases {p q : Pt} {t : Bool} {s : ℝ} (h : onGraph (arc p t s) q) :
    activeHit p t s q ∨ onLine (tailL p s) q ∨ onLine (tailR p s) q := by
  rcases arc_cases p t s q.1 with hc|hl|hr
  · exact .inl ⟨hc.1,h⟩
  · exact .inr (.inl (h.trans hl))
  · exact .inr (.inr (h.trans hr))

lemma both_active_few {p r : Pt} {t v : Bool} (s w : ℝ) (hne : (p,t) ≠ (r,v)) :
    Few 2 (fun q=>activeHit p t s q ∧ activeHit r v w q) := by
  by_cases h : p=r
  · subst r
    have ht : t ≠ v := fun e=>hne (Prod.ext rfl e)
    apply (circle_line_few p (0,p.2)).restrict
    intro q ⟨hp,hr⟩
    refine ⟨activeHit_circ hp,?_⟩
    have hf := hp.2; have hg := hr.2
    rw [onGraph,arc_active hp.1] at hf; rw [onGraph,arc_active hr.1] at hg
    change q.2 = 0*q.1+p.2
    cases t <;> cases v <;> first | contradiction | (simp only [sgn] at hf hg; linarith)
  · exact (circle_circle_few p r h).restrict fun _ ⟨ha,hb⟩=>⟨activeHit_circ ha,activeHit_circ hb⟩

lemma line_arc_few (l p : Pt) (t : Bool) (s : ℝ) (hL : l ≠ tailL p s) (hR : l ≠ tailR p s) :
    Few 4 (fun q=>onLine l q ∧ onGraph (arc p t s) q) := by
  apply ((circle_line_few p l).union ((line_line_few hL).union (line_line_few hR))).restrict
  intro q ⟨hl,hp⟩
  rcases onArc_cases hp with ha | hL | hR
  · exact .inl ⟨activeHit_circ ha,hl⟩
  · exact .inr (.inl ⟨hl,hL⟩)
  · exact .inr (.inr ⟨hl,hR⟩)

lemma arc_arc_few {p r : Pt} {t v : Bool} {s w : ℝ}
    (hpr : (p,t) ≠ (r,v)) (hs : 0 < s) (hw : 0 < w) (hsw : s ≠ w) :
    Few 14 (fun q=>onGraph (arc p t s) q ∧ onGraph (arc r v w) q) := by
  have hl := line_arc_few (tailL p s) r v w
  have hr := line_arc_few (tailR p s) r v w
  have ne {l m : Pt} (h:l.1≠m.1) : l≠m := fun e=>h (congrArg Prod.fst e)
  have rev := (hl (ne (by dsimp [tailL]; exact fun h=>hsw (by linarith))) (ne (by dsimp [tailL,tailR]; linarith))).union
    (hr (ne (by dsimp [tailR,tailL]; linarith)) (ne hsw))
  apply (((both_active_few s w hpr).union ((circle_line_few p (tailL r w)).union (circle_line_few p (tailR r w)))).union rev).restrict
  intro q ⟨hp,hv⟩
  rcases onArc_cases hp with hc|hL|hR
  · left; rcases onArc_cases hv with hcc|hL|hR
    · exact .inl ⟨hc,hcc⟩
    · exact .inr (.inl ⟨activeHit_circ hc,hL⟩)
    · exact .inr (.inr ⟨activeHit_circ hc,hR⟩)
  · exact .inr (.inl ⟨hL,hv⟩)
  · exact .inr (.inr ⟨hR,hv⟩)

lemma equal_few {d : ℕ} {f g : ℝ→ℝ} (h : Few d (fun q=>onGraph f q ∧ onGraph g q)) :
    Few d (fun u => f u=g u) := by
  exact (h.image Prod.fst).restrict (fun u hu=>⟨(u,f u),⟨rfl,hu⟩,rfl⟩)

section Ranks
variable {A : Type*} [Fintype A] [LinearOrder A]

noncomputable def rank (h : A→ℝ) (a : A) : ℤ :=
  ((univ.filter (fun b=>toLex (h b,b) < toLex (h a,a))).card : ℤ)

lemma rank_lt_iff (h : A→ℝ) (a b : A) :
    rank h a < rank h b ↔ toLex (h a,a) < toLex (h b,b) := by
  have hh {i j : A} (hk : toLex (h i,i) < toLex (h j,j)) : rank h i < rank h j := by
    apply Int.ofNat_lt.mpr <| Finset.card_lt_card _
    apply (Finset.ssubset_iff_of_subset (fun v hv => Finset.mem_filter.mpr ⟨mem_univ v,(Finset.mem_filter.mp hv).2.trans hk⟩)).mpr
    exact ⟨i,by simp [hk]⟩
  constructor
  · intro hr
    rcases lt_trichotomy (toLex (h a,a)) (toLex (h b,b)) with H|H|H
    · exact H
    · have he : a=b := congrArg (fun t : ℝ×ₗA => (ofLex t).2) H
      exact ((he ▸ hr).false).elim
    · exact (not_lt_of_gt (hh H) hr).elim
  · exact hh

lemma rank_inj (h : A→ℝ) : Function.Injective (rank h) := by
  intro a b he
  have hj : toLex (h a,a) = toLex (h b,b) := by
    rcases lt_trichotomy (toLex (h a,a)) (toLex (h b,b)) with H|H|H
    · exact (((rank_lt_iff h a b).mpr H).ne he).elim
    · exact H
    · exact (((rank_lt_iff h b a).mpr H).ne he.symm).elim
  exact congrArg (fun t:ℝ×ₗA => (ofLex t).2) hj

lemma val_le_of_rank_lt {h : A→ℝ} {a b : A} (hr : rank h a < rank h b) : h a ≤ h b :=
  (Prod.Lex.toLex_lt_toLex'.mp ((rank_lt_iff ..).mp hr)).1

lemma rank_lt_of_val_lt {h : A→ℝ} {a b : A} (hr : h a < h b) : rank h a < rank h b :=
  (rank_lt_iff ..).mpr <| Prod.Lex.toLex_lt_toLex.mpr (.inl hr)

lemma rank_flip_le {f : A→ℝ→ℝ} (hf : ∀ a, Continuous (f a)) {u : ℕ→ℝ} {N d : ℕ}
    (hu : ∀ i j : ℕ, i < j → j ≤ N → u i < u j)
    (hcap : ∀ a b, a ≠ b → Few d (fun v=>f a v = f b v)) (a b : A) :
    ((range N).filter (fun k=>rank (fun i=>f i (u k)) a < rank (fun i=>f i (u k)) b ∧
      rank (fun i=>f i (u (k+1))) b < rank (fun i=>f i (u (k+1))) a)).card ≤ 2*d := by
  classical
  by_cases he : a=b
  · subst b; simp
  obtain ⟨S,hS,hs⟩ := hcap a b he
  let F := (range N).filter (fun k=>rank (fun i=>f i (u k)) a < rank (fun i=>f i (u k)) b ∧
      rank (fun i=>f i (u (k+1))) b < rank (fun i=>f i (u (k+1))) a)
  let r (k : ℕ) (w : ℝ) : Prop := u k ≤ w ∧ w ≤ u (k+1)
  have h1 (k) (hk:k∈F) : 1 ≤ (S.bipartiteAbove r k).card := by
    obtain ⟨hk,hl,hr⟩:=mem_filter.mp hk
    have hleft := val_le_of_rank_lt hl
    have hright := val_le_of_rank_lt hr
    let g := f a - f b
    have hiv := intermediate_value_Icc (hu k (k+1) (by omega) (mem_range.mp hk)).le ((hf a).sub (hf b)).continuousOn
    obtain ⟨w,hw,hg⟩ := hiv (show 0 ∈ Set.Icc (g (u k)) (g (u (k+1))) from
      ⟨sub_nonpos.mpr hleft,sub_nonneg.mpr hright⟩)
    exact card_pos.mpr ⟨w,mem_filter.mpr ⟨hs w (sub_eq_zero.mp hg),hw⟩⟩
  have h2 (w:ℝ) (_:w∈S) : (F.bipartiteBelow r w).card ≤ 2 := by
    let B := F.bipartiteBelow r w
    by_cases hn : B.Nonempty
    · let i := B.min' hn
      have hi : i∈B := min'_mem ..
      have hib := mem_filter.mp hi
      have hiN := mem_range.mp (mem_filter.mp hib.1).1
      have hb : B ⊆ {i,i+1} := by
        intro j hj
        have hii := min'_le B j hj
        have hjb := mem_filter.mp hj
        have hjN := mem_range.mp (mem_filter.mp hjb.1).1
        have hh : ¬ i+1 < j := fun h => not_le_of_gt (hu _ _ h hjN.le) (hjb.2.1.trans hib.2.2)
        simp only [mem_insert,mem_singleton]; dsimp [i] at hii ⊢; omega
      exact (card_le_card hb).trans (card_insert_le .. |>.trans (by simp))
    · change B.card ≤ _; simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have ht := card_mul_le_card_mul r h1 h2
  change F.card ≤ 2*d
  omega

noncomputable def block (f : A→ℝ→ℝ) (q : Pt) : Finset A := univ.filter (fun a=>f a q.1=q.2)

omit [LinearOrder A] in
lemma mem_block {f : A→ℝ→ℝ} {q : Pt} {a:A} : a∈block f q ↔ f a q.1=q.2 := by simp [block]

lemma block_convex (f : A→ℝ→ℝ) (q : Pt) : ∀ a ∈ block f q, ∀ b ∈ block f q, ∀ r,
    rank (fun i=>f i q.1) a < rank (fun i=>f i q.1) r →
    rank (fun i=>f i q.1) r < rank (fun i=>f i q.1) b → r ∈ block f q := by
  intro a ha b hb r hl hr
  have h1 := val_le_of_rank_lt hl; have h2 := val_le_of_rank_lt hr
  exact mem_block.mpr (le_antisymm (h2.trans_eq (mem_block.mp hb)) ((mem_block.mp ha).symm ▸ h1))

end Ranks

section Family
variable {I J Q : Type*}

abbrev Object (I J : Type*) := (I×Bool) ⊕ J

noncomputable def fn (p : I → Pt) (l : J → Pt) (s : I×Bool → ℝ) : Object I J → ℝ → ℝ
  | .inl (i,b) => arc (p i) b (s (i,b))
  | .inr j => affine (l j)

lemma continuous_fn (p : I → Pt) (l : J→Pt) (s) (a : Object I J) : Continuous (fn p l s a) := by
  cases a with
  | inl a => exact continuous_arc ..
  | inr j => change Continuous (fun u : ℝ=>(l j).1*u+(l j).2); fun_prop

lemma object_few {p : I → Pt} {l : J → Pt} {s : I×Bool → ℝ}
    (hp : Function.Injective p) (hl : Function.Injective l) (hsl : ∀ j, |(l j).1| ≤ 2)
    (hs : Function.Injective s) (h2 : ∀ v, 2<s v) (a b : Object I J) (hab : a ≠ b) :
    Few 14 (fun u=>fn p l s a u = fn p l s b u) := by
  have ha (i d : I×Bool) (h : i≠d) : (p i.1,i.2) ≠ (p d.1,d.2) := fun he=>h (Prod.ext (hp (congrArg Prod.fst he)) (congrArg (fun z:Pt×Bool=>z.2) he))
  have hm (v : I×Bool) (j : J) : Few 4 (fun u=> affine (l j) u = arc (p v.1) v.2 (s v) u) := by
    apply equal_few <| line_arc_few ..
    · exact fun he=>by have h' := congrArg Prod.fst he; have h := (abs_le.mp (hsl j)).1; change (l j).1 = -s v at h'; linarith [h2 v]
    · exact fun he=>by have h' := congrArg Prod.fst he; have h := (abs_le.mp (hsl j)).2; change (l j).1 = s v at h'; linarith [h2 v]
  cases a with
  | inl v => cases b with
    | inl w =>
      have hvw : v ≠ w := fun he=>hab (congrArg Sum.inl he)
      exact equal_few <| arc_arc_few (ha v w hvw) (by linarith [h2 v]) (by linarith [h2 w]) (hs.ne hvw)
    | inr j => exact ((hm v j).enlarge (by decide : 4≤14)).restrict (fun _ h=>h.symm)
  | inr j => cases b with
    | inl w => exact (hm w j).enlarge (by decide)
    | inr k => exact (equal_few (line_line_few (hl.ne (fun e=>hab (congrArg Sum.inr e))))).enlarge (by decide)

variable [Fintype I] [Fintype J] [Fintype Q] [DecidableEq I] [DecidableEq J]

noncomputable def hits (p : I→Pt) (q : Pt) := univ.filter (fun i=>circum (p i) q)
noncomputable def guards : Finset (Object I J) := (univ : Finset J).map Function.Embedding.inr

theorem choose_fn (p : I→Pt) (l : J→Pt) (q : Q→Pt) (hp : Function.Injective p) (hl : Function.Injective l)
    (hq : Function.Injective q) (hsl : ∀ j, |(l j).1| ≤ 2) (havoid : ∀ j i, ¬onLine (l j) (q i)) :
    ∃ s : I×Bool → ℝ,
    (∀ a b : Object I J, a ≠ b → Few 14 (fun u=>fn p l s a u = fn p l s b u)) ∧
    (∀ v, Disjoint (guards (I:=I) (J:=J)) (block (fn p l s) (q v))) ∧
    (∀ a b : Object I J, a ≠ b → (univ.filter (fun v=>a∈block (fn p l s) (q v) ∧ b∈block (fn p l s) (q v))).card ≤ 2) ∧
    (∀ v, (hits p (q v)).card ≤ (block (fn p l s) (q v)).card ∧
      (block (fn p l s) (q v)).card ≤ 2*(hits p (q v)).card) ∧
    (∀ v i, i∈hits p (q v) ↔ ∃ b : Bool, Sum.inl (i,b) ∈ block (fn p l s) (q v)) := by
  classical
  obtain ⟨s,hs,hw⟩ := choose_slants (fun v:I×Bool=>p v.1) q
  let B (v : Q) := block (fn p l s) (q v)
  have no (v:Q) (j:J) : Sum.inr j ∉ B v := fun h=>havoid j v (mem_block.mp h).symm
  have gmem {a : Object I J} : a∈guards ↔ ∃ j : J,a=Sum.inr j := by simp [guards,eq_comm]
  have gd (v) : Disjoint guards (B v) := by
    apply Finset.disjoint_left.mpr; rintro a hg h; rcases gmem.mp hg with ⟨j,rfl⟩; exact no v j h
  have ok (v:Q) (u:I×Bool) (h:Sum.inl u ∈ B v) : circum (p u.1) (q v) :=
    (hw u).2 v u.2 ((mem_block (f:=fn p l s) (q:=q v) (a:=Sum.inl u)).mp h)
  have good (v) (i:I) : i∈hits p (q v) ↔ ∃ b : Bool, Sum.inl (i,b) ∈ B v := by
    constructor
    · intro h
      obtain ⟨t,ht⟩ := circum_has_arc (mem_filter.mp h).2 (fun t=>s (i,t))
      exact ⟨t,mem_block.mpr ht⟩
    · rintro ⟨b,hb⟩; exact mem_filter.mpr ⟨mem_univ _,ok v (i,b) hb⟩
  refine ⟨s,object_few hp hl hsl hs (fun i=>(hw i).1),gd,?_,?_,good⟩
  · intro a b hab
    cases a with
    | inr j => exact (show (univ.filter (fun v=>Sum.inr j∈B v ∧ b∈B v)).card ≤ 2 by simp [no])
    | inl u => cases b with
      | inr j => exact (show (univ.filter (fun v=>Sum.inl u∈B v ∧ Sum.inr j∈B v)).card ≤ 2 by simp [no])
      | inl w =>
        have hne : (p u.1,u.2) ≠ (p w.1,w.2) := fun he=>hab (congrArg Sum.inl (Prod.ext (hp (congrArg Prod.fst he)) (congrArg (fun z:Pt×Bool=>z.2) he)))
        let F := univ.filter (fun v=>Sum.inl u∈B v ∧ Sum.inl w∈B v)
        have ha (v i) (h : Sum.inl i∈B v) : activeHit (p i.1) i.2 (s i) (q v) := ⟨circum_active (ok v i h),(mem_block.mp h).symm⟩
        have hh := (both_active_few (s u) (s w) hne).finset_le (F.image q) (by
          rintro _ h
          obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          exact ⟨ha v u (mem_filter.mp hv).2.1,ha v w (mem_filter.mp hv).2.2⟩)
        rwa [Finset.card_image_of_injective _ hq] at hh
  · intro v
    let Γ := hits p (q v)
    let X := B v
    have he : X.toLeft.image Prod.fst = Γ := by
      ext i; rw [good]; constructor
      · intro h; obtain ⟨⟨_,t⟩,hh,rfl⟩:=mem_image.mp h; exact ⟨t, by simpa [X] using hh⟩
      · rintro ⟨t,ht⟩; exact mem_image.mpr ⟨(i,t),by simpa [X] using ht,rfl⟩
    constructor
    · change Γ.card ≤ X.card
      rw [← he]; exact Finset.card_image_le.trans (Finset.card_map _ |>.ge.trans (show (X.toLeft.map Function.Embedding.inl).card ≤ X.card by
        apply card_le_card; intro a ha; obtain ⟨b,hb,rfl⟩ := mem_map.mp ha; simpa [X] using hb))
    · change X.card ≤ 2 * Γ.card
      have hsub : X ⊆ (Γ ×ˢ (univ : Finset Bool)).map Function.Embedding.inl := by
        intro a h
        cases a with
        | inl u => exact mem_map.mpr ⟨u,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ok v u h⟩,mem_univ _⟩,rfl⟩
        | inr j => exact (no v j h).elim
      exact (card_le_card hsub).trans_eq (by simp [mul_comm])

end Family

end Erdos104.CircleSweep

#print axioms Erdos104.CircleSweep.choose_fn
#print axioms Erdos104.CircleSweep.rank_flip_le
