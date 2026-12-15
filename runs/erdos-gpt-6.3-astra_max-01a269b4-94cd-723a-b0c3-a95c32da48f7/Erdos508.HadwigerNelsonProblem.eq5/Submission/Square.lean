import Submission.QInterval
import Submission.QBand
import Submission.Lock
import Submission.Swap
import Submission.Triangle

/-!
# No square of connected interfaces

Construct the angular system of `QSystem` from the four interfaces. A
non-fifth-color patch is possible only when opposite interfaces point in
opposite directions, and the four signs then determine a diagonal. When
adjacent directions both allow the diagonal, the fifth-color bit is locked.
At the ends of such intervals, a simultaneous swap would give a triangle
of links unless some strict sign is missing.
-/

open Set Filter Topology
noncomputable section
namespace HN.Four

variable {S : Cover} {x : ℂ} {f : Equiv.Perm C}

def L (f : Equiv.Perm C) (b : Bool) := if b then f 3 else f 2
def R (f : Equiv.Perm C) (b : Bool) := if b then f 1 else f 0

private lemma distinct (f : Equiv.Perm C) (b : Bool) :
    f 4 ≠ L f b ∧ f 4 ≠ R f b ∧ L f b ≠ R f b := by
  cases b <;> simp [L, R]

private lemma five (f : Equiv.Perm C) (i : C) :
    i = f 0 ∨ i = f 1 ∨ i = f 2 ∨ i = f 3 ∨ i = f 4 := by
  obtain ⟨i,rfl⟩ := f.surjective i
  fin_cases i <;> simp

private lemma adj_dist {s t : ℝ} (h : s = t+1 ∨ t = s+1) (x : ℂ) :
    dist (rim x s) (rim x t) = 1 := by
  rcases h with rfl | rfl
  · exact dist_rim_next _ _
  · rw [dist_comm, dist_rim_next]

private lemma split_of_hits {i j k l : Bool} {t : ℝ} (P : Paint S)
    {A : Wire S x (f 0) (f 1)} {B : Wire S x (f 1) (f 2)}
    {D : Wire S x (f 2) (f 3)} {F : Wire S x (f 3) (f 0)}
    (ha : A.Hit t i) (hb : B.Hit t j) (hd : D.Hit t k) (hf : F.Hit t l)
    (h₁ : i ≠ k) (h₂ : j ≠ l) : Split S x t (f 4) (L f (decide (i=j))) (R f (decide (i=j))) := by
  refine ⟨i, ?_⟩
  filter_upwards [A.block P ha, B.block P hb, D.block P hd, F.block P hf] with z a b c d
  have hk : k = !i := (Bool.eq_or_eq_not k i).resolve_left (Ne.symm h₁)
  have hl : l = !j := (Bool.eq_or_eq_not l j).resolve_left (Ne.symm h₂)
  by_cases h : i = j
  · subst j k l
    simp only [decide_true, L, R, if_true]
    constructor <;> intro hs u hu <;> have := five f u <;> grind
  · have hj : j = !i := (Bool.eq_or_eq_not j i).resolve_left (Ne.symm h)
    subst j k l
    simp only [decide_eq_false h, L, R, Bool.false_eq_true, if_false, Bool.not_not] at *
    constructor <;> intro hs u hu <;> have := five f u <;> grind

/-- All possible hits on opposite edges disagree if `e` is absent. -/
private lemma opposite {i : Bool} {t : ℝ} {a b c d e : C} (P : Paint S)
    (all : ∀ j, j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = e)
    {A : Wire S x a b} {D : Wire S x c d}
    (h : e ∉ pal S (rim x t)) (ha : A.Hit t i) (hd : D.Hit t i) : False := by
  obtain ⟨z,hz,hs,h1,h2⟩ := ((freq_side i (dist_rim x t)).and_eventually
    ((P.shrink _).and ((A.block P ha).and (D.block P hd)))).exists
  obtain ⟨j,hj⟩ := P.covers z
  have := all j
  have hj' := hs hj
  grind

private lemma hit_agree {i j : Bool} {t : ℝ} {a b c d e : C} (P : Paint S)
    (all : ∀ j, j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = e)
    {A : Wire S x a b} {D : Wire S x c d}
    (h : e ∉ pal S (rim x t)) (ha : A.Hit t i) (hd : D.Good t) (ha' : A.Hit t j) : i = j := by
  obtain ⟨k,hk⟩ := hd
  have h₁ : i ≠ k := fun he => opposite P all h ha (he.symm ▸ hk)
  have h₂ : j ≠ k := fun he => opposite P all h ha' (he.symm ▸ hk)
  exact ((Bool.eq_or_eq_not i k).resolve_left h₁).trans ((Bool.eq_or_eq_not j k).resolve_left h₂).symm

private lemma diag {t : ℝ} {i j e : C} (P : Paint S) (h : Split S x t e i j)
    (he : e ∉ pal S (rim x t)) : i ∈ pal S (rim x t) ∧ j ∈ pal S (rim x t) := by
  obtain ⟨b,hb⟩ := h
  have get (a : C) (d : Bool) (h : ∀ᶠ z in 𝓝 (rim x t), Side d z x → pal S z ⊆ {e,a}) :
      a ∈ pal S (rim x t) := by
    obtain ⟨z,hz,hs,hh⟩ := ((freq_side d (dist_rim x t)).and_eventually ((P.shrink _).and h)).exists
    obtain ⟨k,hk⟩ := P.covers z
    have h₁ := hs hk
    have h₂ := hh hz hk
    grind
  exact ⟨get i b (hb.mono fun _ hx => hx.1), get j (!b) (hb.mono fun _ hx => hx.2)⟩

private lemma locked {t s : ℝ} {e i j : C} (P : Paint S) (hne : e ≠ i ∧ e ≠ j ∧ i ≠ j)
    (hadj : s = t+1 ∨ t = s+1) (h : Split S x t e i j) (k : Split S x s e i j) :
    (e ∈ pal S (rim x t) ↔ e ∉ pal S (rim x s)) ∧
    (∀ᶠ u in 𝓝 t, e ∈ pal S (rim x u) ↔ e ∈ pal S (rim x t)) := by
  obtain ⟨h1,h2,h3⟩ := hne
  have hc := split_lock P h1 h2 h3 hadj h k
  refine ⟨⟨fun he => P.arc_excl (hc.mono fun _ hu => hu.mpr he)
    (adj_dist hadj _) (by simp) (by simp), fun he => ?_⟩,hc⟩
  by_contra hn
  have hnear : ∀ᶠ u in 𝓝 t, Split S x u e i j := by
    obtain ⟨b,hb⟩ := h
    filter_upwards [(continuous_rim x).continuousAt.eventually (eventually_eventually_nhds.mpr hb)]
      with u hu using ⟨b,hu⟩
  have hi : ∀ᶠ u in 𝓝 t, i ∈ pal S (rim x u) := by
    filter_upwards [hnear,hc] with u hu he' using (diag P hu (he'.not.mpr hn)).1
  exact P.arc_excl hi (adj_dist hadj _) (by simp) (by simp) (diag P k he).1

private lemma wave_density (a : ℝ) : Dense {t | wave a t ≠ 0} := by
  suffices {t | wave a t = 0}.Countable from this.dense_compl ℝ
  refine (countable_range (fun k : ℤ => a + k * 3)).mono ?_
  intro t ht
  obtain ⟨k,hk⟩ := wave_eq_zero.mp ht
  exact ⟨k,hk.symm⟩

private lemma wave_open (a : ℝ) : IsOpen {t | wave a t ≠ 0} :=
  isOpen_ne_fun (f := wave a) (by unfold wave; fun_prop) continuous_const

/-- Each wire has at most one bad angle in a full turn: any two such
angles would be antipodal, but both closed unit disks cannot contain K. -/
private lemma one_bad {a b : C} (W : Wire S x a b) (t : ℝ) :
    ∃ D : Set ℝ, D.Finite ∧ D.ncard ≤ 1 ∧ ∀ u ∈ Ico t (t+6), ¬W.Good u → u ∈ D := by
  let D := {u | u ∈ Ico t (t+6) ∧ ¬ W.Good u}
  have ne {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D) (hlt : u < v) : False := by
    obtain ⟨m,hm⟩ := wave_eq_zero.mp (show wave W.phase u = 0 from by_contra fun h => hu.2 (W.good h))
    obtain ⟨n,hn⟩ := wave_eq_zero.mp (show wave W.phase v = 0 from by_contra fun h => hv.2 (W.good h))
    have hmn : m + 1 ≤ n := Int.add_one_le_of_lt (by exact_mod_cast (show (m:ℝ) < n by linarith))
    have hnm : n < m + 2 := by exact_mod_cast (show (n:ℝ) < m + 2 by linarith [hu.1.1,hv.1.2])
    have h : v = u+3 := by rw [hn,hm,show n=m+1 by omega]; push_cast; ring
    rcases W.hit_flip u with H|H
    · exact hu.2 ⟨_,H⟩
    · exact hv.2 (h.symm ▸ (show W.Good (u+3) from ⟨_,H⟩))
  have hsub : D.Subsingleton := fun _ ha _ hb =>
    le_antisymm (le_of_not_gt (ne hb ha)) (le_of_not_gt (ne ha hb))
  exact ⟨D,hsub.finite,(ncard_le_one hsub.finite).mpr hsub,fun _ u h => ⟨u,h⟩⟩

structure Bundle (S : Cover) (x : ℂ) (f : Equiv.Perm C) where
  paint : Paint S
  A : Wire S x (f 0) (f 1)
  B : Wire S x (f 1) (f 2)
  D : Wire S x (f 2) (f 3)
  F : Wire S x (f 3) (f 0)

namespace Bundle

variable (W : Bundle S x f) {t s : ℝ} {b : Bool}

def X := Cand W.A.phase W.B.phase W.D.phase W.F.phase

def Good (t : ℝ) : Prop := W.A.Good t ∧ W.B.Good t ∧ W.D.Good t ∧ W.F.Good t

private lemma five' (f : Equiv.Perm C) (i : C) :
    i = f 1 ∨ i = f 2 ∨ i = f 3 ∨ i = f 0 ∨ i = f 4 := by
  have := five f i
  grind

private lemma bad_few (t : ℝ) :
    ∃ U : Set ℝ, U.Finite ∧ U.ncard ≤ 4 ∧ ∀ u ∈ Ico t (t+6), ¬W.Good u → u ∈ U := by
  obtain ⟨a,ha,na,ea⟩ := one_bad W.A t
  obtain ⟨b,hb,nb,eb⟩ := one_bad W.B t
  obtain ⟨c,hc,nc,ec⟩ := one_bad W.D t
  obtain ⟨d,hd,nd,ed⟩ := one_bad W.F t
  refine ⟨(a ∪ b) ∪ c ∪ d, ((ha.union hb).union hc).union hd,?_,?_⟩
  · linarith [ncard_union_le a b, ncard_union_le (a∪b) c, ncard_union_le (a∪b∪c) d]
  · intro u hu h
    unfold Good at h
    grind

private lemma hit_pair (he : f 4 ∉ pal S (rim x t)) {i j k l : Bool}
    (a : W.A.Hit t i) (b' : W.B.Hit t j) (c : W.D.Hit t k) (d : W.F.Hit t l) :
    i ≠ k ∧ j ≠ l :=
  ⟨fun h => opposite W.paint (five f) he a (h.symm ▸ c),
   fun h => opposite W.paint (five' f) he b' (h.symm ▸ d)⟩

private lemma force (h : ∀ᶠ u in 𝓝 t, ¬W.X false u ∧ ¬W.X true u) :
    f 4 ∈ pal S (rim x t) := by
  by_contra he
  have hh := (continuous_rim x).continuousAt.eventually (W.paint.shrink (rim x t))
  have hd := ((wave_density W.A.phase).inter_of_isOpen_left (wave_density W.B.phase)
    (wave_open _)).inter_of_isOpen_left ((wave_density W.D.phase).inter_of_isOpen_left
      (wave_density W.F.phase) (wave_open _)) ((wave_open _).inter (wave_open _))
  obtain ⟨u,⟨⟨a,b'⟩,c,d⟩,⟨hf,ht⟩,hs⟩ := ((mem_closure_iff_frequently.mp (hd t)).and_eventually
    (h.and hh)).exists
  obtain ⟨h₁,h₂⟩ := W.hit_pair (fun H => he (hs H)) (W.A.hit a) (W.B.hit b') (W.D.hit c) (W.F.hit d)
  have he' : W.X (decide (facing W.A.phase u = facing W.B.phase u)) u :=
    ⟨a,b',c,d,h₁,h₂,rfl⟩
  cases h : decide (facing W.A.phase u = facing W.B.phase u) <;> rw [h] at he'
  · exact hf he'
  · exact ht he'

private lemma split (h : W.X b t) : Split S x t (f 4) (L f b) (R f b) := by
  obtain ⟨a,b',c,d,h₁,h₂,rfl⟩ := h
  exact split_of_hits W.paint (W.A.hit a) (W.B.hit b') (W.D.hit c) (W.F.hit d) h₁ h₂

/-- With no fifth color, a single choice of strict hits already determines
which diagonal can occur. -/
private lemma unique_signs (h : W.X b t) (he : f 4 ∉ pal S (rim x t))
    {i j k l : Bool} (a : W.A.Hit t i) (b' : W.B.Hit t j)
    (c : W.D.Hit t k) (d : W.F.Hit t l) :
    i ≠ k ∧ j ≠ l ∧ decide (i=j) = b := by
  obtain ⟨a₀,b₀,c₀,d₀,-,-,rfl⟩ := h
  have hk := W.hit_pair he a b' c d
  have hi := hit_agree W.paint (five f) he a (W.D.good c₀) (W.A.hit a₀)
  have hj := hit_agree W.paint (five' f) he b' (W.F.good d₀) (W.B.hit b₀)
  exact ⟨hk.1,hk.2,by rw [hi,hj]⟩

private lemma split_at_limit (h : ∃ᶠ u in 𝓝 t, W.X b u ∧ f 4 ∉ pal S (rim x u))
    (hg : W.Good t) : Split S x t (f 4) (L f b) (R f b) := by
  obtain ⟨⟨i,a⟩,⟨j,b'⟩,⟨k,c⟩,l,d⟩ := hg
  obtain ⟨u,⟨hu,hne⟩,a',b'',c',d'⟩ := (h.and_eventually
    ((W.A.hit_near a).and ((W.B.hit_near b').and
      ((W.D.hit_near c).and (W.F.hit_near d))))).exists
  obtain ⟨h₁,h₂,rfl⟩ := W.unique_signs hu hne a' b'' c' d'
  exact split_of_hits W.paint a b' c d h₁ h₂

private lemma jump_swap
    (h : Jump (fun u => f 4 ∈ pal S (rim x u)) (W.X b) t) :
    Swap S x t (f 4) (L f b) (R f b) := by
  rcases h with ⟨a,c⟩|⟨a,c⟩
  · exact .inl ⟨a,c.mono (fun _ k => diag W.paint (W.split k.1) k.2)⟩
  · exact .inr ⟨a,c.mono (fun _ k => diag W.paint (W.split k.1) k.2)⟩

private lemma no_split_swap (hadj : s = t+1 ∨ t = s+1)
    (h : Jump (fun u => f 4 ∈ pal S (rim x u)) (W.X b) t)
    (k : Split S x s (f 4) (L f b) (R f b)) : False := by
  obtain ⟨h1,h2,h3⟩ := distinct f b
  obtain ⟨a,c,d⟩ := swap_triangle W.paint h1 h2 h3 hadj.symm k (W.jump_swap h)
  exact no_triangle W.paint _ _ _ _ h1 h3 h2 a c d

private lemma swaps (hadj : s = t+1 ∨ t = s+1)
    (ht : Jump (fun u => f 4 ∈ pal S (rim x u)) (W.X b) t) :
    ¬W.X b s ∧ (Jump (fun u => f 4 ∈ pal S (rim x u)) (W.X b) s → ¬W.Good s) := by
  refine ⟨fun hs => W.no_split_swap hadj ht (W.split hs), fun hs hg => ?_⟩
  apply W.no_split_swap hadj ht
  refine W.split_at_limit ?_ hg
  rcases hs with ⟨_,h⟩|⟨_,h⟩ <;> exact h.frequently.filter_mono nhdsWithin_le_nhds

/-- An outside hit occurs at one or other end of any diameter, and
persists on a neighborhood. -/
private lemma persist {a b : C} (V : Wire S x a b) (t : ℝ) :
    (∀ᶠ u in 𝓝 t, V.Hit u true) ∨ (∀ᶠ v in 𝓝 (t+3), V.Hit v true) :=
  (V.hit_flip t).imp (V.hit_near) (V.hit_near)

private lemma opposite_choices {a b c d : C} (all : ∀ j, j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = f 4)
    (P : Paint S) {A : Wire S x a b} {D : Wire S x c d}
    (ht : f 4 ∉ pal S (rim x t)) (hs : f 4 ∉ pal S (rim x s))
    (ha : A.Hit t true ∨ A.Hit s true) (hd : D.Hit t true ∨ D.Hit s true)
    {u v : Bool} (at₁ : A.Hit t u) (as₁ : A.Hit s v) (ht' : D.Good t) (hs' : D.Good s) :
    u ≠ v := by
  rintro rfl
  rcases ha with h|h
  · have hu := hit_agree P all ht at₁ ht' h
    subst u
    exact hd.elim (opposite P all ht at₁) (opposite P all hs as₁)
  · have hu := hit_agree P all hs as₁ hs' h
    subst u
    exact hd.elim (opposite P all ht at₁) (opposite P all hs as₁)

private lemma clash
    (h : ∃ᶠ u in 𝓝 t, W.X b u ∧ f 4 ∉ pal S (rim x u))
    (h' : ∃ᶠ v in 𝓝 (t+3), W.X (!b) v ∧ f 4 ∉ pal S (rim x v)) : False := by
  have aux {i j : C} (V : Wire S x i j) :
      ∀ᶠ u in 𝓝 t, ∀ᶠ v in 𝓝 (t+3), V.Hit u true ∨ V.Hit v true := by
    rcases persist V t with h|h
    · exact h.mono fun _ hu => Eventually.of_forall fun _ => .inl hu
    · exact Eventually.of_forall fun _ => h.mono fun _ hv => .inr hv
  obtain ⟨u,⟨⟨a₁,b₁,d₁,f₁,-,-,e₁⟩,hu⟩,a,b',d,g⟩ := (h.and_eventually
    ((aux W.A).and ((aux W.B).and ((aux W.D).and (aux W.F))))).exists
  obtain ⟨v,⟨⟨a₂,b₂,d₂,f₂,-,-,e₂⟩,hv⟩,ha,hb,hd,hg⟩ :=
    (h'.and_eventually (a.and (b'.and (d.and g)))).exists
  have hn := opposite_choices (five f) W.paint hu hv ha hd (W.A.hit a₁) (W.A.hit a₂)
    (W.D.good d₁) (W.D.good d₂)
  have hm := opposite_choices (five' f) W.paint hu hv hb hg (W.B.hit b₁) (W.B.hit b₂)
    (W.F.good f₁) (W.F.good f₂)
  rw [(Bool.eq_or_eq_not _ _).resolve_left hn, (Bool.eq_or_eq_not _ _).resolve_left hm] at e₁
  exact (show ∀ i j b : Bool, decide ((!i) = !j) = b → decide (i=j) = (!b) → False by decide) _ _ b e₁ e₂

include W in
lemma impossible : False := by
  apply system_impossible
  refine {
    E := fun u => f 4 ∈ pal S (rim x u)
    X := W.X
    Bad := fun u => ¬W.Good u
    period := fun u => by simp
    axis := cand_period _ _ _ _
    band := cand_band _ _ _ _
    disjoint := ?_
    defaultE := fun _ h => W.force h
    edge := fun t s h e => W.paint.arc_excl e (adj_dist h _) (by simp) (by simp)
    lock := fun b t s h a c => locked W.paint (distinct f b) h (W.split a) (W.split c)
    conflict := fun _ _ h h' => W.clash h h'
    swap := fun _ _ _ h => W.swaps h
    few := W.bad_few
  }
  intro u hu hv
  exact Bool.false_ne_true (hu.2.2.2.2.2.2.symm.trans hv.2.2.2.2.2.2)

end Bundle
end HN.Four

namespace HN

theorem no_square {S : Cover} (P : Paint S) (x : ℂ) (f : Equiv.Perm C)
    (h1 : link S x (f 0) (f 1)) (h2 : link S x (f 1) (f 2))
    (h3 : link S x (f 2) (f 3)) (h4 : link S x (f 3) (f 0)) : False :=
  (Four.Bundle.mk P h1.wire h2.wire h3.wire h4.wire).impossible

end HN
