import FormalConjecturesUtil

/-! Level indices of crossing graphs, for the dual unit-circle arrangement. -/
namespace Erdos104.RankMap
open Finset

noncomputable def below {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (x y : ℝ) : ℕ := by
  classical
  exact (S.filter fun i => f i x < y).card

/-- A point on a curve of the family must have a strictly larger weak level than strict level. -/
lemma below_lt_weak {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (x y : ℝ)
    (h : ∃ i ∈ S, f i x = y) :
    below S f x y < (S.filter fun i => f i x ≤ y).card := by
  classical
  obtain ⟨i, hS, hi⟩ := h
  have hsub : S.filter (fun j => f j x < y) ⊆ S.filter (fun j => f j x ≤ y) :=
    fun j hj => by
      have hj := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj.1, hj.2.le⟩
  apply Finset.card_lt_card (s := S.filter fun j => f j x < y)
  refine ⟨hsub, ?_⟩
  intro h'
  have hite : i ∈ S.filter (fun j => f j x ≤ y) := by simp [hS, hi]
  simpa [hi] using h' hite

/-- Cardinality characterization of an increase across two equal strict levels. -/
lemma exists_straddle {ι : Type*} {S : Finset ι} {f : ι → ℝ → ℝ} {x₁ y₁ x₂ y₂ : ℝ}
    (hm : ∃ i ∈ S, f i x₁ = y₁) (he : below S f x₁ y₁ = below S f x₂ y₂) :
    ∃ i ∈ S, f i x₁ ≤ y₁ ∧ y₂ ≤ f i x₂ := by
  classical
  by_contra! hn
  have hsub : S.filter (fun j => f j x₁ ≤ y₁) ⊆ S.filter (fun j => f j x₂ < y₂) := by
    intro j hj
    obtain ⟨hjS, hf⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjS, hn j hjS hf⟩
  have H := below_lt_weak S f x₁ y₁ hm
  have hcard : (S.filter (fun j => f j x₁ ≤ y₁)).card ≤ below S f x₂ y₂ := card_le_card hsub
  omega

/-- All graphs in `f` rise more slowly than all graphs in `g`. Consequently a pair
of order levels can occur at most once in their set of intersections. Anonymous
level curves are allowed to switch labels at same-family crossings. -/
lemma injOn_level_pair_of_no_recross {ι κ : Type*} (B : Finset ι) (C : Finset κ)
    (f : ι → ℝ → ℝ) (g : κ → ℝ → ℝ)
    (hT : ∀ i ∈ B, ∀ j ∈ C, ∀ x y, x < y → f i x ≤ g j x → f i y < g j y) :
    Set.InjOn (fun p : ℝ × ℝ => (below B f p.1 p.2, below C g p.1 p.2))
      {p | (∃ i ∈ B, f i p.1 = p.2) ∧ ∃ j ∈ C, g j p.1 = p.2} := by
  classical
  intro p hp q hq he
  obtain ⟨p₁,p₂⟩ := p
  obtain ⟨q₁,q₂⟩ := q
  rcases hp with ⟨hpf, hpg⟩
  rcases hq with ⟨hqf, hqg⟩
  have hf := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  dsimp at hf hg hpf hpg hqf hqg
  have hback {x₁ y₁ x₂ y₂ : ℝ} (Hf : ∃ i ∈ B, f i x₁ = y₁) (Hg : ∃ j ∈ C, g j x₂ = y₂)
      (He : below B f x₁ y₁ = below B f x₂ y₂) (He' : below C g x₂ y₂ = below C g x₁ y₁) :
      x₂ ≤ x₁ := by
    by_contra! hlt
    obtain ⟨i, hi, hi₁, hi₂⟩ := exists_straddle Hf He
    obtain ⟨j, hj, hj₂, hj₁⟩ := exists_straddle Hg He'
    have := hT i hi j hj x₁ x₂ hlt (hi₁.trans hj₁)
    linarith
  have hx := le_antisymm (hback hqf hpg hf.symm hg) (hback hpf hqg hf hg.symm)
  subst q₁
  obtain ⟨i, _, hi, hi'⟩ := exists_straddle hpf hf
  obtain ⟨j, _, hj, hj'⟩ := exists_straddle hqf hf.symm
  congr 1
  linarith

/-- Total variation of the indicator of an interval along increasing indices.  We
also allow the complement of the interval (for convex vs. concave graph pairs). -/
lemma sum_dist_boole_le_two {P : ℕ → Prop} [DecidablePred P] (m : ℕ)
    (h : Set.OrdConnected {i | P i} ∨ Set.OrdConnected {i | ¬ P i}) :
    ∑ i ∈ range m, Nat.dist (if P i then 1 else 0) (if P (i+1) then 1 else 0) ≤ 2 := by
  classical
  have bound (Q : ℕ → Prop) [DecidablePred Q] (hq : Set.OrdConnected {i | Q i}) :
      ∑ i ∈ range m, Nat.dist (if Q i then 1 else 0) (if Q (i+1) then 1 else 0) ≤ 2 := by
    have hle (z w : ℕ) (hz : Q z ∧ ¬ Q (z+1)) (hw : Q w ∧ ¬Q (w+1)) : w ≤ z := by
      by_contra! hwz
      exact hz.2 (hq.out hz.1 hw.1 ⟨Nat.le_succ _, hwz⟩)
    have hle' (z w : ℕ) (hz : ¬Q z ∧ Q (z+1)) (hw : ¬Q w ∧ Q (w+1)) : w ≤ z := by
      by_contra! hwz
      exact hw.1 (hq.out hz.2 hw.2 ⟨hwz, Nat.le_succ _⟩)
    have hd : ((range m).filter fun i => Q i ∧ ¬Q (i+1)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro z hz w hw
      exact le_antisymm (hle w z (mem_filter.mp hw).2 (mem_filter.mp hz).2)
        (hle z w (mem_filter.mp hz).2 (mem_filter.mp hw).2)
    have hu : ((range m).filter fun i => ¬Q i ∧ Q (i+1)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro z hz w hw
      exact le_antisymm (hle' w z (mem_filter.mp hw).2 (mem_filter.mp hz).2)
        (hle' z w (mem_filter.mp hz).2 (mem_filter.mp hw).2)
    calc
      _ = ∑ i ∈ range m, ((if Q i ∧ ¬Q (i+1) then 1 else 0) +
                            (if ¬Q i ∧ Q (i+1) then 1 else 0)) := by
        apply sum_congr rfl
        intro i _
        by_cases hp : Q i <;> by_cases hn : Q (i+1) <;> simp [hp, hn, Nat.dist]
      _ = ((range m).filter fun i => Q i ∧ ¬Q (i+1)).card +
          ((range m).filter fun i => ¬Q i ∧ Q (i+1)).card := by
        rw [sum_add_distrib, card_filter, card_filter]
      _ ≤ _ := by omega
  rcases h with h | h
  · exact bound P h
  · calc
      _ = ∑ i ∈ range m, Nat.dist (if ¬P i then 1 else 0) (if ¬P (i+1) then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases hp : P i <;> by_cases hn : P (i+1) <;> simp [hp, hn, Nat.dist]
      _ ≤ _ := bound _ h

private lemma dist_card_filter_le {ι : Type*} (S : Finset ι) (P Q : ι → Prop)
    [DecidablePred P] [DecidablePred Q] :
    Nat.dist (S.filter P).card (S.filter Q).card ≤
    ∑ i ∈ S, Nat.dist (if P i then 1 else 0) (if Q i then 1 else 0) := by
  classical
  rw [card_filter, card_filter]
  induction S using Finset.induction_on with
  | empty => simp [Nat.dist]
  | insert a S hna ih =>
    simp only [sum_insert hna]
    simp only [Nat.dist] at ih ⊢
    omega

/-- Variation of a whole family level along the sampled trace of a graph.  For
translates of concave/convex arcs each single binary comparison (or its
negation) occupies a single interval, which costs at most two. -/
lemma sum_dist_below_le {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (a : ℝ → ℝ) (t : ℕ → ℝ) (ht : Monotone t) (m : ℕ)
    (h : ∀ i ∈ S, Set.OrdConnected {x | f i x < a x} ∨ Set.OrdConnected {x | a x ≤ f i x}) :
    ∑ k ∈ range m, Nat.dist (below S f (t k) (a (t k))) (below S f (t (k+1)) (a (t (k+1))))
      ≤ 2 * S.card := by
  classical
  calc
    _ ≤ ∑ k ∈ range m, ∑ i ∈ S, Nat.dist (if f i (t k) < a (t k) then 1 else 0)
                      (if f i (t (k+1)) < a (t (k+1)) then 1 else 0) := by
        exact sum_le_sum fun k _ => dist_card_filter_le S _ _
    _ = _ := sum_comm
    _ ≤ ∑ _i ∈ S, 2 := by
      apply sum_le_sum
      intro i hi
      apply sum_dist_boole_le_two m
      rcases h i hi with H | H
      · exact Or.inl (H.preimage_mono ht)
      · right
        simpa [Set.preimage, not_lt] using H.preimage_mono ht
    _ = 2 * S.card := by simp [Nat.mul_comm]

/-- An everywhere strictly concave continuation of a truncated top semicircle.
It is the lower envelope of the strictly concave quadratics `capAux u` for
`u ≥ s`. When the height of the semicircle is at least `s`, the minimizer is
exactly that height. -/
private noncomputable def capAux (u x : ℝ) := (u ^ 2 + 1 - x ^ 2) / (2*u)
noncomputable def cap (s x : ℝ) : ℝ := capAux (Real.sqrt (max (s^2) (1-x^2))) x

lemma cap_of_unit {s x y : ℝ} (hs : 0 < s) (hsy : s ≤ y) (hxy : x^2+y^2 = 1) : cap s x = y := by
  have hy : 0 < y := hs.trans_le hsy
  have hy' : 1-x^2 = y^2 := by linarith
  rw [cap, hy', max_eq_right (sq_le_sq' (by linarith) hsy), Real.sqrt_sq hy.le]
  unfold capAux
  apply (div_eq_iff (by positivity : 2*y ≠ 0)).mpr
  linarith

private lemma cap_le_aux {s u : ℝ} (hs : 0 < s) (hu : s ≤ u) (x : ℝ) : cap s x ≤ capAux u x := by
  have hu' : 0 < u := hs.trans_le hu
  by_cases h : 1-x^2 ≤ s^2
  · rw [cap, max_eq_left h, Real.sqrt_sq hs.le]
    unfold capAux
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have ht : 0 ≤ s*u - (1-x^2) := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hu)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) ht]
  · rw [cap, max_eq_right (le_of_not_ge h)]
    have hx : 0 < 1-x^2 := by nlinarith [sq_nonneg s]
    let d := Real.sqrt (1-x^2)
    have hd : 0 < d := Real.sqrt_pos.mpr hx
    have hsq : d^2 = 1-x^2 := Real.sq_sqrt hx.le
    change capAux d x ≤ capAux u x
    unfold capAux
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg hd.le (sq_nonneg (u-d)), congrArg (fun t => t*d) hsq,
      congrArg (fun t => t*u) hsq]

lemma strictConcaveOn_cap {s : ℝ} (hs : 0 < s) : StrictConcaveOn ℝ Set.univ (cap s) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [smul_eq_mul]
  let u := Real.sqrt (max (s^2) (1-(a*x+b*y)^2))
  have hsu : s ≤ u := by
    calc
      _ = Real.sqrt (s^2) := (Real.sqrt_sq hs.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_max_left _ _)
  have hu := hs.trans_le hsu
  calc
    _ ≤ a*capAux u x + b*capAux u y := by
      gcongr <;> exact cap_le_aux hs hsu _
    _ < capAux u (a*x+b*y) := by
      unfold capAux
      have hgap := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
        div_lt_div_iff_of_pos_right (by positivity)]
      have hb' : b=1-a := by linarith
      rw [hb'] at *
      nlinarith
    _ = _ := rfl

/-- Strict concavity implies ordered translates have strictly ordered increments. -/
lemma translate_sub_strictAnti {h : ℝ → ℝ} (hc : StrictConcaveOn ℝ Set.univ h)
    {a b : ℝ} (hab : a < b) : StrictAnti (fun x => h (x-a) - h (x-b)) := by
  intro x y hxy
  dsimp
  let z := x-b
  let w := y-a
  let u := x-a
  let v := y-b
  have hzu : z < u := by dsimp [z,u]; linarith
  have huw : u < w := by dsimp [u,w]; linarith
  have hzw := hzu.trans huw
  let A := (w-u)/(w-z)
  let B := (u-z)/(w-z)
  have hA : 0 < A := div_pos (sub_pos.mpr huw) (sub_pos.mpr hzw)
  have hB : 0 < B := div_pos (sub_pos.mpr hzu) (sub_pos.mpr hzw)
  have hAB : A+B=1 := by dsimp [A,B]; rw [←add_div]; field_simp; ring
  have hU : A*z+B*w = u := by dsimp [A,B]; field_simp; ring
  have hV : B*z+A*w = v := by
    have h : v = w+z-u := by dsimp [z,w,u,v]; ring
    rw [h]
    linear_combination z * hAB + w * hAB - hU
  have H := hc.2 (Set.mem_univ z) (Set.mem_univ w) hzw.ne hA hB hAB
  have H' := hc.2 (Set.mem_univ z) (Set.mem_univ w) hzw.ne hB hA (by linarith : B+A=1)
  simp only [smul_eq_mul, hU, hV] at H H'
  change h w - h v < h u - h z
  nlinarith [congrArg (fun t => t*(h w + h z)) hAB]

noncomputable def arc (s : ℝ) (up : Bool) (p : ℝ × ℝ) (x : ℝ) :=
  if up then p.2 + cap s (x-p.1) else p.2 - cap s (x-p.1)

lemma arc_true_sub_strictAnti {s : ℝ} (hs : 0 < s) {p q : ℝ × ℝ} (hpq : p.1 < q.1) :
    StrictAnti (fun x => arc s true p x - arc s true q x) := by
  intro x y hxy
  have H := translate_sub_strictAnti (strictConcaveOn_cap hs) hpq hxy
  dsimp [arc] at *
  linarith

lemma arc_false_sub_strictAnti {s : ℝ} (hs : 0 < s) {p q : ℝ × ℝ} (hpq : q.1 < p.1) :
    StrictAnti (fun x => arc s false p x - arc s false q x) := by
  intro x y hxy
  have H := translate_sub_strictAnti (strictConcaveOn_cap hs) hpq hxy
  dsimp [arc] at *
  linarith

private lemma concaveOn_shift {h : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ h) (r : ℝ) :
    ConcaveOn ℝ Set.univ (fun x => h (x-r)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have H := hc.2 (Set.mem_univ (x-r)) (Set.mem_univ (y-r)) ha hb hab
  dsimp only [smul_eq_mul] at *
  convert! H using 2
  linear_combination r * hab

private lemma ordConnected_same (f g : ℝ → ℝ)
    (hmono : Antitone (fun x => f x-g x) ∨ Antitone (fun x => g x-f x)) :
    Set.OrdConnected {x | f x < g x} := by
  rw [Set.ordConnected_def]
  intro x hx y hy z hz
  have hxy : x ≤ z ∧ z ≤ y := hz
  change f x < g x at hx
  change f y < g y at hy
  change f z < g z
  rcases hmono with H | H
  · have H := H hxy.1
    dsimp at H
    linarith
  · have H := H hxy.2
    dsimp at H
    linarith

lemma ordConnected_arc_comparison {s : ℝ} (hs : 0 < s) (i j : Bool) (p q : ℝ × ℝ) :
    Set.OrdConnected {x | arc s i p x < arc s j q x} ∨
    Set.OrdConnected {x | arc s j q x ≤ arc s i p x} := by
  have H := (concaveOn_shift (strictConcaveOn_cap hs).concaveOn p.1).add
    (concaveOn_shift (strictConcaveOn_cap hs).concaveOn q.1)
  cases i <;> cases j
  · left
    apply ordConnected_same
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact Or.inr (arc_false_sub_strictAnti hs (p := q) (q := p) h).antitone
    · left
      intro x y _
      simp [arc, h]
    · exact Or.inl (arc_false_sub_strictAnti hs h).antitone
  · left
    convert! (H.convex_gt (p.2-q.2)).ordConnected using 1
    ext x
    simp [arc]
    constructor <;> intro h <;> linarith
  · right
    convert! (H.convex_ge (q.2-p.2)).ordConnected using 1
    ext x
    simp [arc]
    constructor <;> intro h <;> linarith
  · left
    apply ordConnected_same
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact Or.inl (arc_true_sub_strictAnti hs h).antitone
    · left
      intro x y _
      simp [arc, h]
    · exact Or.inr (arc_true_sub_strictAnti hs (p := q) (q := p) h).antitone

/-- A top/bottom arc traces at most `2 * n` units of variation in its order
level with respect to any family of `n` continued top/bottom unit arcs. -/
lemma arc_level_variation {ι : Type*} {s : ℝ} (hs : 0 < s) (S : Finset ι)
    (direction : ι → Bool) (center : ι → ℝ × ℝ) (q : ℝ × ℝ) (j : Bool)
    (t : ℕ → ℝ) (ht : Monotone t) (m : ℕ) :
    let f := fun i => arc s (direction i) (center i)
    let a := arc s j q
    ∑ k ∈ range m, Nat.dist (below S f (t k) (a (t k))) (below S f (t (k+1)) (a (t (k+1))))
      ≤ 2 * S.card := by
  apply sum_dist_below_le _ _ _ _ ht
  exact fun i _ => ordConnected_arc_comparison hs _ _ _ _

/-- Injectivity of the pair of rank indices for all intersections of two
horizontally ordered groups of equal-sign extended unit arcs. Ties of center
x-coordinates are harmless as long as the centers in the two groups differ. -/
lemma injOn_arc_levels {s : ℝ} (hs : 0 < s) (up : Bool) (B C : Finset (ℝ × ℝ))
    (hBC : Disjoint B C)
    (hord : ∀ p ∈ B, ∀ q ∈ C, if up then p.1 ≤ q.1 else q.1 ≤ p.1) :
    Set.InjOn (fun r : ℝ × ℝ => (below B (arc s up) r.1 r.2, below C (arc s up) r.1 r.2))
      {r | (∃ p ∈ B, arc s up p r.1 = r.2) ∧ ∃ q ∈ C, arc s up q r.1 = r.2} := by
  apply injOn_level_pair_of_no_recross
  intro p hp q hq x y hxy hf
  have hne : p ≠ q := by
    intro h
    exact disjoint_left.mp hBC hp (h ▸ hq)
  have ho := hord p hp q hq
  by_cases he : p.1 = q.1
  · have hneq : p.2 ≠ q.2 := fun h2 => hne (Prod.ext he h2)
    cases up <;> simp [arc, he] at * <;> exact lt_of_le_of_ne hf hneq
  · cases up with
    | false =>
      have H := arc_false_sub_strictAnti hs (lt_of_le_of_ne (by simpa using ho) (Ne.symm he)) hxy
      dsimp at H
      linarith
    | true =>
      have H := arc_true_sub_strictAnti hs (lt_of_le_of_ne (by simpa using ho) he) hxy
      dsimp at H
      linarith

lemma mem_arc_of_unit {s : ℝ} (hs : 0 < s) (p q : ℝ × ℝ)
    (he : (q.1-p.1)^2 + (q.2-p.2)^2 = 1) (hy : s ≤ |q.2-p.2|) :
    ∃ up : Bool, arc s up p q.1 = q.2 := by
  by_cases h : 0 ≤ q.2-p.2
  · rw [abs_of_nonneg h] at hy
    refine ⟨true, ?_⟩
    simp [arc, cap_of_unit hs hy he]
  · rw [abs_of_neg (lt_of_not_ge h)] at hy
    have hh : (q.1-p.1)^2 + (-(q.2-p.2))^2 = 1 := by nlinarith only [he]
    refine ⟨false, ?_⟩
    simp only [arc, Bool.false_eq_true, ↓reduceIte, cap_of_unit hs hy hh]
    ring

noncomputable def axis : Fin 4 → ℝ × ℝ := ![(1,0), (0,1), (3/5,4/5), (-4/5,3/5)]
private noncomputable def dot2 (u v : ℝ × ℝ) : ℝ := u.1*v.1 + u.2*v.2
private noncomputable def wedge2 (u v : ℝ × ℝ) : ℝ := u.1*v.2-u.2*v.1
private def unit2 (v : ℝ × ℝ) : Prop := v.1^2+v.2^2=1
private lemma unit_axis (i : Fin 4) : unit2 (axis i) := by
  fin_cases i <;> norm_num [unit2,axis]
private lemma wedge_axis {i j : Fin 4} (hij : i ≠ j) : (3:ℝ)/5 ≤ |wedge2 (axis i) (axis j)| := by
  fin_cases i <;> fin_cases j <;> norm_num [axis,wedge2] at *
private lemma dot_wedge (u v : ℝ × ℝ) :
    dot2 u v ^ 2 + wedge2 u v ^ 2 = (u.1^2+u.2^2)*(v.1^2+v.2^2) := by
  unfold dot2 wedge2
  ring
private lemma abs_dot_le_one {u v : ℝ × ℝ} (hu : unit2 u) (hv : unit2 v) : |dot2 u v| ≤ 1 := by
  have H := dot_wedge u v
  rw [hu,hv] at H
  nlinarith [sq_abs (dot2 u v), sq_nonneg (wedge2 u v), abs_nonneg (dot2 u v)]
private lemma eq_bad_axis {v : ℝ × ℝ} (hv : unit2 v) {i j : Fin 4}
    (hi : |wedge2 (axis i) v| < 1/4) (hj : |wedge2 (axis j) v| < 1/4) : i = j := by
  by_contra hij
  have H := wedge_axis hij
  have he : wedge2 (axis i) (axis j) =
      wedge2 (axis i) v * dot2 (axis j) v - wedge2 (axis j) v * dot2 (axis i) v := by
    unfold wedge2 dot2
    unfold unit2 at hv
    linear_combination -((axis i).1*(axis j).2-(axis i).2*(axis j).1)*hv
  rw [he] at H
  have H' := abs_sub (wedge2 (axis i) v * dot2 (axis j) v)
    (wedge2 (axis j) v * dot2 (axis i) v)
  rw [abs_mul,abs_mul] at H'
  have h1 := mul_le_mul_of_nonneg_left (abs_dot_le_one (unit_axis i) hv) (abs_nonneg (wedge2 (axis j) v))
  have h2 := mul_le_mul_of_nonneg_left (abs_dot_le_one (unit_axis j) hv) (abs_nonneg (wedge2 (axis i) v))
  linarith

/-- Among four rationally rotated charts, one sees all three chosen radii
away from vertical tangencies. This avoids a distributional hypothesis on the
initial primary points. -/
private lemma exists_good_axis (U : Finset (ℝ × ℝ)) (h3 : U.card ≤ 3)
    (hU : ∀ v ∈ U, unit2 v) : ∃ i : Fin 4, ∀ v ∈ U, 1/4 ≤ |wedge2 (axis i) v| := by
  classical
  let bad (v : ℝ × ℝ) := (univ : Finset (Fin 4)).filter (fun i => |wedge2 (axis i) v| < 1/4)
  have hcard (v) (hv : v ∈ U) : (bad v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact eq_bad_axis (hU _ hv) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  by_contra! H
  have he : U.biUnion bad = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨v,hv,hi⟩ := H i
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hbd : (U.biUnion bad).card ≤ 3 := calc
    _ ≤ ∑ v ∈ U, (bad v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ U, 1 := sum_le_sum hcard
    _ ≤ 3 := by simpa
  rw [he] at hbd
  simp at hbd

open scoped EuclideanGeometry
noncomputable def chart (i : Fin 4) (p : ℝ²) : ℝ × ℝ :=
  (dot2 (axis i) (p 0,p 1), wedge2 (axis i) (p 0,p 1))

lemma chart_sq_dist (i : Fin 4) (p q : ℝ²) :
    ((chart i p).1-(chart i q).1)^2 + ((chart i p).2-(chart i q).2)^2 = dist p q ^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs]
  have hu := unit_axis i
  unfold unit2 at hu
  dsimp [chart,dot2,wedge2]
  linear_combination ((p 0-q 0)^2+(p 1-q 1)^2)*hu

lemma chart_injective (i : Fin 4) : Function.Injective (chart i) := by
  intro p q hpq
  have H := chart_sq_dist i p q
  rw [hpq] at H
  simpa [sq_eq_zero_iff, dist_eq_zero] using H.symm

/-- For any triple on a unit circle, use one chart and three graph labels to
realize its center as a crossing of three extended dual arcs. -/
lemma exists_chart_of_mem_unit {P : Finset ℝ²} (c : ℝ²) (hP : P.card ≤ 3)
    (h : ∀ p ∈ P, dist p c = 1) :
    ∃ i : Fin 4, ∀ p ∈ P, ∃ up : Bool, arc (1/4) up (chart i p) (chart i c).1 = (chart i c).2 := by
  classical
  let disp (p : ℝ²) : ℝ × ℝ := (c 0-p 0,c 1-p 1)
  have hs (p) (hp : p ∈ P) : unit2 (disp p) := by
    have H := EuclideanSpace.dist_sq_eq c p
    rw [dist_comm, h _ hp, Fin.sum_univ_two] at H
    simpa [disp,unit2,Real.dist_eq] using H.symm
  obtain ⟨i,hi⟩ := exists_good_axis (P.image disp) (card_image_le.trans hP) (by
    intro v hv; rcases mem_image.mp hv with ⟨p,hp,rfl⟩; exact hs _ hp)
  refine ⟨i,?_⟩
  intro p hp
  apply mem_arc_of_unit (by norm_num)
  · rw [chart_sq_dist,dist_comm,h p hp]; norm_num
  · have H := hi (disp p) (mem_image_of_mem disp hp)
    convert H using 2
    dsimp [chart,wedge2,disp]
    ring

end Erdos104.RankMap
