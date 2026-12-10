import Submission.Crossing4

/-! Component of the crossing bound. -/
open scoped Pointwise BigOperators
open Set Filter Finset
open scoped Classical
noncomputable section
namespace ST4
abbrev Ln := ℝ × ℝ

def eval (l : Ln) (t : ℝ) := t * l.1 + l.2
def onLine (l : Ln) (p : Pt) : Prop := p.2 = eval l p.1

def pts (V : Finset Pt) (l : Ln) : Finset Pt := V.filter (onLine l)

def segs (V : Finset Pt) (l : Ln) : Finset Ed := ((pts V l) ×ˢ (pts V l)).filter fun e ↦
  e.1.1 < e.2.1 ∧ ∀ p ∈ pts V l, ¬active e p.1

private theorem mem_segs {V l e} : e ∈ segs V l ↔
    e.1 ∈ pts V l ∧ e.2 ∈ pts V l ∧ e.1.1 < e.2.1 ∧ ∀ p ∈ pts V l, ¬active e p.1 := by
  simp only [segs, Finset.mem_filter, Finset.mem_product, and_assoc]

private theorem eval_support {V l e} (he : e ∈ segs V l) : atX e = eval l := by
  have ⟨h1,h2,hl,_⟩ := mem_segs.mp he
  have h₁ : e.1.2 = eval l e.1.1 := (Finset.mem_filter.mp h1).2
  have h₂ : e.2.2 = eval l e.2.1 := (Finset.mem_filter.mp h2).2
  have hs : sl e = l.1 := by
    unfold sl; rw [div_eq_iff (sub_ne_zero.mpr hl.ne'), h₁,h₂]; unfold eval; ring
  funext t
  rw [atX,hs,h₁]; unfold eval; ring

private theorem segs_disj (V : Finset Pt) (L : Finset Ln) :
    (L : Set Ln).PairwiseDisjoint (segs V) := by
  intro l _ m _ hlm
  apply Finset.disjoint_left.mpr
  intro e he hf
  have heq := (eval_support he).symm.trans (eval_support hf)
  have hb : l.2 = m.2 := by simpa only [eval,zero_mul,zero_add] using congrFun heq 0
  have hs : l.1 = m.1 := by simpa only [eval,one_mul,hb,add_left_inj] using congrFun heq 1
  exact hlm (Prod.ext hs hb)

private theorem segs_card (V : Finset Pt) (l : Ln) (hix : Set.InjOn (fun p : Pt ↦ p.1) V) :
    (pts V l).card ≤ (segs V l).card + 1 := by
  classical
  let T := pts V l
  by_cases hn : T.Nonempty
  · obtain ⟨p, hp, hmax⟩ := T.exists_max_image Prod.fst hn
    have hsub : T.erase p ⊆ (segs V l).image Prod.fst := by
      intro b hb
      have ⟨hbp,hb⟩ := Finset.mem_erase.mp hb
      have hxi : b.1 < p.1 := (hmax b hb).lt_of_ne (fun h ↦
        hbp (hix (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hp).1 h))
      let U := T.filter (fun c ↦ b.1 < c.1)
      obtain ⟨z,hz,hmin⟩ := U.exists_min_image Prod.fst (show U.Nonempty from ⟨p, mem_filter.mpr ⟨hp,hxi⟩⟩)
      have ⟨hz,hbz⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_image.mpr ⟨(b,z), mem_segs.mpr ⟨hb,hz,hbz,?_⟩, rfl⟩
      rintro w hw ⟨hbw,hwz⟩
      exact hwz.not_ge (hmin w (Finset.mem_filter.mpr ⟨hw,hbw⟩))
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hadd := Finset.card_erase_add_one hp
    change T.card ≤ _
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    change T.card ≤ _; simp [hn]

/-- Point-line incidence count. -/
def incidences (V : Finset Pt) (L : Finset Ln) : ℕ := ∑ l∈L, (pts V l).card

private theorem seg_clean {V : Finset Pt} (hix : Set.InjOn (fun p : Pt ↦ p.1) V) (L : Finset Ln) :
    Clean V (L.biUnion (segs V)) := by
  refine ⟨?_, hix, ?_⟩
  · intro e he; obtain ⟨l, _, he⟩ := Finset.mem_biUnion.mp he
    have ⟨h1,h2,h3,_⟩ := mem_segs.mp he
    exact ⟨(Finset.mem_filter.mp h1).1,(Finset.mem_filter.mp h2).1,h3⟩
  · intro e he p hp ha hy
    obtain ⟨l, _, he⟩ := Finset.mem_biUnion.mp he
    rw [eval_support he] at hy
    exact (mem_segs.mp he).2.2.2 p (Finset.mem_filter.mpr ⟨hp, hy.symm⟩) ha

private theorem n_crossings_le {V : Finset Pt} (hix : Set.InjOn (fun p : Pt ↦ p.1) V) (L : Finset Ln) :
    (crossings (L.biUnion (segs V))).card ≤ L.card ^ 2 := by
  classical
  let E := L.biUnion (segs V)
  have hc : Clean V E := seg_clean hix L
  let line (e : Ed) : Ln := (sl e, bias e)
  have hline {e} (he : e ∈ E) : line e ∈ L := by
    obtain ⟨l,hl,hE⟩ := Finset.mem_biUnion.mp he
    have ht (t : ℝ) := congrFun (eval_support hE) t
    have hb : bias e = l.2 := by simpa only [atX_affine,eval,zero_mul,zero_add] using ht 0
    have hs : sl e = l.1 := by simpa only [atX_affine,eval,one_mul,hb,add_left_inj] using ht 1
    exact (show line e = l from Prod.ext hs hb) ▸ hl
  have hsup {e f} (h : line e = line f) : atX e = atX f := by
    funext t; simp only [atX_affine, show sl e = sl f from congrArg Prod.fst h,
      show bias e = bias f from congrArg Prod.snd h]
  have hx : (crossings E).card ≤ (L ×ˢ L).card := by
    apply Finset.card_le_card_of_injOn (fun ef : Ed × Ed ↦ (line ef.1,line ef.2))
    · intro ef hef
      exact Finset.mem_product.mpr ⟨hline (mem_crossings.mp hef).1,hline (mem_crossings.mp hef).2.1⟩
    · intro ef hef gh hgh hh
      have ⟨he,hf,hn,hef⟩ := mem_crossings.mp hef
      have ⟨hg,hh',_,hgh⟩ := mem_crossings.mp hgh
      have h₁ := hsup (show line ef.1 = line gh.1 from congrArg Prod.fst hh)
      have h₂ := hsup (show line ef.2 = line gh.2 from congrArg Prod.snd hh)
      rcases crosses_iff.mp hef with ⟨t,ha,hb,ht⟩
      rcases crosses_iff.mp hgh with ⟨s,hc',hd,hs⟩
      have hts : t=s := by
        by_contra h
        exact hn (hc.eq_of_same he hf (two_touch h ht (h₁ ▸ h₂ ▸ hs)) ha hb)
      subst s
      exact Prod.ext (hc.eq_of_same he hg h₁ ha hc') (hc.eq_of_same hf hh' h₂ hb hd)
  exact hx.trans_eq (by simp [sq])

/-- Point-line incidence inequality (integer sampling parameter), Sharir–Szemerédi–Trotter
crossing-number argument. -/
theorem incidence_scaled' (V : Finset Pt) (L : Finset Ln) (hix : Set.InjOn (fun p : Pt ↦ p.1) V)
    (hv : 4 ≤ V.card) (s : ℕ) :
    incidences V L * (s+1)^2 ≤ L.card * (s+1)^2 + 3 * V.card * (s+1)^3 + L.card^2 := by
  have hh := sample_cross (seg_clean hix L) hv s
  have hc := n_crossings_le hix L
  have hVB : incidences V L ≤ (L.biUnion (segs V)).card + L.card := by
    have h := Finset.sum_le_sum (fun l (_ : l ∈ L) ↦ segs_card V l hix)
    simpa only [incidences, Finset.sum_add_distrib, ←Finset.card_biUnion (segs_disj V L), Finset.sum_const,
      smul_eq_mul, mul_one] using h
  calc
    _ ≤ ((L.biUnion (segs V)).card + L.card) * (s+1)^2 := Nat.mul_le_mul_right _ hVB
    _ ≤ _ := by rw [add_mul]; omega


/-- The straight-line incidence estimate does not require the abscissae of the points to be
 distinct.  Generically shear them until the sweep can be used. -/
theorem incidence_scaled (V : Finset Pt) (L : Finset Ln) (hv : 4 ≤ V.card) (s : ℕ) :
    incidences V L * (s+1)^2 ≤ L.card * (s+1)^2 + 3 * V.card * (s+1)^3 + L.card^2 := by
  classical
  let bp (e : Ed) := (e.2.1 - e.1.1) / (e.1.2 - e.2.2)
  let bl (l : Ln) := -1 / l.1
  obtain ⟨t, ht⟩ := ((V ×ˢ V).image bp ∪ L.image bl).exists_notMem
  let T (p : Pt) : Pt := (p.1 + t*p.2,p.2)
  let F (l : Ln) : Ln := (l.1/(1+t*l.1), l.2/(1+t*l.1))
  have hiT : Function.Injective T := by
    intro p q h
    have hp : p.2 = q.2 := by simpa only [T] using congrArg Prod.snd h
    exact Prod.ext (by simpa only [T,hp,add_left_inj] using congrArg Prod.fst h) hp
  have hix : Set.InjOn (fun p : Pt ↦ p.1) (V.image T) := by
    rintro _ hp _ hq h
    rcases Finset.mem_image.mp hp with ⟨p,hpv,rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q,hqv,rfl⟩
    change (T p).1 = (T q).1 at h
    by_cases hd : p.2 = q.2
    · exact Prod.ext h hd
    · exfalso
      apply ht; apply Finset.mem_union_left; refine Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hpv,hqv⟩,?_⟩
      change (q.1-p.1)/(p.2-q.2)=t; apply (div_eq_iff (sub_ne_zero.mpr hd)).mpr
      change p.1 + t*p.2 = q.1 + t*q.2 at h; linear_combination -h
  have hden (l) (hl : l ∈ L) : 1+t*l.1 ≠ 0 := by
    intro h
    have hn : l.1 ≠ 0 := fun h' ↦ by simp [h'] at h
    apply ht; apply Finset.mem_union_right; apply Finset.mem_image.mpr
    exact ⟨l,hl, (div_eq_iff hn).mpr (by linarith)⟩
  have hiF : Set.InjOn F L := by
    intro l hl m hm h
    have hs : l.1=m.1 := by
      have h' := congrArg Prod.fst h
      change l.1/(1+t*l.1) = m.1/(1+t*m.1) at h'
      have hh := (div_eq_div_iff (hden l hl) (hden m hm)).mp h'; linear_combination hh
    have h' := congrArg Prod.snd h
    change l.2/(1+t*l.1) = m.2/(1+t*m.1) at h'
    rw [hs, div_left_inj' (hden m hm)] at h'
    exact Prod.ext hs h'
  have hon (l) (hl : l ∈ L) (p : Pt) : onLine (F l) (T p) ↔ onLine l p := by
    change p.2 = (p.1 + t*p.2)*(l.1/(1+t*l.1))+ l.2/(1+t*l.1) ↔ p.2 = p.1*l.1 + l.2
    field_simp [hden l hl]
    constructor <;> intro h <;> linear_combination h
  have hcard : (V.image T).card = V.card := Finset.card_image_of_injective _ hiT
  have hI : incidences (V.image T) (L.image F) = incidences V L := by
    unfold incidences; rw [Finset.sum_image hiF]; apply Finset.sum_congr rfl
    intro l hl
    unfold pts; rw [Finset.filter_image,Finset.card_image_of_injective _ hiT]
    rw [Finset.filter_congr (fun p _ ↦ hon l hl p)]
  simpa only [hI, hcard, Finset.card_image_of_injOn hiF] using
    incidence_scaled' (V.image T) (L.image F) hix (hcard ▸ hv) s

/-- Number of `k`-rich points of an arrangement of lines: when `k≥12`,
`#V ≤ 288 #L/k + 288 #L²/k³`. -/
theorem rich_points (V : Finset Pt) (L : Finset Ln) (k : ℕ) (hk : 12 ≤ k)
    (hr : ∀ p∈V, k ≤ (L.filter fun l ↦ onLine l p).card) :
    V.card * k^3 ≤ 288*(L.card*k^2 + L.card^2) := by
  classical
  by_cases hv : 4 ≤ V.card
  · have hI : V.card * k ≤ incidences V L := by
      have hh := Finset.sum_le_sum hr
      simp only [Finset.sum_const, smul_eq_mul] at hh
      suffices (∑ p∈V, (L.filter fun l ↦ onLine l p).card) = incidences V L by rwa [←this]
      calc
        _ = ∑ p∈V, ∑ l∈L, if onLine l p then 1 else (0:ℕ) := by simp only [Finset.sum_boole, Nat.cast_id]
        _ = ∑ l∈L, ∑ p∈V, if onLine l p then 1 else (0:ℕ) := Finset.sum_comm
        _ = _ := by simp only [incidences,pts,Finset.sum_boole,Nat.cast_id]
    let r := k/6
    have hr1 : r-1+1=r := by dsimp [r]; omega
    have hsmall : 6*r ≤ k := by dsimp [r]; omega
    have hlarge : k ≤ 12*r := by dsimp [r]; omega
    have hs := incidence_scaled V L hv (r-1)
    rw [hr1] at hs
    have hh := (Nat.mul_le_mul_right (r^2) hI).trans hs
    have hsub := Nat.mul_le_mul_left (V.card*r^2) hsmall
    have hdouble : V.card*k*r^2 ≤ 2*L.card*r^2+2*L.card^2 := by nlinarith only [hh,hsub]
    have hbound : k^2 ≤ 144*r^2 := by nlinarith only [Nat.pow_le_pow_left hlarge 2]
    calc
      V.card*k^3 = (V.card*k)*k^2 := by ring
      _ ≤ (V.card*k)*(144*r^2) := Nat.mul_le_mul_left _ hbound
      _ = 144*(V.card*k*r^2) := by ring
      _ ≤ 144*(2*L.card*r^2+2*L.card^2) := Nat.mul_le_mul_left 144 hdouble
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left L.card (Nat.pow_le_pow_left (show r≤k by omega) 2)]
  · by_cases hn : V.Nonempty
    · obtain ⟨p,hp⟩ := hn
      have hl := (hr p hp).trans (Finset.card_filter_le _ _)
      have hv' : V.card ≤ 3 := by omega
      nlinarith only [Nat.mul_le_mul_right (k^3) hv', Nat.mul_le_mul_right (k^2) hl]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end ST4
#print axioms ST4.rich_points
