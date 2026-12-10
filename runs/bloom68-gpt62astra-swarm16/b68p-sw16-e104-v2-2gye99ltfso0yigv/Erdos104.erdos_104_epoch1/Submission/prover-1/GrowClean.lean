import Submission.RootPrep

/-! A prepared root and a field-membership color on its top tile. The arclength
fan at an old participating site is tested in the whole thinned family. The
light root bound pays for *all* discarded flags in each window. Only after
paying this bill and the mixed bill do we use the quadratic cap on the pure
marks to produce a linearly growing participating set. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos104.GrowClean
open GridMax RootPrep ExpandTile
variable {V E : Type*}

def slots (S : E → Finset V) (time : V → E → ℕ) (e : E) :=
  (S e).image fun v => (v, time v e)

private lemma in_tag {S : E → Finset V} (time : V → E → ℕ) {e : E} {v : V} (hv : v ∈ S e) (j : ℕ) :
    (v, time v e / 2^j) ∈ DominatedBins.labels (slots S time) j e :=
  mem_image.mpr ⟨_,mem_image.mpr ⟨v,hv,rfl⟩,rfl⟩

private lemma read_tag {S : E → Finset V} (time : V → E → ℕ) (H : Finset E) {j : ℕ} {v : V} {t : ℕ} {e : E}
    (h : e ∈ DominatedBins.hits (slots S time) H j (v,t/2^j)) :
    e ∈ H ∧ v ∈ S e ∧ Nat.dist (time v e) t ≤ 2^j := by
  obtain ⟨he,h⟩ := mem_filter.mp h
  obtain ⟨p,hp,hp'⟩ := mem_image.mp h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  obtain ⟨rfl,hdiv⟩ := Prod.mk.inj hp'
  exact ⟨he,hw,by
    have hlt := (Nat.div_eq_iff (Nat.two_pow_pos j)).mp hdiv
    have hlt' := (Nat.div_eq_iff (Nat.two_pow_pos j)).mp (show t / 2^j = t / 2^j from rfl)
    have hp := Nat.two_pow_pos j
    dsimp only [Prod.fst] at hlt ⊢; unfold Nat.dist; omega⟩

/-- Sum of fan sizes, with arbitrary real degree and bounded true mark support. -/
private lemma incidence_bill (W : Finset V) (F : Finset E) (S : E → Finset V) {c : ℝ} {N : ℕ}
    (cap : ∀ e ∈ F, (S e).card ≤ N)
    (deg : ∀ v ∈ W, c ≤ ((F.filter fun e => v ∈ S e).card:ℝ)) :
    c * W.card ≤ N * (F.card:ℝ) := by
  let r := fun (v:V) (e:E) => v ∈ S e
  have hd : c * W.card ≤ ∑ v ∈ W, ((bipartiteAbove r F v).card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_comm c,r,bipartiteAbove] using sum_le_sum (fun v hv => deg v hv)
  have hcap : (∑ v ∈ W, (bipartiteAbove r F v).card) ≤ F.card*N := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    refine (sum_le_card_nsmul F _ N (fun e he => ?_)).trans (by simp)
    exact (card_le_card (show bipartiteBelow r W e ⊆ S e from fun _ h => (mem_filter.mp h).2)).trans (cap e he)
  apply hd.trans
  rw [mul_comm (N:ℝ)]; exact_mod_cast hcap

variable {n C : ℕ} {K : ℝ} {D : Chart E V n C K}
    {ex : Finset E} {k R Q : ℕ} {L α γ β θ : ℝ}
    {P : Grid → Finset (Finset V)} {x : E}

/-- Error-free internal marks with all sites in the chosen predicate, in a radius window. -/
def pureRead (D : Chart E V n C K) (ex : Finset E) (Q : ℕ) (L : ℝ) (P : Grid → Finset (Finset V))
    (p : Grid) (A : Finset V) (color : V → Prop) (r : ℕ) :=
  internal (D.cleanRead ex Q L P p r) D.supp (A.filter color)

section Iteration
variable (g : RootGood D ex k R Q L α γ β θ P x) {A : Finset V}
    (hA : A ∈ P (tileId Q (D.loc x))) (color : V → Prop)
include g hA

private lemma step_bill (time : V → E → ℕ) (realizes : ∀ e ∈ D.H, ∀ v ∈ D.supp e, D.path v (time v e) = D.loc e)
    (arity : ∀ e ∈ D.H, (D.supp e).card ≤ 3) {j₀ J j : ℕ} {c : ℝ} (_hc : 0 ≤ c)
    (bad : DominatedBins.badMarks (slots D.supp time) D.H c j₀ J ⊆ ex)
    (hj : j ∈ Icc j₀ J) (hr : 2^(j+1) ≤ R) :
    (c*2^j)*((pureRead D ex Q L P (D.loc x) A color (2^j)).biUnion D.supp).card ≤
      3 * (((read (D.errors ex Q L P) D.loc (D.loc x) (2^(j+1))).card:ℝ) +
        (mixed (read D.H D.loc (D.loc x) (2^(j+1))) D.supp color).card +
        (pureRead D ex Q L P (D.loc x) A color (2^(j+1))).card) := by
  let p := D.loc x
  let pur := pureRead D ex Q L P p A color
  let W := (pur (2^j)).biUnion D.supp
  let r := 2^j
  let s := 2^(j+1)
  let Er := D.H ∩ read (D.errors ex Q L P) D.loc p s
  let M := mixed (read D.H D.loc p s) D.supp color
  let Z := Er ∪ M ∪ pur s
  have deg : ∀ v ∈ W, c*(2:ℝ)^j ≤ ((Z.filter fun e => v ∈ D.supp e).card:ℝ) := by
    intro v hv
    obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
    obtain ⟨hclean,hov⟩ := mem_internal.mp he
    obtain ⟨hH,hex,_,hbox⟩ := D.mem_cleanRead.mp hclean
    have hvA := mem_filter.mp (hov hve)
    let b := (v, time v e / 2^j)
    have hbin := bin_load_of_not_exception (slots D.supp time) bad hH hex hj (in_tag time hve j)
    refine hbin.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro e' he'
    obtain ⟨hH',hv',hdist⟩ := read_tag time D.H he'
    have hstep := D.lip v (D.genuine e hH v hve).1 (time v e') (time v e)
    rw [realizes e hH v hve,realizes e' hH' v hv',sep_comm] at hstep
    have hbox' : D.loc e' ∈ box p s := mem_box.mpr <| (triangle p (D.loc e) _).trans
      ((Nat.add_le_add (mem_box.mp hbox) (hstep.trans hdist)).trans_eq (by simp only [s,pow_succ]; omega))
    have hread : e' ∈ read D.H D.loc p s := mem_filter.mpr ⟨hH',hbox'⟩
    refine mem_filter.mpr ⟨?_, hv'⟩
    by_cases herr : e' ∈ D.errors ex Q L P
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hH',mem_filter.mpr ⟨herr,hbox'⟩⟩))
    have hc' : e' ∈ D.cleanRead ex Q L P p s := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hH',herr⟩,hbox'⟩
    by_cases hm : e' ∈ M
    · exact mem_union_left _ (mem_union_right _ hm)
    apply mem_union_right; apply mem_internal.mpr; refine ⟨hc',?_⟩
    intro w hw
    have hcolor : color w := by
      by_contra hn; exact hm (mem_mixed.mpr ⟨hread,⟨v,hv',hvA.2⟩,w,hw,hn⟩)
    exact mem_filter.mpr ⟨g.stays hr hc' hA hvA.1 hv' hw,hcolor⟩
  have subZ : Z ⊆ D.H := by
    intro e he
    rcases mem_union.mp he with he | he
    · rcases mem_union.mp he with he|he
      · exact (mem_inter.mp he).1
      · exact (mem_filter.mp (mem_mixed.mp he).1).1
    · exact (D.mem_cleanRead.mp (mem_internal.mp he).1).1
  have hz := incidence_bill W Z D.supp (fun e he => arity e (subZ he)) deg
  have hcount : Z.card ≤ (read (D.errors ex Q L P) D.loc p s).card + M.card + (pur s).card :=
    (card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add_right (card_le_card inter_subset_right) _)) _)
  push_cast at hz; exact hz.trans (by exact_mod_cast Nat.mul_le_mul_left 3 hcount)

/-- One scale expansion, quantitative only in a *local fraction* for the exceptional
and mixed counts; no decay rate of the global mixed estimate enters the induction. -/
private lemma grow (time : V → E → ℕ) (realizes : ∀ e ∈ D.H, ∀ v ∈ D.supp e, D.path v (time v e) = D.loc e)
    (arity : ∀ e ∈ D.H, (D.supp e).card ≤ 3) {j₀ J j : ℕ} {a c : ℝ}
    (hc : 0 ≤ c) (_ha : 0 < a) (hK : 0 < K) (num : 24*θ+12*K*a^2 ≤ a*c)
    (bad : DominatedBins.badMarks (slots D.supp time) D.H c j₀ J ⊆ ex)
    (hj : j ∈ Icc j₀ J) (hr : 2^(j+1) ≤ R)
    (mixedCap : ((mixed (read D.H D.loc (D.loc x) (2^(j+1))) D.supp color).card:ℝ) ≤ θ*(2^(j+1):ℕ)^2)
    (init : a*2^j ≤ ((pureRead D ex Q L P (D.loc x) A color (2^j)).biUnion D.supp).card) :
    a*2^(j+1) ≤ ((pureRead D ex Q L P (D.loc x) A color (2^(j+1))).biUnion D.supp).card := by
  let r : ℝ := 2^j
  let pur := pureRead D ex Q L P (D.loc x) A color
  let W := (pur (2^(j+1))).biUnion D.supp
  have hcap : ((pur (2^(j+1))).card:ℝ) ≤ K*(W.card:ℝ)^2 :=
    D.cap.participants (fun _ he => (D.mem_cleanRead.mp (mem_internal.mp he).1).1)
      (fun e he v hv => (D.genuine e (D.mem_cleanRead.mp (mem_internal.mp he).1).1 v hv).1)
  have h := step_bill g hA color time realizes arity hc bad hj hr
  have hb := g.light (2^(j+1)) (Nat.two_pow_pos _)
  have hm := mixedCap
  push_cast at hb hm
  change _ ≤ 3*(_ + _ + ((pur _).card:ℝ)) at h
  change a*r ≤ _ at init
  change c*r*_ ≤ _ at h
  have hlow := mul_le_mul_of_nonneg_left init (show 0≤c*r by dsimp [r]; positivity)
  rw [pow_succ (2:ℝ)] at hb hm ⊢
  change a*(r*2) ≤ (W.card:ℝ)
  by_contra! hn
  have hs : (W.card:ℝ)^2 < (a*(r*2))^2 := by apply sq_lt_sq' <;> linarith only [hn,(Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)]
  have hh := mul_lt_mul_of_pos_left hs hK
  have hp := mul_le_mul_of_nonneg_right num (sq_nonneg r)
  change _ ≤ θ*(r*2)^2 at hb hm
  nlinarith only [h,hb,hm,hlow,hcap,hh,hp]

end Iteration

/-- The sites marked in the bottom window; a single fixed seed dictionary will
contain all their original Cartesian coordinates. -/
def seed (D : Chart E V n C K) (p : Grid) (r : ℕ) := (read D.H D.loc p r).biUnion D.supp

/-- Finite all-scale propagation and retention of the bottom participants. The field-
membership predicate is not required to be internal outside this finite tile. The
`mixedCap` bounds at later levels are global sparse-cut estimates on the indicated
local, linearly many sites, not assumptions on individual old vertices. -/
theorem capture {s J lo B : ℕ} {a c κ : ℝ} (g : RootGood D ex (2^s) (2^J) Q L α γ β θ P x)
    (hs : lo ≤ s) (hJ : s ≤ J) (hQ : Q = B*2^J) (hB : 0 < B)
    (ha : 0 < a) (hc : 0 ≤ c) (hK : 0 < K) (hL : 0 < L) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hβθ : θ < β) (startSize : a ≤ Real.sqrt ((β-θ)*γ/(K*L))) (num : 24*θ+12*K*a^2 ≤ a*c)
    (large : 2 ≤ γ*(Q:ℝ)) (hk : κ = α*γ/4)
    (color : V → Prop) (base : ∀ v ∈ seed D (D.loc x) (2^s), color v)
    (time : V → E → ℕ) (realizes : ∀ e ∈ D.H, ∀ v ∈ D.supp e, D.path v (time v e) = D.loc e)
    (arity : ∀ e ∈ D.H, (D.supp e).card ≤ 3)
    (pair : ∀ v ∈ D.sites, ∀ w ∈ D.sites, w ≠ v → ((pairMarks D.H D.supp v w).card : ℝ) ≤ 2)
    (bad : DominatedBins.badMarks (slots D.supp time) D.H c lo J ⊆ ex)
    (mix : ∀ j ∈ Icc s J, ((mixed (read D.H D.loc (D.loc x) (2^j)) D.supp color).card:ℝ) ≤ θ*(2:ℝ)^(2*j))
    (topMix : ((mixed (D.tile Q (tileId Q (D.loc x))) D.supp color).card : ℝ) ≤
      (α*(a/B)*(κ/2))*(Q:ℝ)^2) :
    ∃ T ⊆ D.participants Q (tileId Q (D.loc x)),
      a*(2:ℝ)^s ≤ (T ∩ seed D (D.loc x) (2^s)).card ∧
      a*(2:ℝ)^J ≤ T.card ∧
      (∀ v ∈ T, color v) ∧
      ∀ v ∈ T, κ*Q ≤ (incident (D.tile Q (tileId Q (D.loc x))) D.supp T v).card := by
  let p := D.loc x
  obtain ⟨A,hA,_,hb⟩ := g.bottom_piece hβθ hγ hL hK
  let pur := pureRead D ex Q L P p A color
  let part (j : ℕ) := (pur (2^j)).biUnion D.supp
  let T := A.filter color
  have subA := g.blocks.sub A hA
  have withinT : ∀ j, part j ⊆ T := by
    intro j v hv; obtain ⟨e,he,hv'⟩ := mem_biUnion.mp hv; exact (mem_internal.mp he).2 hv'
  have inSeed {e : E} (he : e ∈ D.cleanRead ex Q L P p (2^s)) : D.supp e ⊆ seed D p (2^s) := by
    intro v hv
    obtain ⟨he,_,_,hb'⟩ := D.mem_cleanRead.mp he
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hb'⟩,hv⟩
  have inBase : part s ⊆ seed D p (2^s) := by
    intro v hv; obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv; exact inSeed (mem_internal.mp he).1 hv
  have equiv : internal (D.cleanRead ex Q L P p (2^s)) D.supp A = pur (2^s) := by
    ext e
    constructor
    · intro he; obtain ⟨he,hs'⟩ := mem_internal.mp he
      exact mem_internal.mpr ⟨he,fun v hv => mem_filter.mpr ⟨hs' hv,base v (inSeed he hv)⟩⟩
    · intro he; obtain ⟨he,hs'⟩ := mem_internal.mp he
      exact mem_internal.mpr ⟨he,hs'.trans (filter_subset ..)⟩
  rw [← show p = D.loc x from rfl, equiv] at hb
  push_cast at hb
  have hinit : a*(2:ℝ)^s ≤ (part s).card := (mul_le_mul_of_nonneg_right startSize (by positivity)).trans hb
  have all (j : ℕ) (hjs : s ≤ j) (hjJ : j ≤ J) : a*(2:ℝ)^j ≤ (part j).card := by
    induction j, hjs using Nat.le_induction with
    | base => exact hinit
    | succ j hsj ih =>
      have hm := mix (j+1) (mem_Icc.mpr ⟨by omega,hjJ⟩)
      have he : (2:ℝ)^(2*(j+1)) = ((2^(j+1):ℕ):ℝ)^2 := by push_cast; rw [Nat.mul_comm 2, pow_mul]
      rw [he] at hm
      exact grow g hA color time realizes arity hc ha hK num bad (mem_Icc.mpr ⟨hs.trans hsj,by omega⟩)
        (Nat.pow_le_pow_right (by decide) hjJ) hm (ih (by omega))
  have htop := (all J hJ le_rfl).trans (Nat.cast_le.mpr (card_le_card (withinT J)))
  have hcut := (g.blocks.expands A hA).color_cut color
  have hmixsub : mixed (internal (D.tile Q (tileId Q p)) D.supp A) D.supp color ⊆
      mixed (D.tile Q (tileId Q p)) D.supp color := by
    intro e he; obtain ⟨he,hy,hn⟩ := mem_mixed.mp he; exact mem_mixed.mpr ⟨(mem_internal.mp he).1,hy,hn⟩
  have houtbound := (hcut.trans (Nat.cast_le.mpr (card_le_card hmixsub))).trans topMix
  let out := (A.filter fun v => ¬color v).card
  change α*T.card*(out:ℝ) ≤ _ at houtbound
  have hQpos : (0:ℝ)<Q := by rw [hQ,Nat.cast_mul]; positivity
  have hBpos : (0:ℝ)<B := by exact_mod_cast hB
  have hr : (a/B)*(Q:ℝ) = a*2^J := by rw [hQ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; field_simp
  have hscale : α*(a/B*(Q:ℝ))*(out:ℝ) ≤ α*(T.card:ℝ)*out := by
    gcongr; simpa only [hr] using htop
  have ho : (out:ℝ) ≤ κ*(Q:ℝ)/2 := by
    apply le_of_mul_le_mul_left (a:=α*(a/B*(Q:ℝ))) _ (by positivity)
    exact (hscale.trans houtbound).trans_eq (by ring)
  have hT : T ⊆ D.participants Q (tileId Q p) := (filter_subset ..).trans subA
  refine ⟨T,hT,hinit.trans (Nat.cast_le.mpr (card_le_card (fun v hv => mem_inter.mpr ⟨withinT s hv,inBase hv⟩))),
    htop,fun _ hv => (mem_filter.mp hv).2,?_⟩
  intro v hv
  have hsupp : D.participants Q (tileId Q p) ⊆ D.sites := by
    intro w hw; obtain ⟨e,he,hw'⟩ := mem_biUnion.mp hw
    exact (D.genuine e (mem_filter.mp he).1 w hw').1
  have pairs : ∀ w ∈ A, w ≠ v → ((pairMarks (D.tile Q (tileId Q p)) D.supp v w).card:ℝ) ≤ 2 := by
    intro w hw ne
    exact (Nat.cast_le.mpr (card_le_card (show pairMarks (D.tile Q (tileId Q p)) _ _ _ ⊆
      pairMarks D.H D.supp v w from fun _ he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩))).trans
      (pair v (hsupp (hT hv)) w (hsupp (subA hw)) ne)
  obtain ⟨hvA,hcv⟩ := mem_filter.mp hv
  have hdeg := (g.blocks.expands A hA).min_degree_pure color hvA hcv pairs
  change α*((A.card:ℝ)-1)-2*out ≤ _ at hdeg
  have hlarge := g.blocks.large A hA
  have he : γ*(Q:ℝ)/2 ≤ (A.card:ℝ)-1 := by linarith
  apply le_trans _ hdeg
  have hm := mul_le_mul_of_nonneg_left he hα.le
  rw [hk] at ho ⊢; nlinarith only [hm,ho]

end Erdos104.GrowClean
