import FormalConjecturesUtil

/-! # A polynomial-partition proof of planar point–line incidences

The only specialized external input is a strict-sign
polynomial partition of the planar points, supplied by HamPartition. -/
namespace Erdos1083.PlanarST
open Finset MvPolynomial Classical
open scoped Polynomial

abbrev Point := Fin 2 → ℝ
abbrev Line := ℝ × ℝ
abbrev BiPoly := MvPolynomial (Fin 2) ℝ

def lineY (l : Line) (t : ℝ) := l.1 * t + l.2
def graphPoint (l : Line) (t : ℝ) : Point := ![t, lineY l t]
def On (x : Point) (l : Line) : Prop := x 1 = lineY l (x 0)

private theorem point_eta (x : Point) : ![x 0,x 1] = x := by ext i; fin_cases i <;> rfl

private theorem on_graph {x : Point} {l : Line} (hx : On x l) : graphPoint l (x 0) = x := by
  rw [graphPoint, ← hx]; exact point_eta x

private theorem eq_line_of_two {a b : Point} {l k : Line} (hab : a ≠ b)
    (ha : On a l) (hb : On b l) (h'a : On a k) (h'b : On b k) : l = k := by
  have h0 : a 0 ≠ b 0 := fun he => hab (by rw [← on_graph ha, he, on_graph hb])
  have hx : l.1 = k.1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (l.1-k.1)*(a 0-b 0)=0 by
      dsimp [On, lineY] at ha hb h'a h'b; linarith only [ha,hb,h'a,h'b])).resolve_right
    exact sub_ne_zero.mpr h0
  exact Prod.ext hx (by have e := ha.symm.trans h'a; simpa [lineY,hx] using e)

/-- Ring homomorphism restricting a bivariate polynomial to an affine parametrization. -/
noncomputable def traceHom (v : Fin 2 → Polynomial ℝ) : BiPoly →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C v

private theorem trace_eval (v : Fin 2 → Polynomial ℝ) (f : BiPoly) (t : ℝ) :
    ((traceHom v) f).eval t = eval (fun i => (v i).eval t) f := by
  rw [traceHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.polynomial_eval_eval₂]
  have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext r; simp
  rw [h, eval₂_id]

private theorem trace_degree (v : Fin 2 → Polynomial ℝ) (hv : ∀ i, (v i).natDegree ≤ 1)
    (f : BiPoly) : ((traceHom v) f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  change (eval₂ Polynomial.C v (monomial a (f.coeff a))).natDegree ≤ _
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (by simp)]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (v i ^ a i).natDegree ≤ ∑ i, a i := Finset.sum_le_sum fun i _ =>
            (Polynomial.natDegree_pow_le_of_le _ (hv i)).trans (by simp)
       _ ≤ f.totalDegree := by
            have h := Finset.le_sup (f := fun a : Fin 2 →₀ ℕ => a.sum fun _ k => k) ha
            simpa [totalDegree, Finsupp.sum_fintype] using h

noncomputable def linePolys (l : Line) : Fin 2 → Polynomial ℝ :=
  ![Polynomial.X, Polynomial.C l.1 * Polynomial.X + Polynomial.C l.2]

private theorem linePolys_deg (l : Line) : ∀ i, (linePolys l i).natDegree ≤ 1 := by
  intro i; fin_cases i
  · simp [linePolys]
  · change (Polynomial.C l.1 * Polynomial.X + Polynomial.C l.2).natDegree ≤ 1
    exact (Polynomial.natDegree_add_le ..).trans (max_le ((Polynomial.natDegree_C_mul_le ..).trans
      Polynomial.natDegree_X_le) (by simp))

theorem linePolys_eval (l : Line) (t : ℝ) :
    (fun i => (linePolys l i).eval t) = graphPoint l t := by
  ext i; fin_cases i <;> simp [linePolys, graphPoint, lineY]


open Filter

private theorem lineY_eventually_inj (L : Finset Line) :
    ∀ᶠ t : ℝ in cofinite, Set.InjOn (fun l => lineY l t) (L : Set Line) := by
  classical
  have h (l k : Line) : ∀ᶠ t : ℝ in cofinite, lineY l t = lineY k t → l = k := by
    by_cases H : l = k
    · exact .of_forall fun _ _ => H
    have hz : {t : ℝ | lineY l t = lineY k t}.Subsingleton := by
      intro a ha b hb
      by_contra! hne
      apply H
      exact eq_line_of_two (a := graphPoint l a) (b := graphPoint l b)
        (fun he => hne (congrFun he 0)) rfl rfl ha hb
    filter_upwards [hz.finite.eventually_cofinite_notMem] with t ht
    exact fun he => (ht he).elim
  filter_upwards [L.eventually_all.mpr (fun l _ => L.eventually_all.mpr (fun k _ => h l k))] with t ht
  exact fun _ ha _ hb => ht _ ha _ hb

/-- At most `deg f` distinct nonvertical lines on a nonzero plane curve. -/
theorem card_contained (L : Finset Line) (F : BiPoly) (hF : F ≠ 0)
    (h : ∀ l ∈ L, traceHom (linePolys l) F = 0) : L.card ≤ F.totalDegree := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, eval x F ≠ 0 := by
    by_contra! h0; apply hF; apply MvPolynomial.funext; simpa using h0
  let u : Fin 2 → Polynomial ℝ := ![Polynomial.X, Polynomial.C (x 1)]
  have hu : traceHom u F ≠ 0 := by
    intro e; apply hx
    have h := congrArg (Polynomial.eval (x 0)) e
    rw [trace_eval] at h
    have he : (fun i => (u i).eval (x 0)) = x := by ext i; fin_cases i <;> simp [u]
    simpa [he] using h
  obtain ⟨t, hti, htv⟩ := ((lineY_eventually_inj L).and
    (Polynomial.finite_setOfPred_isRoot hu).eventually_cofinite_notMem).exists
  let v : Fin 2 → Polynomial ℝ := ![Polynomial.C t, Polynomial.X]
  have hev (s : ℝ) : (fun i => (v i).eval s) = ![t,s] := by ext i; fin_cases i <;> simp [v]
  have hn : traceHom v F ≠ 0 := by
    intro hz; apply htv
    change (traceHom u F).eval t = 0
    have e := congrArg (Polynomial.eval (x 1)) hz
    rw [trace_eval, hev, Polynomial.eval_zero] at e
    have he : (fun i => (u i).eval t) = ![t,x 1] := by ext i; fin_cases i <;> simp [u]
    rwa [trace_eval, he]
  refine (card_le_card_of_injOn (fun l => lineY l t) (t := (traceHom v F).roots.toFinset)
    (fun l hl => ?_) hti).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (trace_degree v ?_ F)))
  · simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot]
    rw [trace_eval, hev]
    have e := congrArg (Polynomial.eval t) (h l hl)
    simpa only [trace_eval, linePolys_eval, graphPoint, Polynomial.eval_zero] using e
  · intro i; fin_cases i <;> simp [v]

noncomputable def rootRank (p : Polynomial ℝ) (t : ℝ) := (p.roots.toFinset.filter (· < t)).card

private theorem rank_strict {x y z : ℝ} {p : Polynomial ℝ} (hxz : x < z) (hzy : z < y)
    (hz : z ∈ p.roots) : rootRank p x < rootRank p y := by
  classical
  apply card_lt_card
  apply (ssubset_iff_of_subset (show {t ∈ p.roots.toFinset | t < x} ⊆ {t ∈ p.roots.toFinset | t < y} from fun t ht => by obtain ⟨h, h'⟩ := mem_filter.mp ht; exact mem_filter.mpr ⟨h, lt_trans h' (lt_trans hxz hzy)⟩)).mpr
  exact ⟨z, mem_filter.mpr ⟨by simpa using hz, hzy⟩, fun hg => lt_asymm (mem_filter.mp hg).2 hxz⟩

def Nonwall {ι : Type*} (p : ι → BiPoly) (x : Point) := ∀ i, eval x (p i) ≠ 0
noncomputable def signature {ι : Type*} (p : ι → BiPoly) (x : Point) : ι → Bool :=
  fun i => decide (0 < eval x (p i))

private theorem rank_same_sign {ι : Type*} [Fintype ι] (p : ι → BiPoly) (l : Line)
    {a b : Point} (ha : On a l) (hb : On b l) (ha' : Nonwall p a) (hb' : Nonwall p b)
    (hn : traceHom (linePolys l) (∏ i, p i) ≠ 0)
    (hr : rootRank (traceHom (linePolys l) (∏ i, p i)) (a 0) =
      rootRank (traceHom (linePolys l) (∏ i, p i)) (b 0)) : signature p a = signature p b := by
  classical
  let q (i : ι) := traceHom (linePolys l) (p i)
  have he (i : ι) (t : ℝ) : (q i).eval t = eval (graphPoint l t) (p i) := by
    simp only [q, trace_eval, linePolys_eval]
  have aux (x y : ℝ) (hxy : x < y) (hr' : rootRank (traceHom (linePolys l) (∏ i, p i)) x =
      rootRank (traceHom (linePolys l) (∏ i, p i)) y) (i : ι)
      (hnx : (q i).eval x ≠ 0) (hny : (q i).eval y ≠ 0) :
      (0 < (q i).eval x) ↔ 0 < (q i).eval y := by
    have hnot : ¬ ∃ z ∈ Set.Ioo x y, (q i).eval z = 0 := by
      rintro ⟨z, hz, hez⟩
      apply hr'.not_lt (rank_strict hz.1 hz.2 ((Polynomial.mem_roots hn).mpr ?_))
      change Polynomial.eval z (traceHom _ _) = 0
      rw [trace_eval, linePolys_eval, map_prod]
      exact Finset.prod_eq_zero (mem_univ i) (by rwa [he] at hez)
    constructor
    · intro hx; by_contra! hy
      apply hnot; exact intermediate_value_Ioo' hxy.le (q i).continuous.continuousOn
        ⟨lt_of_le_of_ne hy hny,hx⟩
    · intro hy; by_contra! hx
      apply hnot; exact intermediate_value_Ioo hxy.le (q i).continuous.continuousOn
        ⟨lt_of_le_of_ne hx hnx,hy⟩
  funext i
  change decide _ = decide _
  apply decide_eq_decide.mpr
  have heA := he i (a 0); rw [on_graph ha] at heA
  have heB := he i (b 0); rw [on_graph hb] at heB
  rw [← heA, ← heB]
  have h1 : (q i).eval (a 0) ≠ 0 := heA ▸ ha' i
  have h2 : (q i).eval (b 0) ≠ 0 := heB ▸ hb' i
  rcases lt_trichotomy (a 0) (b 0) with hh|hh|hh
  · exact aux _ _ hh hr _ h1 h2
  · rw [hh]
  · exact (aux _ _ hh hr.symm _ h2 h1).symm


private theorem card_image_le_of_refines {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ A, ∀ b ∈ A, f a = f b → g a = g b) : (A.image g).card ≤ (A.image f).card := by
  classical
  apply Finset.card_le_card_of_forall_subsingleton (fun y z => ∃ x ∈ A, g x = y ∧ f x = z)
  · rintro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨f x, mem_image_of_mem _ hx, x, hx, rfl, rfl⟩
  · intro z _ y hy y' hy'
    obtain ⟨_, x, hx, rfl, hx'⟩ := hy
    obtain ⟨_, w, hw, rfl, hw'⟩ := hy'
    exact h _ hx _ hw (hx'.trans hw'.symm)

/-- A noncontained line realizes at most `1+deg` strict sign patterns. -/
theorem card_signatures_line {ι : Type*} [Fintype ι] [DecidableEq (ι → Bool)]
    (p : ι → BiPoly) (l : Line) (S : Finset Point) (h : ∀ x ∈ S, On x l ∧ Nonwall p x)
    (hn : traceHom (linePolys l) (∏ i, p i) ≠ 0) :
    (S.image (signature p)).card ≤ (∏ i, p i).totalDegree + 1 := by
  classical
  let f := traceHom (linePolys l) (∏ i, p i)
  refine (card_image_le_of_refines S (fun x => rootRank f (x 0)) (signature p)
    (fun a ha b hb => rank_same_sign p l (h a ha).1 (h b hb).1 (h a ha).2 (h b hb).2 hn)).trans ?_
  suffices S.image (fun x => rootRank f (x 0)) ⊆ range ((∏ i, p i).totalDegree + 1) by
    simpa only [card_range] using card_le_card this
  intro k hk
  obtain ⟨x,_,rfl⟩ := mem_image.mp hk
  apply mem_range.mpr; apply Nat.lt_succ_of_le
  exact (card_filter_le ..).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (trace_degree _ (linePolys_deg _) _)))

/-- Point-family incidence floor, given that distinct points determine at most one object. -/
theorem pair_floor {α β : Type*} (S : Finset α) (L : Finset β) (g : β → Finset α)
    (sub : ∀ l ∈ L, g l ⊆ S)
    (uniq : ∀ l ∈ L, ∀ k ∈ L, ∀ a ∈ g l, ∀ b ∈ g l, a ≠ b → a ∈ g k → b ∈ g k → l = k) :
    (∑ l ∈ L, (g l).card) ≤ (L.filter fun l => (g l).Nonempty).card + S.card ^ 2 := by
  classical
  have hh (T : Finset α) : T.card ≤ (if T.Nonempty then 1 else 0) + T.offDiag.card := by
    rw [offDiag_card]; split_ifs with h
    · have h0 := h.card_pos
      cases hu : T.card with
      | zero => omega
      | succ u => cases u <;> (simp [Nat.mul_add,Nat.add_mul]; try omega)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hd : (L : Set β).PairwiseDisjoint fun l => (g l).offDiag := by
    intro l hl k hk hlk
    exact disjoint_left.mpr fun {v} hv h' => hlk (uniq l hl k hk _ (mem_offDiag.mp hv).1 _
      (mem_offDiag.mp hv).2.1 (mem_offDiag.mp hv).2.2 (mem_offDiag.mp h').1 (mem_offDiag.mp h').2.1)
  have hyp : L.biUnion (fun l => (g l).offDiag) ⊆ S ×ˢ S := by
    intro v hv
    obtain ⟨l, hl, hv⟩ := mem_biUnion.mp hv
    exact mem_product.mpr ⟨sub l hl (mem_offDiag.mp hv).1, sub l hl (mem_offDiag.mp hv).2.1⟩
  calc ∑ l ∈ L, (g l).card ≤ ∑ l ∈ L, ((if (g l).Nonempty then 1 else 0) + (g l).offDiag.card) :=
            sum_le_sum fun l _ => hh _
       _ ≤ _ := by rw [sum_add_distrib, sum_boole, ← card_biUnion hd]
                   exact Nat.add_le_add_left ((card_le_card hyp).trans (by simp [pow_two])) _

noncomputable def incident (P : Finset Point) (l : Line) : Finset Point := by
  classical exact P.filter (fun x => On x l)
@[simp] theorem mem_incident {P : Finset Point} {l : Line} {x : Point} :
    x ∈ incident P l ↔ x ∈ P ∧ On x l := by classical simp [incident]
noncomputable def incidence (P : Finset Point) (L : Finset Line) := ∑ l ∈ L, (incident P l).card

private theorem incidence_dual (P : Finset Point) (L : Finset Line) :
    incidence P L = ∑ x ∈ P, (L.filter fun l => On x l).card := by
  classical
  simp only [incidence, incident, card_filter]; rw [sum_comm]

private theorem incidence_crude (P : Finset Point) (L : Finset Line) :
    incidence P L ≤ P.card + L.card ^ 2 := by
  classical
  rw [incidence_dual]
  apply (pair_floor L P (fun x => L.filter fun l => On x l) (fun _ _ => filter_subset ..) ?_).trans
    (Nat.add_le_add_right (card_filter_le ..) _)
  intro a _ b _ l hl k hk hlk hl' hk'
  by_contra! he
  apply hlk (eq_line_of_two he (mem_filter.mp hl).2 (mem_filter.mp hl').2
    (mem_filter.mp hk).2 (mem_filter.mp hk').2)


private theorem zero_hits {ι : Type*} [Fintype ι] (p : ι → BiPoly) (l : Line) (P : Finset Point)
    (hn : traceHom (linePolys l) (∏ i, p i) ≠ 0) :
    ((incident P l).filter (fun x => ¬ Nonwall p x)).card ≤ (∏ i, p i).totalDegree := by
  classical
  let f := traceHom (linePolys l) (∏ i, p i)
  apply (card_le_card_of_injOn (fun x : Point => x 0) (t := f.roots.toFinset) ?_ ?_).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (trace_degree (linePolys l) (linePolys_deg l) _)))
  · intro x hx
    obtain ⟨hI, hw⟩ := mem_filter.mp hx
    have hg := on_graph (mem_incident.mp hI).2
    change x 0 ∈ f.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (show f ≠ 0 from hn)]
    change _ = (0 : ℝ)
    dsimp only [f]; rw [trace_eval, linePolys_eval, hg, map_prod]
    by_contra hpos; exact hw (fun i => prod_ne_zero_iff.mp hpos i (mem_univ i))
  · intro a ha b hb he
    change a 0 = b 0 at he
    rw [← on_graph (mem_incident.mp (mem_filter.mp ha).1).2, he,
      on_graph (mem_incident.mp (mem_filter.mp hb).1).2]

/-- Incidences for points colored by the cells of a partition.  Only
nonempty colors on each line count toward the linear term. -/
theorem incidence_colored {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Finset Point) (L : Finset Line) (color : Point → κ) (b k : ℕ)
    (hc : ∀ j, (P.filter (fun x => color x = j)).card ≤ b)
    (hits : ∀ l ∈ L, ((incident P l).image color).card ≤ k) :
    incidence P L ≤ L.card * k + P.card * b := by
  classical
  let C (j) := P.filter (fun x => color x = j)
  have hdecomp (l : Line) : (incident P l).card = ∑ j, (incident (C j) l).card := by
    convert card_eq_sum_card_fiberwise (s := incident P l) (t := univ) (f := color)
        (fun _ _ => mem_univ _) using 1
    congr 1; funext j; congr 1; ext x
    simp [C, and_left_comm, and_comm]
  have h1 (j : κ) : (∑ l ∈ L, (incident (C j) l).card) ≤
      (∑ l ∈ L, if j ∈ (incident P l).image color then 1 else 0) + (C j).card ^ 2 := by
    have hh := pair_floor (C j) L (incident (C j)) (fun l _ => filter_subset ..)
      (fun l _ k _ a ha b hb hn h'a h'b =>
        eq_line_of_two hn (mem_incident.mp ha).2 (mem_incident.mp hb).2
          (mem_incident.mp h'a).2 (mem_incident.mp h'b).2)
    apply hh.trans
    rw [sum_boole]; apply Nat.add_le_add_right; apply card_le_card
    intro l hl
    obtain ⟨hl, x, hx⟩ := mem_filter.mp hl
    obtain ⟨hxC,hxO⟩ := mem_incident.mp hx
    exact mem_filter.mpr ⟨hl,mem_image.mpr ⟨x,mem_incident.mpr ⟨(mem_filter.mp hxC).1,hxO⟩,
      (mem_filter.mp hxC).2⟩⟩
  have h2 : (∑ j, ∑ l ∈ L, if j ∈ (incident P l).image color then 1 else 0) ≤ L.card*k := by
    rw [sum_comm]
    calc (∑ l ∈ L, ∑ j, if j ∈ (incident P l).image color then 1 else 0)
            = ∑ l ∈ L, ((incident P l).image color).card := by
              apply sum_congr rfl; intro l _; simp only [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
         _ ≤ ∑ _ ∈ L, k := sum_le_sum hits
         _ = _ := by simp
  have h3 : (∑ j, (C j).card ^ 2) ≤ P.card*b := by
    calc ∑ j, (C j).card ^ 2 ≤ ∑ j, (C j).card*b :=
            sum_le_sum fun j _ => by rw [sq]; gcongr; exact hc j
         _ = P.card*b := by
            rw [← sum_mul]; congr 1
            exact (card_eq_sum_card_fiberwise (s := P) (t := univ) (f := color) (fun _ _ => mem_univ _)).symm
  rw [incidence, show (fun l => (incident P l).card) = (fun l => ∑ j, (incident (C j) l).card) from funext hdecomp,
    sum_comm]
  apply (sum_le_sum (fun j _ => h1 j)).trans; rw [sum_add_distrib]; exact Nat.add_le_add h2 h3

/-- The specialized planar polynomial ham-sandwich partition statement. -/
def Partition2D : Prop := ∀ (P : Finset Point) (r : ℕ),
    ∃ p : Fin (r*2) → BiPoly, (∀ i, p i ≠ 0) ∧ (∑ i, (p i).totalDegree) ≤ 8 * 2^r ∧
      ∀ b, (2^r)^2 * (P.filter (fun x => Nonwall p x ∧ signature p x = b)).card ≤ P.card

/-- The integer partition-parameter form of the planar incidence theorem. -/
theorem partitionParameterBound (hp : Partition2D) (P : Finset Point) (L : Finset Line) (r : ℕ) :
    incidence P L ≤ P.card + (24 * 2^r + 1) * L.card + P.card * (P.card / (2^r)^2) := by
  classical
  obtain ⟨p, hne, hdeg, hparts⟩ := hp P r
  let F := ∏ i, p i
  have Fne : F ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hne i)
  have Fdeg : F.totalDegree ≤ 8*2^r := (totalDegree_finsetProd _ _).trans hdeg
  let contained (l : Line) := traceHom (linePolys l) F = 0
  let L₀ := L.filter contained
  let L₁ := L.filter fun l => ¬ contained l
  let P₁ := P.filter (Nonwall p)
  have L₀size : L₀.card ≤ F.totalDegree := card_contained _ _ Fne (fun _ hl => (mem_filter.mp hl).2)
  have L₀le : L₀.card ≤ L.card := card_filter_le ..
  have L₁le : L₁.card ≤ L.card := card_filter_le ..
  have P₁le : P₁.card ≤ P.card := card_filter_le ..
  have I₀ : incidence P L₀ ≤ P.card + F.totalDegree * L.card :=
    (incidence_crude ..).trans (Nat.add_le_add_left (by rw [sq]; gcongr) _)
  have Isplit : incidence P L = incidence P L₀ + incidence P L₁ :=
    (sum_filter_add_sum_filter_not L contained (fun l => (incident P l).card)).symm
  have hsplit (l : Line) (hl : l ∈ L₁) : (incident P l).card ≤ (incident P₁ l).card + F.totalDegree := by
    have hz := zero_hits p l P (mem_filter.mp hl).2
    have eq : incident P₁ l = (incident P l).filter (Nonwall p) := by
      ext x; simp [P₁, and_comm, and_left_comm]
    rw [eq, ← card_filter_add_card_filter_not (Nonwall p) (s := incident P l)]
    exact Nat.add_le_add_left hz _
  have I₁ : incidence P L₁ ≤ incidence P₁ L₁ + F.totalDegree * L.card := by
    unfold incidence
    refine (sum_le_sum hsplit).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]; gcongr; exact L₁le
  have Ioff : incidence P₁ L₁ ≤ L₁.card * (F.totalDegree + 1) + P₁.card * (P.card / (2^r)^2) := by
    apply incidence_colored P₁ L₁ (signature p)
    · intro j; apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      simpa [P₁, filter_filter, Nat.mul_comm] using hparts j
    · intro l hl
      apply card_signatures_line
      · intro x hx
        exact ⟨(mem_incident.mp hx).2, (mem_filter.mp (mem_incident.mp hx).1).2⟩
      · exact (mem_filter.mp hl).2
  rw [Isplit]
  calc incidence P L₀ + incidence P L₁
       ≤ (P.card + F.totalDegree * L.card) + ((L₁.card * (F.totalDegree + 1) +
          P₁.card * (P.card / (2^r)^2)) + F.totalDegree * L.card) :=
            Nat.add_le_add I₀ (I₁.trans (Nat.add_le_add_right Ioff _))
     _ ≤ (P.card + (8 * 2^r) * L.card) + ((L.card * (8 * 2^r + 1) +
          P.card * (P.card / (2^r)^2)) + (8*2^r) * L.card) := by gcongr
     _ = _ := by ring


private theorem parameter_real (hp : Partition2D) (P : Finset Point) (L : Finset Line) (r : ℕ) :
    (incidence P L : ℝ) ≤ P.card + (24 * (2 : ℝ)^r + 1) * L.card + (P.card : ℝ)^2 / ((2 : ℝ)^r)^2 := by
  have H := partitionParameterBound hp P L r
  have H' := Nat.cast_le (α := ℝ).mpr H
  push_cast at H'
  refine H'.trans (add_le_add_right ?_ _)
  calc (P.card : ℝ) * ((P.card / (2^r)^2 : ℕ) : ℝ) ≤ P.card * ((P.card : ℝ) / (↑((2^r)^2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
       _ = _ := by push_cast; ring

/-- The numerical, sharp Szemerédi–Trotter estimate for nonvertical lines. -/
theorem pointLineBound_of_partition (hp : Partition2D) (P : Finset Point) (L : Finset Line) :
    (incidence P L : ℝ) ≤ P.card + 49 * L.card + 49 * ((P.card : ℝ) * L.card)^((2 : ℝ)/3) := by
  by_cases hL : L = ∅
  · subst L; simp [incidence]
  have hn : (0 : ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hL)
  let m := (P.card : ℝ)
  let n := (L.card : ℝ)
  change 0 < n at hn
  have hm : 0 ≤ m := by dsimp [m]; positivity
  let u := (m^2/n)^((3 : ℝ)⁻¹)
  have hu : 0 ≤ u := Real.rpow_nonneg (by positivity) _
  have he : u^3 * n = m^2 := by
    dsimp only [u]
    rw [show (3:ℝ)⁻¹ = ((3:ℕ):ℝ)⁻¹ by norm_num, Real.rpow_inv_natCast_pow (by positivity) (by decide), div_mul_cancel₀ _ hn.ne']
  have hpow : ((m*n)^((2:ℝ)/3))^3 = (m*n)^2 := by
    rw [← Real.rpow_mul_natCast (mul_nonneg hm hn.le) _ 3]; norm_num
  have hu_eq : u*n = (m*n)^((2:ℝ)/3) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, hpow]; nlinarith only [congrArg (fun x => x*n^2) he]
  obtain ⟨k,hk,hku⟩ := exists_nat_pow_near (le_max_left 1 u) (by norm_num : (1 : ℝ)<2)
  let B := (2 : ℝ)^(k+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have huB : u ≤ B := (le_max_right _ _).trans hku.le
  have hBup : B ≤ 2 * (1+u) := by
    dsimp [B]; rw [pow_succ]; have : max 1 u ≤ 1+u := max_le (by linarith) (by linarith)
    linarith
  have hs : m^2/B^2 ≤ u*n := by
    rw [div_le_iff₀ (sq_pos_of_pos hB), ← he]
    calc u ^ 3 * n = (u*n) * (u^2) := by ring
         _ ≤ (u*n) * (B^2) := by gcongr
  have htop := parameter_real hp P L (k+1)
  change (incidence P L : ℝ) ≤ m + (24*B+1)*n + m^2/B^2 at htop
  change (incidence P L : ℝ) ≤ m + 49*n + 49*((m*n)^((2:ℝ)/3))
  rw [←hu_eq]; nlinarith only [htop, hs, mul_le_mul_of_nonneg_right hBup hn.le]

private theorem count_le_sq {P : Finset Point} {L : Finset Line} (h : ∀ l ∈ L, 2 ≤ (incident P l).card) :
    L.card ≤ P.card ^ 2 := by
  classical
  have hq := pair_floor P L (incident P) (fun _ _ => filter_subset ..)
      (fun l _ k _ a ha b hb hn h'a h'b => eq_line_of_two hn (mem_incident.mp ha).2 (mem_incident.mp hb).2
          (mem_incident.mp h'a).2 (mem_incident.mp h'b).2)
  have hh := sum_le_sum h
  simp only [sum_const, nsmul_eq_mul] at hh
  have hc := card_filter_le L (fun l => (incident P l).Nonempty)
  simp only [Nat.cast_id] at hh
  omega

/-- The rich-line consequence, valid even for `t=2`, without logarithmic losses. -/
theorem richLines_of_partition (hp : Partition2D) (P : Finset Point) (L : Finset Line) {t : ℕ}
    (ht : 2 ≤ t) (h : ∀ l ∈ L, t ≤ (incident P l).card) :
    (L.card : ℝ) ≤ 1000000 * (P.card : ℝ)^2 / (t : ℝ)^3 + 2 * P.card / t := by
  have hT : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  let T := (t : ℝ)
  let m := (P.card : ℝ)
  let n := (L.card : ℝ)
  change 0 < T at hT
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  change n ≤ 1000000*m^2/T^3 + 2*m/T
  by_cases hc : T < 100
  · have he : n ≤ m^2 := by dsimp [m, n]; exact_mod_cast count_le_sq (fun l hl => ht.trans (h l hl))
    apply he.trans; apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have : T^3 ≤ 100^3 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_left this (sq_nonneg m)]
  have h100 : 1 ≤ T/100 := by linarith
  obtain ⟨r,hr,hrt⟩ := exists_nat_pow_near h100 (by norm_num : (1:ℝ)<2)
  let B := (2 : ℝ)^r
  change B ≤ T/100 at hr
  rw [pow_succ] at hrt; change T/100 < B*2 at hrt
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : T^2 ≤ 40000 * B^2 := by
    calc T^2 ≤ (200*B)^2 := by gcongr; linarith
         _ = _ := by ring
  have hrec : m^2/B^2 ≤ 40000*m^2/T^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hpow (sq_nonneg m)]
  have hs := sum_le_sum h
  simp only [sum_const, nsmul_eq_mul] at hs
  have hI : n*T ≤ (incidence P L : ℝ) := by dsimp [n,T,incidence]; exact_mod_cast hs
  have hi := parameter_real hp P L r
  change (incidence P L : ℝ) ≤ m + (24*B+1)*n + m^2/B^2 at hi
  have hlin := mul_le_mul_of_nonneg_right (show 24*B+1 ≤ T/2 by linarith) hn
  have hA : n*T ≤ (m + T/2*n) + 40000*m^2/T^2 :=
    (hI.trans hi).trans (add_le_add (add_le_add_right hlin _) hrec)
  have hmain : n*T ≤ 2*m + 80000*m^2/T^2 := by
    rw [show 80000*m^2/T^2 = 2*(40000*m^2/T^2) by ring]
    linarith only [hA]
  have hx := mul_le_mul_of_nonneg_right hmain (sq_nonneg T)
  field_simp [hT.ne'] at hx ⊢
  nlinarith only [hx, sq_nonneg m]

end Erdos1083.PlanarST
