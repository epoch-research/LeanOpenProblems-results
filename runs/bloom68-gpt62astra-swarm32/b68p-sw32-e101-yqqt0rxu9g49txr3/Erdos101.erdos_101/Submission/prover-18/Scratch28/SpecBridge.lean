import Submission.E101FrontDefs

/-!
# Finite ordered dual configurations from the real cap problem

Only the two *definitions* of `Erdos101` in `Submission.Spec` are used. This file is
independent of all slope-chart normalization results. The finite-bound and projection-block
counts adapt the shared `finite_reduction.lean` and `separated_reduction.lean`; the ordering,
generic projection, and cost are retained for the geometric dualization.
-/

noncomputable section
open E101FrontData EuclideanGeometry Filter Asymptotics Set
open scoped Pointwise

namespace E101SpecBridge

private def possible (n : ℕ) : Set ℕ :=
  { ((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²) (_ : S.ncard = n) (_ : S.Finite)
    (_ : NonCollinearFor 5 S) }

private def spanPairs (A : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  (fun z : ℝ² × ℝ² => affineSpan ℝ {z.1, z.2}) '' (A ×ˢ A)

private lemma lines_subset_spanPairs (k : ℕ) (S : Set ℝ²) : linesWithPointsFor k S ⊆ spanPairs S := by
  rintro L ⟨⟨p,hp,q,hq,_,rfl⟩,_⟩
  exact ⟨(p,q), ⟨hp,hq⟩,rfl⟩

private lemma spanPairs_finite {A : Set ℝ²} (hA : A.Finite) : (spanPairs A).Finite :=
  (hA.prod hA).image _

private lemma finite_lines (k : ℕ) {S : Set ℝ²} (hS : S.Finite) : (linesWithPointsFor k S).Finite :=
  (spanPairs_finite hS).subset (lines_subset_spanPairs k S)

private lemma spanPairs_ncard {A : Set ℝ²} (hA : A.Finite) : (spanPairs A).ncard ≤ A.ncard^2 :=
  (ncard_image_le (hA.prod hA)).trans_eq <| ncard_prod.trans (pow_two _).symm

private lemma possible_bound (n : ℕ) : n^2 ∈ upperBounds (possible n) := by
  rintro _ ⟨S,rfl,hS,_,rfl⟩
  exact (ncard_le_ncard (lines_subset_spanPairs 4 S) (spanPairs_finite hS)).trans (spanPairs_ncard hS)

private lemma max_spec_lower {S : Set ℝ²} (hS : S.Finite) (hn : NonCollinearFor 5 S) :
    (linesWithPointsFor 4 S).ncard ≤ numLinesWithFourPointMax S.ncard :=
  le_csSup (show BddAbove (possible S.ncard) from ⟨_, possible_bound _⟩) ⟨S,rfl,hS,hn,rfl⟩

/-- The definition-level little-`o` goal is a uniform finite cardinality estimate. -/
theorem span_iff_finite_bound :
    ((fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)) ↔
    ∀ d : ℕ, ∃ N : ℕ, ∀ S : Set ℝ², S.Finite → N ≤ S.ncard → NonCollinearFor 5 S →
      d * (linesWithPointsFor 4 S).ncard ≤ S.ncard ^ 2 := by
  rw [isLittleO_iff_nat_mul_le]
  simp only [eventually_atTop, Real.norm_eq_abs, Nat.abs_cast, abs_pow]
  constructor
  · intro h d
    obtain ⟨N,hN⟩ := h d
    refine ⟨N, fun S hS hNS hC => ?_⟩
    refine (Nat.mul_le_mul_left d (max_spec_lower hS hC)).trans ?_
    exact_mod_cast hN S.ncard hNS
  · intro h d
    obtain ⟨N,hN⟩ := h d
    refine ⟨N, fun n hNn => ?_⟩
    suffices hk : d * numLinesWithFourPointMax n ≤ n^2 by exact_mod_cast hk
    cases d with
    | zero => simp
    | succ d =>
      rw [Nat.mul_comm,Nat.le_div_iff_mul_le (Nat.succ_pos d) |>.symm]
      apply csSup_le' (s := possible n)
      rintro _ ⟨S, rfl, hS, hC, rfl⟩
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos d), Nat.mul_comm]
      exact hN S hS hNn hC

/-- The abscissa of the sheared primal chart. -/
def proj (s : ℝ) (p : ℝ²) : ℝ := p 0 + s * p 1

private lemma exists_inj_proj {S : Set ℝ²} (h : S.Finite) : ∃ s, S.InjOn (proj s) := by
  classical
  let f : ℝ² × ℝ² → ℝ := fun (p,q) => (q 0 - p 0)/(p 1 - q 1)
  obtain ⟨t,ht⟩ := ((h.prod h).image f).exists_notMem
  refine ⟨t, fun p hp q hq he => ?_⟩
  change p 0 + t*p 1 = q 0 + t*q 1 at he
  by_cases hy : p 1 = q 1
  · ext i
    fin_cases i
    · rwa [hy, add_left_inj] at he
    · exact hy
  · exfalso
    refine ht ⟨(p,q), ⟨hp,hq⟩, ?_⟩
    change (q 0 - p 0)/(p 1 - q 1) = t
    rw [div_eq_iff (sub_ne_zero.mpr hy)]
    linarith

private lemma exists_fin_proj {S : Set ℝ²} (hS : S.Finite) :
    ∃ s, S.InjOn (proj s) ∧ ∃ e : Fin S.ncard ≃ S, StrictMono (fun i => proj s (e i)) := by
  classical
  obtain ⟨t,ht⟩ := exists_inj_proj hS
  let g : S ≃ (proj t '' S) := Equiv.Set.imageOfInjOn (proj t) S ht
  let A := (hS.image (proj t)).toFinset
  have ha : A.card = S.ncard := by
    rw [show A.card = (proj t '' S).ncard from Set.ncard_eq_toFinset_card _ _ |>.symm]
    exact ht.ncard_image
  let u : Fin S.ncard ≃o A := A.orderIsoOfFin ha
  let v : (↑A : Set ℝ) = (proj t '' S) := by simp [A]
  let e := u.toEquiv.trans ((Equiv.setCongr v).trans g.symm)
  refine ⟨t,ht,e,?_⟩
  have h (i) : proj t (e i) = (u i : ℝ) := congrArg Subtype.val (g.apply_symm_apply ((Equiv.setCongr v) (u i)))
  exact fun i j hij => by simpa only [h] using (show ((u i : ℝ) < (u j : ℝ)) from u.strictMono hij)

private lemma ordered_blocks {S : Set ℝ²} (hf : S.Finite) (r : ℕ) (hr : 0 < r) :
    ∃ s : ℝ, ∃ A : Fin r → Set ℝ², S.InjOn (proj s) ∧
    (⋃ i, A i) = S ∧ (∀ i, (A i).ncard ≤ S.ncard/r+1) ∧
    (∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, proj s p < proj s q) := by
  classical
  obtain ⟨t,ht,e,he⟩ := exists_fin_proj hf
  let s := S.ncard / r + 1
  have hs : 0 < s := by simp [s]
  let I (j : Fin r) : Set (Fin S.ncard) := {u | u.val / s = j.val}
  let A (j : Fin r) := (fun u : Fin S.ncard => ((e u) : ℝ²)) '' I j
  refine ⟨t,A,ht,?_,?_,?_⟩
  · ext p
    constructor
    · rintro ⟨_,⟨j,rfl⟩,u,hu,rfl⟩
      exact (e u).2
    · intro hp
      let u := e.symm ⟨p,hp⟩
      have hj : u.val / s < r := (Nat.div_lt_iff_lt_mul hs).2 (u.isLt.trans (Nat.lt_mul_div_succ S.ncard hr))
      refine mem_iUnion.2 ⟨⟨_,hj⟩,u,rfl,?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)
  · intro i
    apply (ncard_image_le (I i).toFinite).trans
    let f : Fin S.ncard → Fin s := fun u => ⟨u.val % s, Nat.mod_lt _ hs⟩
    suffices z : (I i).ncard ≤ (Set.univ : Set (Fin s)).ncard by simpa [s] using z
    refine ncard_le_ncard_of_injOn f (by simp) ?_
    intro a ha b hb hab
    have heq : a.val % s = b.val % s := congrArg Fin.val hab
    have ha' : a.val / s = i.val := ha
    have hb' : b.val / s = i.val := hb
    apply Fin.ext
    rw [← Nat.div_add_mod a.val s, ← Nat.div_add_mod b.val s, heq, ha', hb']
  · rintro i j hij p ⟨a,ha,rfl⟩ q ⟨b,hb,rfl⟩
    apply he
    apply @Nat.lt_of_div_lt_div _ _ s
    rwa [show a.val / s = i.val from ha,show b.val / s = j.val from hb]

private def fourClass (S : Set ℝ²) (A : Fin 4 → Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  { L ∈ linesWithPointsFor 4 S | ∀ i, ((L : Set ℝ²) ∩ A i).Nonempty }

/-- A density `> 1/d` only requires this many ordered projection blocks. -/
def blocks (d : ℕ) : ℕ := 8*d+1

/-- The retained reciprocal-density bound in a single ordered four-block pattern. -/
def cost (d : ℕ) : ℕ := 2*d*(blocks d)^4

private theorem many_four_blocks (d : ℕ) {S : Set ℝ²} (hf : S.Finite)
    (hn : blocks d ≤ S.ncard) (hdense : S.ncard^2 < d*(linesWithPointsFor 4 S).ncard) :
    ∃ t : ℝ, ∃ B : Fin 4 → Set ℝ², S.InjOn (proj t) ∧ (∀ i, B i ⊆ S) ∧
      (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, proj t p < proj t q) ∧
      S.ncard^2 < cost d*(fourClass S B).ncard := by
  classical
  let r := blocks d
  have hr : 0 < r := by simp [r, blocks]
  obtain ⟨t,A,ht,hA,hsize,hord⟩ := ordered_blocks hf r hr
  have hsub (j) : A j ⊆ S := hA ▸ subset_iUnion A j
  let P (f : Fin 4 → Fin r) := if Function.Injective f then fourClass S (A ∘ f) else ∅
  have hp (f : Fin 4 → Fin r) : (P f).Finite := by
    by_cases h : Function.Injective f
    · refine (finite_lines 4 hf).subset (fun L hL => ?_)
      rw [show P f = fourClass S (A ∘ f) by simp [P,h]] at hL
      exact hL.1
    · simp [P,h]
  have hex : ∃ f : Fin 4 → Fin r, Function.Injective f ∧ S.ncard^2 < cost d*(P f).ncard := by
    by_contra! hnone
    have hpb (f : Fin 4 → Fin r) : cost d*(P f).ncard ≤ S.ncard^2 := by
      by_cases h : Function.Injective f
      · exact hnone f h
      · simp [P,h]
    have hcover : linesWithPointsFor 4 S ⊆ (⋃ j, spanPairs (A j)) ∪ ⋃ f, P f := by
      intro L hL
      let T : Set ℝ² := ↑L ∩ S
      let : Fintype T := (hf.inter_of_right (L : Set ℝ²)).fintype
      have hT : Fintype.card T = 4 := by
        simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using (show T.ncard = 4 from hL.2)
      let p := (Fintype.equivFinOfCardEq hT).symm
      have hex' (i : Fin 4) : ∃ j, ((p i : T) : ℝ²) ∈ A j := mem_iUnion.mp (hA ▸ (p i).2.2)
      choose f hmem using hex'
      by_cases h : Function.Injective f
      · apply Or.inr <| mem_iUnion.2 ⟨f,?_⟩
        rw [show P f = fourClass S (A ∘ f) by simp [P,h]]
        exact ⟨hL,fun i => ⟨p i,(p i).2.1,hmem i⟩⟩
      · apply Or.inl
        rw [Function.Injective] at h
        push Not at h
        obtain ⟨i,j,hij,hh⟩ := h
        rcases hL.1 with ⟨x,hx,y,hy,_,rfl⟩
        apply mem_iUnion.2 ⟨f i,?_⟩
        refine ⟨(⟨((p i : T) : ℝ²), ((p j : T) : ℝ²)⟩ : ℝ² × ℝ²), ⟨hmem i,hij ▸ hmem j⟩,?_⟩
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne (p i).2.1 (p j).2.1 (fun h => hh <| p.injective <| Subtype.ext h)
    have hc0 := ncard_le_ncard hcover ((finite_iUnion (fun j => spanPairs_finite (hf.subset (hsub j)))).union (finite_iUnion hp))
    have hc1 := ncard_union_le (⋃ j, spanPairs (A j)) (⋃ f, P f)
    have hbad : (⋃ j, spanPairs (A j)).ncard ≤ r * (S.ncard / r + 1)^2 := calc
      _ ≤ _ := ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _j : Fin r, (S.ncard / r + 1)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (spanPairs_ncard (hf.subset <| hsub j)).trans (Nat.pow_le_pow_left (hsize j) 2)
      _ = _ := by simp
    have hgood : cost d * (⋃ f, P f).ncard ≤ r^4 * S.ncard^2 := calc
      _ ≤ _ := Nat.mul_le_mul_left _ (ncard_iUnion_le_of_fintype P)
      _ = ∑ f, cost d * (P f).ncard := Finset.mul_sum ..
      _ ≤ ∑ _f : Fin 4 → Fin r, S.ncard^2 := Finset.sum_le_sum (fun i _ => hpb i)
      _ = _ := by simp
    have hd2 : 2*d*(⋃ f, P f).ncard ≤ S.ncard^2 := by
      apply Nat.le_of_mul_le_mul_left (c := r^4) _ (pow_pos hr _)
      simpa only [cost, r, mul_left_comm, mul_assoc, mul_comm] using hgood
    have hsize' : r*(S.ncard / r+1) ≤ 2*S.ncard := by
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm r (S.ncard/r)]
      have := Nat.div_mul_le_self S.ncard r
      change r ≤ S.ncard at hn
      omega
    have hbad' : 2*d*(r*(S.ncard/r+1)^2) ≤ S.ncard^2 := by
      have hz : 8*d*r*(S.ncard/r+1)^2 ≤ (r*(S.ncard/r+1))^2 := by
        rw [mul_pow, pow_two r]
        gcongr
        simp [r,blocks]
      have := hz.trans (Nat.pow_le_pow_left hsize' 2)
      nlinarith only [this]
    have htotal := Nat.mul_le_mul_left (2*d) <| (hc0.trans hc1).trans <| Nat.add_le_add_right hbad _
    rw [Nat.mul_add] at htotal
    nlinarith only [htotal,hbad',hd2,hdense]
  obtain ⟨f,hf',hP⟩ := hex
  let σ := Tuple.sort f
  have hσ : StrictMono (f ∘ σ) := (Tuple.monotone_sort f).strictMono_of_injective (hf'.comp σ.injective)
  let B := fun i => A (f (σ i))
  refine ⟨t,B,ht,fun _ => hsub _, fun i j hij => hord _ _ (hσ hij), ?_⟩
  have heq : fourClass S B = fourClass S (A ∘ f) := by
    ext L
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1,fun i => by simpa [B] using h2 (σ.symm i)⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h1,fun i => h2 (σ i)⟩
  simpa only [heq, P, if_pos hf'] using hP

/-- Real pairs are used for both graph-line parameters and event positions. -/
abbrev Pt := ℝ × ℝ

private def vec (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x,y]

/-- Primal coordinate change: send `p` to `(p₀ + s p₁, p₁)`. This is a global
linear equivalence (hence an affine bijection), not merely an ordering of labels. -/
def chart (s : ℝ) : ℝ² ≃ₗ[ℝ] Pt where
  toFun p := (proj s p, p 1)
  invFun q := vec (q.1 - s*q.2) q.2
  left_inv p := by
    ext i
    fin_cases i <;> simp [vec, proj]
  right_inv q := by
    ext <;> simp [vec, proj]
  map_add' p q := by
    ext <;> simp [proj, mul_add]; ring
  map_smul' c p := by
    ext <;> simp [proj]; ring

/-- The primal line corresponding to dual site `z=(T,Y)` is `p₁ = Y - T*(proj s p)`. -/
def primalGraphLine (s : ℝ) (z : Pt) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ {(chart s).symm (0,z.2), (chart s).symm (1,z.2-z.1)}

/-- Actual incidence in the original plane is actual incidence at the dual graph-line site. -/
theorem mem_primalGraphLine (s : ℝ) (z : Pt) (p : ℝ²) :
    p ∈ primalGraphLine s z ↔ z.2 = (chart s p).1*z.1 + (chart s p).2 := by
  have h (x : ℝ) :
      chart s (AffineMap.lineMap ((chart s).symm (0,z.2)) ((chart s).symm (1,z.2-z.1)) x) =
      (x,z.2-x*z.1) := by
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    ext <;> simp; ring
  rw [primalGraphLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨x,rfl⟩
    rw [h]
    ring
  · intro hp
    refine ⟨(chart s p).1,(chart s).injective ?_⟩
    rw [h]
    exact Prod.ext rfl (by linarith only [hp])

/-- Distinct dual sites encode distinct primal lines, even off the selected event set. -/
theorem primalGraphLine_injective (s : ℝ) : Function.Injective (primalGraphLine s) := by
  intro z w hzw
  have h (q : Pt) : z.2 = q.1*z.1+q.2 ↔ w.2 = q.1*w.1+q.2 := by
    simpa only [mem_primalGraphLine, LinearEquiv.apply_symm_apply] using
      (show (chart s).symm q ∈ primalGraphLine s z ↔ (chart s).symm q ∈ primalGraphLine s w by rw [hzw])
  have h0 := (h (0,z.2)).1 (by simp)
  have h1 := (h (1,z.2-z.1)).1 (by dsimp; ring)
  dsimp only at h0 h1
  apply Prod.ext <;> linarith

private theorem exists_dualSite {S : Set ℝ²} {s : ℝ} (ht : S.InjOn (proj s))
    (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor 4 S) : ∃ z : Pt, L = primalGraphLine s z := by
  rcases hL.1 with ⟨a,ha,b,hb,hab,rfl⟩
  let m := (a 1 - b 1)/(proj s b - proj s a)
  let z : Pt := (m, proj s a*m + a 1)
  have hdiff : proj s b - proj s a ≠ 0 := sub_ne_zero.mpr <| fun h => hab (ht ha hb h.symm)
  have hm : m*(proj s b - proj s a) = a 1 - b 1 := div_mul_cancel₀ _ hdiff
  refine ⟨z, affineSpan_pair_eq_of_mem_of_mem_of_ne ?_ ?_ hab⟩
  · exact (mem_primalGraphLine s z a).2 rfl
  · apply (mem_primalGraphLine s z b).2
    change proj s a*m + a 1 = proj s b*m + b 1
    linear_combination -hm

private lemma line_cap {S : Set ℝ²} (hf : S.Finite) (hc : NonCollinearFor 5 S) (p q : ℝ²) :
    ((affineSpan ℝ {p,q} : Set ℝ²) ∩ S).ncard ≤ 4 := by
  by_contra! hmany
  obtain ⟨W,hW,h5⟩ := Set.exists_subset_card_eq (show 5 ≤ ((affineSpan ℝ {p,q} : Set ℝ²) ∩ S).ncard by omega)
  have hWS : W ⊆ S := hW.trans inter_subset_right
  apply hc W hWS (hf.subset hWS) h5
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p,q -ᵥ p, fun a ha => ?_⟩
  obtain ⟨x,hx⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hW ha).1
  exact ⟨x,hx.symm⟩

/-- A physical ordered incidence configuration. The all-sites cap explores the **whole**
roster for every real pair, including sites outside `P`. The set `P` has no multiplicities. -/
structure OrderedDual where
  S : Finset Pt
  P : Finset Pt
  l : Pt → Fin 4 → Pt
  t : ℝ
  u : ℝ
  v : ℝ
  slope_inj : Set.InjOn Prod.fst (S : Set Pt)
  on_slot : ∀ z ∈ P, ∀ i, l z i ∈ S ∧ z.2 = (l z i).1*z.1 + (l z i).2
  cap : ∀ z : Pt, (S.filter fun q => z.2 = q.1*z.1+q.2).card ≤ 4
  separated : ∀ z ∈ P, (l z 0).1 < t ∧ t < (l z 1).1 ∧ (l z 1).1 < u ∧
    u < (l z 2).1 ∧ (l z 2).1 < v ∧ v < (l z 3).1

private theorem exists_gap {α : Type*} (p : α → ℝ) {A B : Set α} (hA : A.Finite) (hB : B.Finite)
    (ha : A.Nonempty) (hb : B.Nonempty) (h : ∀ a ∈ A, ∀ b ∈ B, p a < p b) :
    ∃ t : ℝ, (∀ a ∈ A, p a < t) ∧ ∀ b ∈ B, t < p b := by
  obtain ⟨a,haA,hmax⟩ := A.exists_max_image p hA ha
  obtain ⟨b,hbB,hmin⟩ := B.exists_min_image p hB hb
  have hab := h a haA b hbB
  exact ⟨(p a+p b)/2, fun x hx => (hmax x hx).trans_lt (by linarith only [hab]),
    fun y hy => lt_of_lt_of_le (by linarith only [hab]) (hmin y hy)⟩

private theorem dual_cap {A : Set ℝ²} (hf : A.Finite) (hc : NonCollinearFor 5 A) (s : ℝ) (z : Pt) :
    (((hf.image (chart s)).toFinset).filter (fun q => z.2 = q.1*z.1+q.2)).card ≤ 4 := by
  classical
  let R := (hf.image (chart s)).toFinset
  have hset : (↑(R.filter (fun q => z.2 = q.1*z.1+q.2)) : Set Pt) =
      (chart s) '' ((primalGraphLine s z : Set ℝ²) ∩ A) := by
    ext q
    constructor
    · intro h
      obtain ⟨hr,he⟩ := Finset.mem_filter.mp h
      obtain ⟨a,ha,rfl⟩ := (hf.image (chart s)).mem_toFinset.mp hr
      exact ⟨a,⟨(mem_primalGraphLine s z a).2 he,ha⟩,rfl⟩
    · rintro ⟨a,⟨hal,ha⟩,rfl⟩
      exact Finset.mem_filter.mpr ⟨(hf.image (chart s)).mem_toFinset.mpr ⟨a,ha,rfl⟩,
        (mem_primalGraphLine s z a).1 hal⟩
  calc
    _ = ((chart s) '' ((primalGraphLine s z : Set ℝ²) ∩ A)).ncard := by rw [← ncard_coe_finset, ← hset]
    _ = ((primalGraphLine s z : Set ℝ²) ∩ A).ncard := ncard_image_of_injective _ (chart s).injective
    _ ≤ 4 := line_cap hf hc _ _

/-- The dual roster is the image of the *entire* original set. Each selected event
comes from an actual rich primal line; `primalGraphLine_injective` makes these lines distinct. -/
structure Realizes (s : ℝ) (A : Set ℝ²) (D : OrderedDual) : Prop where
  roster_eq : (D.S : Set Pt) = chart s '' A
  rich : ∀ z ∈ D.P, primalGraphLine s z ∈ linesWithPointsFor 4 A

/-- Pointwise bridge retaining the geometric provenance of the complete roster and every
selected event. For `n ≥ 8*d+1` and more than `n²/d` rich primal lines, this gives `n`
dual lines and more than `n² / (2*d*(8*d+1)^4)` distinct ordered fourfold sites. -/
theorem dense_dual_geometry (d : ℕ) {A : Set ℝ²} (hf : A.Finite) (hc : NonCollinearFor 5 A)
    (hn : blocks d ≤ A.ncard) (hdense : A.ncard^2 < d*(linesWithPointsFor 4 A).ncard) :
    ∃ D : OrderedDual, D.S.card = A.ncard ∧ A.ncard^2 < cost d*D.P.card ∧ ∃ s : ℝ, Realizes s A D := by
  classical
  obtain ⟨s,B,ht,hsub,hord,hd⟩ := many_four_blocks d hf hn hdense
  let C := fourClass A B
  have hC : C.Finite := (finite_lines 4 hf).subset (fun _ h => h.1)
  have hCpos : 0 < C.ncard := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hd)
  obtain ⟨L,hL⟩ := (ncard_pos hC).mp hCpos
  have hnB (i : Fin 4) : (B i).Nonempty := (hL.2 i).mono inter_subset_right
  have gap (i j : Fin 4) (hij : i < j) := exists_gap (proj s) (hf.subset (hsub i))
    (hf.subset (hsub j)) (hnB i) (hnB j) (hord i j hij)
  obtain ⟨t,ht0,ht1⟩ := gap 0 1 (by decide)
  obtain ⟨u,hu1,hu2⟩ := gap 1 2 (by decide)
  obtain ⟨v,hv2,hv3⟩ := gap 2 3 (by decide)
  let R := (hf.image (chart s)).toFinset
  have hR : (R : Set Pt) = chart s '' A := (hf.image (chart s)).coe_toFinset
  have hinjR : Set.InjOn Prod.fst (R : Set Pt) := by
    rw [hR]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
    exact congrArg (chart s) (ht ha hb h)
  choose f hrep using (fun M : C => exists_dualSite ht M M.2.1)
  have hf' : Function.Injective f := by
    intro M N he
    exact Subtype.ext ((hrep M).trans ((congrArg (primalGraphLine s) he).trans (hrep N).symm))
  let : Fintype C := hC.fintype
  let P := (finite_range f).toFinset
  have hP : (P : Set Pt) = range f := (finite_range f).coe_toFinset
  have hpre (z : Pt) (hz : z ∈ P) : ∃ M : C, f M = z := by
    exact (finite_range f).mem_toFinset.mp hz
  have hvertices (z : Pt) (hz : z ∈ P) : ∃ p : Fin 4 → ℝ², ∀ i, p i ∈ B i ∧ p i ∈ primalGraphLine s z := by
    obtain ⟨M,rfl⟩ := hpre z hz
    choose a ha using M.2.2
    exact ⟨a,fun i => ⟨(ha i).2,(hrep M) ▸ (ha i).1⟩⟩
  let a (z : Pt) (i : Fin 4) := if hz : z ∈ P then (hvertices z hz).choose i else 0
  have ha (z : Pt) (hz : z ∈ P) (i : Fin 4) : a z i ∈ B i ∧ a z i ∈ primalGraphLine s z := by
    simpa only [a, dif_pos hz] using (hvertices z hz).choose_spec i
  let D : OrderedDual := {
    S := R, P := P, l := fun z i => chart s (a z i), t := t, u := u, v := v
    slope_inj := hinjR
    on_slot := fun z hz i => ⟨(hf.image (chart s)).mem_toFinset.mpr
      ⟨a z i,hsub i (ha z hz i).1,rfl⟩,(mem_primalGraphLine s z _).1 (ha z hz i).2⟩
    cap := dual_cap hf hc s
    separated := fun z hz => ⟨ht0 _ (ha z hz 0).1,ht1 _ (ha z hz 1).1,
      hu1 _ (ha z hz 1).1,hu2 _ (ha z hz 2).1,hv2 _ (ha z hz 2).1,hv3 _ (ha z hz 3).1⟩ }
  refine ⟨D,?_,?_,s,hR,?_⟩
  · change R.card = _
    rw [← ncard_coe_finset, hR, ncard_image_of_injective _ (chart s).injective]
  · have hcnt : P.card = C.ncard := by
      rw [← ncard_coe_finset, hP, ncard_range_of_injective hf', Nat.card_coe_set_eq]
    change A.ncard^2 < cost d*P.card
    rwa [hcnt]
  · intro z hz
    obtain ⟨M,rfl⟩ := hpre z hz
    rw [← hrep M]
    exact M.2.1

/-- Pointwise bridge with just the cardinalities needed by an ordered-dual bound. -/
theorem dense_dual (d : ℕ) {A : Set ℝ²} (hf : A.Finite) (hc : NonCollinearFor 5 A)
    (hn : blocks d ≤ A.ncard) (hdense : A.ncard^2 < d*(linesWithPointsFor 4 A).ncard) :
    ∃ D : OrderedDual, D.S.card = A.ncard ∧ A.ncard^2 < cost d*D.P.card := by
  obtain ⟨D,hS,hP,_⟩ := dense_dual_geometry d hf hc hn hdense
  exact ⟨D,hS,hP⟩

namespace OrderedDual

/-- The slope in slot `i` at event `z`. -/
def x (D : OrderedDual) (z : Pt) (i : Fin 4) : ℝ := (D.l z i).1

theorem strictMono (D : OrderedDual) {z : Pt} (hz : z ∈ D.P) : StrictMono (D.x z) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := D.separated z hz
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact h0.trans h1
  · exact h2.trans h3
  · exact h4.trans h5

private theorem eq_of_two {z w p q : Pt} (hm : p.1 ≠ q.1)
    (hzp : z.2 = p.1*z.1+p.2) (hzq : z.2 = q.1*z.1+q.2)
    (hwp : w.2 = p.1*w.1+p.2) (hwq : w.2 = q.1*w.1+q.2) : z = w := by
  have hh : (p.1-q.1)*(z.1-w.1) = 0 := by linear_combination -hzp+hzq+hwp-hwq
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hm))
  exact Prod.ext hx (by rw [hzp,hwp,hx])

/-- Two slot slopes pin down the *physical point*. Equal slopes identify roster lines;
incidence with two distinct roster lines identifies their common site. -/
theorem pair_inj (D : OrderedDual) (i j : Fin 4) (hij : i ≠ j) :
    Set.InjOn (fun z => (D.x z i,D.x z j)) (D.P : Set Pt) := by
  intro z hz w hw he
  have hi := congrArg Prod.fst he
  have hj := congrArg Prod.snd he
  have hp : D.l z i = D.l w i := D.slope_inj (D.on_slot z hz i).1 (D.on_slot w hw i).1 hi
  have hq : D.l z j = D.l w j := D.slope_inj (D.on_slot z hz j).1 (D.on_slot w hw j).1 hj
  exact eq_of_two (p := D.l z i) (q := D.l z j) ((D.strictMono hz).injective.ne hij) (D.on_slot z hz i).2 (D.on_slot z hz j).2
    (hp ▸ (D.on_slot w hw i).2) (hq ▸ (D.on_slot w hw j).2)

/-- Every slot's roster of slopes has size at most the full roster. -/
theorem slot_card_le (D : OrderedDual) (i : Fin 4) : (D.P.image (fun z => D.x z i)).card ≤ D.S.card := by
  apply (Finset.card_le_card (t := D.S.image Prod.fst) ?_).trans Finset.card_image_le
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image_of_mem Prod.fst (D.on_slot z hz i).1

end OrderedDual

/-- For every real lower density `δ > 0` there is a positive retained density and a
threshold depending on `δ` alone. This version allows a non-strict primal lower bound. -/
theorem dense_dual_of_density (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∃ N : ℕ, ∀ A : Set ℝ², A.Finite → NonCollinearFor 5 A → N ≤ A.ncard →
      δ*(A.ncard : ℝ)^2 ≤ ((linesWithPointsFor 4 A).ncard : ℝ) →
      ∃ D : OrderedDual, D.S.card = A.ncard ∧ ε*(A.ncard : ℝ)^2 ≤ (D.P.card : ℝ) ∧
        ∃ s : ℝ, Realizes s A D := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/δ)
  have hdδ : 1 < (d : ℝ)*δ := (div_lt_iff₀ hδ).1 hd
  have hdpos : 0 < (d : ℝ) := (one_div_pos.mpr hδ).trans hd
  have hdpos' : 0 < d := by exact_mod_cast hdpos
  have hblocks : 0 < blocks d := by simp [blocks]
  have hcost : 0 < cost d := by unfold cost; positivity
  have hcostR : (0 : ℝ) < cost d := by exact_mod_cast hcost
  refine ⟨1/(cost d : ℝ),one_div_pos.mpr hcostR,blocks d,?_⟩
  intro A hf hc hn hδn
  have hn0 : (0 : ℝ) < A.ncard := by exact_mod_cast hblocks.trans_le hn
  have hdn : (A.ncard : ℝ)^2 < (d : ℝ)*((linesWithPointsFor 4 A).ncard : ℝ) := calc
    _ = 1*(A.ncard : ℝ)^2 := (one_mul _).symm
    _ < ((d : ℝ)*δ)*(A.ncard : ℝ)^2 := mul_lt_mul_of_pos_right hdδ (pow_pos hn0 2)
    _ = (d : ℝ)*(δ*(A.ncard : ℝ)^2) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hδn hdpos.le
  obtain ⟨D,hS,hP,hs⟩ := dense_dual_geometry d hf hc hn (by exact_mod_cast hdn)
  refine ⟨D,hS,?_,hs⟩
  have hP' : (A.ncard : ℝ)^2 < (cost d : ℝ)*D.P.card := by exact_mod_cast hP
  calc
    _ = (A.ncard : ℝ)^2/(cost d : ℝ) := by ring
    _ ≤ _ := (div_le_iff₀ hcostR).2 (by simpa [mul_comm] using hP'.le)

/-- The uniform subquadratic assertion solely about finite ordered real dual data. -/
def DualSubquadratic : Prop := ∀ c : ℕ, ∃ N : ℕ, ∀ D : OrderedDual,
  N ≤ D.S.card → c*D.P.card ≤ D.S.card^2

/-- The original Spec's little-`o` conclusion follows from a uniform subquadratic
bound on physical ordered dual configurations. No assertion about the bound is assumed globally. -/
theorem span_of_ordered_dual (H : DualSubquadratic) :
    (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  apply span_iff_finite_bound.2
  intro d
  obtain ⟨N,hN⟩ := H (cost d)
  refine ⟨max (blocks d) N,fun A hf hn hc => ?_⟩
  by_contra! hdense
  obtain ⟨D,hS,hP⟩ := dense_dual d hf hc ((le_max_left _ _).trans hn) hdense
  have h := hN D (hS ▸ (le_max_right _ _).trans hn)
  rw [hS] at h
  exact (not_lt_of_ge h) hP

/-- Failure of the original asymptotic bound supplies *arbitrarily large*, uniformly
dense ordered dual configurations, all coming from genuine cap sets. -/
theorem arbitrarily_large_dual_geometry
    (h : ¬ (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)) :
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ (D : OrderedDual) (A : Set ℝ²) (s : ℝ),
      A.Finite ∧ NonCollinearFor 5 A ∧ Realizes s A D ∧ D.S.card = A.ncard ∧
        N ≤ D.S.card ∧ D.S.card^2 < c*D.P.card := by
  have hh := mt span_iff_finite_bound.2 h
  push Not at hh
  obtain ⟨d,hd⟩ := hh
  obtain ⟨A,_,_,_,ha⟩ := hd 0
  have hpos := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt ha)
  refine ⟨cost d,by unfold cost blocks; positivity,?_⟩
  intro N
  obtain ⟨A,hf,hn,hc,hbad⟩ := hd (max (blocks d) N)
  obtain ⟨D,hS,hP,s,hs⟩ := dense_dual_geometry d hf hc ((le_max_left _ _).trans hn) hbad
  exact ⟨D,A,s,hf,hc,hs,hS,hS ▸ (le_max_right _ _).trans hn,hS ▸ hP⟩

#print axioms span_iff_finite_bound
#print axioms mem_primalGraphLine
#print axioms primalGraphLine_injective
#print axioms dense_dual_geometry
#print axioms dense_dual
#print axioms OrderedDual.pair_inj
#print axioms OrderedDual.slot_card_le
#print axioms dense_dual_of_density
#print axioms span_of_ordered_dual
#print axioms arbitrarily_large_dual_geometry

end E101SpecBridge
