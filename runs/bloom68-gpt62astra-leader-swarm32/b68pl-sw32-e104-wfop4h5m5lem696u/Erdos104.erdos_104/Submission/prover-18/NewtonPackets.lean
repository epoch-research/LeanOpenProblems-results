import FormalConjecturesUtil

/-! # Newton-envelope count for private contact packets

For a polynomial in two variables, at a fixed parameter radius the possible
nonzero residues in the local packet argument are roots of a univariate
polynomial supported on one exposed face of the Newton diagram. Different
radii have essentially disjoint horizontal exponent intervals. Thus the
TOTAL number of candidate residues, **summed** over all radii, costs one
horizontal degree and not a product of horizontal degree and the number of
radii. This file also provides the elementary Cauchy--Schwarz estimate used
when each candidate hosts a bounded number of sheets.
-/

open Finset Polynomial
open scoped BigOperators

namespace Erdos104.NewtonPackets

variable {Γ : Type*} [CommRing Γ] [LinearOrder Γ] [IsStrictOrderedRing Γ]

/-- Exponent `i` lies on the face of the Newton diagram exposed by slope `s`. -/
def MinAt (U : Finset ℕ) (ord : ℕ → Γ) (s : Γ) (i : ℕ) : Prop :=
  i∈U ∧ ∀ j∈U, ord i + (i:Γ)*s ≤ ord j + (j:Γ)*s

/-- Every exponent on a face at a larger depth precedes every exponent on a
face at a smaller depth. -/
theorem minAt_anti {U : Finset ℕ} {ord : ℕ → Γ} {s t : Γ} {i j : ℕ}
    (hs : MinAt U ord s i) (ht : MinAt U ord t j) (hst : s<t) : j≤ i := by
  by_contra! h
  have h1 := hs.2 j ht.1
  have h2 := ht.2 i hs.1
  have hi : (i:Γ)<(j:Γ) := by exact_mod_cast h
  nlinarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr hi)]

/-- The widths telescope even if only some of the break depths were tested,
and even if `lo, hi` use just a subset of the exponents attaining a minimum. -/
theorem width_sum (U : Finset ℕ) (ord : ℕ → Γ) (S : Finset Γ) (lo hi : Γ → ℕ) (d : ℕ)
    (hl : ∀ s∈S, MinAt U ord s (lo s)) (hh : ∀ s∈S, MinAt U ord s (hi s))
    (hd : ∀ s∈S, hi s≤d) :
    (∑ s ∈ S, (hi s - lo s)) ≤ d := by
  classical
  let I (s : Γ) := Ico (lo s) (hi s)
  have hdj : (↑S : Set Γ).PairwiseDisjoint I := by
    intro s hs t ht e
    apply disjoint_left.mpr
    intro i h1 h2
    replace h1 := mem_Ico.mp h1; replace h2 := mem_Ico.mp h2
    rcases lt_or_gt_of_ne e with e|e
    · have := minAt_anti (hl _ hs) (hh _ ht) e; omega
    · have := minAt_anti (hl _ ht) (hh _ hs) e; omega
  have hsub : S.biUnion I ⊆ range d := by
    intro i hi; obtain ⟨s,hs,his⟩ := mem_biUnion.mp hi
    exact mem_range.mpr ((mem_Ico.mp his).2.trans_le (hd s hs))
  simpa [card_biUnion hdj, I] using card_le_card hsub

variable {K : Type*} [Field K]

/-- A nonzero residual polynomial supported between `lo` and `hi` has at most
`hi - lo` distinct NONZERO residue roots. -/
theorem nonzero_roots_width (p : K[X]) (hp : p≠0) (B : Finset K) (lo hi : ℕ)
    (hr : ∀ x∈B, x≠0 ∧ p.eval x=0) (hl : ∀ i∈p.support, lo≤ i)
    (hh : p.natDegree≤hi) : B.card ≤ hi - lo := by
  have hdiv : X^lo ∣ p := by
    apply X_pow_dvd_iff.mpr; intro i hii
    by_contra h; exact (not_le_of_gt hii) (hl i (Polynomial.mem_support_iff.mpr h))
  obtain ⟨q,hq⟩ := hdiv
  have hqn : q≠0 := by rintro rfl; simp [hq] at hp
  have hd : lo+q.natDegree≤hi := by simpa [hq,natDegree_mul (pow_ne_zero lo X_ne_zero) hqn] using hh
  apply le_trans _ (show q.natDegree ≤ hi - lo by omega)
  apply card_le_degree_of_subset_roots
  intro x hx; apply (mem_roots hqn).mpr
  obtain ⟨hx0,hp0⟩ := hr x hx
  simp [hq,pow_ne_zero lo hx0,IsRoot.def] at hp0 ⊢
  exact hp0

/-- Degree bound per puncture: summing the candidate nonzero residues over
all depth faces costs at most `d`. The input `p s` is the genuine nonzero
residual after deleting the common vanishing `(T-s)` factor and then setting
`T=s`. It may have a smaller support than the exposed face. -/
theorem residual_count (U : Finset ℕ) (ord : ℕ → Γ) (S : Finset Γ) (p : Γ → K[X]) (R : Γ → Finset K)
    (d : ℕ) (hd : ∀ i∈U, i≤d) (hp : ∀ s∈S, p s≠0)
    (hface : ∀ s∈S, ∀ i∈(p s).support, MinAt U ord s i)
    (hr : ∀ s∈S, ∀ x∈R s, x≠0 ∧ (p s).eval x=0) :
    (∑ s ∈ S, (R s).card) ≤ d := by
  classical
  let lo (s : Γ) := if h : (p s).support.Nonempty then (p s).support.min' h else 0
  let hi (s : Γ) := (p s).natDegree
  have hlo {s : Γ} (hs : s∈S) : lo s ∈ (p s).support := by
    simp only [lo,dif_pos (support_nonempty.mpr (hp s hs))]; exact min'_mem ..
  have hhi {s : Γ} (hs : s∈S) : hi s ∈ (p s).support := natDegree_mem_support_of_nonzero (hp s hs)
  calc
    _ ≤ ∑ s ∈ S, (hi s - lo s) := by
      apply sum_le_sum; intro s hs; apply nonzero_roots_width (p s) (hp s hs) _ _ _ (hr s hs) _ le_rfl
      intro i hi; simp only [lo,dif_pos (support_nonempty.mpr (hp s hs))]; exact min'_le _ _ hi
    _ ≤ _ := width_sum U ord S lo hi d (fun s hs => hface s hs _ (hlo hs))
      (fun s hs => hface s hs _ (hhi hs)) (fun s hs => hd _ (hface s hs _ (hhi hs)).1)

noncomputable section

/-- Initial polynomial of the two-variable substitution along one Newton
face. The outer variable has the exponents tested by the Newton diagram. -/
def facePoly (U : Finset ℕ) (ord : ℕ → Γ) (s : Γ) (f : ℕ → K[X]) : K[X][X] := by
  classical exact ∑ i ∈ U.filter (MinAt U ord s), monomial i (f i)

open Classical in
omit [IsStrictOrderedRing Γ] in
lemma coeff_facePoly {U : Finset ℕ} {ord : ℕ → Γ} {s : Γ} {f : ℕ → K[X]} {i : ℕ} :
    (facePoly U ord s f).coeff i = if MinAt U ord s i then f i else 0 := by
  classical
  by_cases h : MinAt U ord s i
  · simp [facePoly, coeff_monomial, h,h.1]
  · simp [facePoly, coeff_monomial,h]

omit [IsStrictOrderedRing Γ] in
lemma exists_minAt (U : Finset ℕ) (hU : U.Nonempty) (ord : ℕ → Γ) (s : Γ) :
    ∃ i, MinAt U ord s i := by
  obtain ⟨i,hi,h⟩ := U.exists_min_image (fun i : ℕ => ord i + (i:Γ)*s) hU
  exact ⟨i,hi,h⟩

omit [IsStrictOrderedRing Γ] in
lemma facePoly_ne {U : Finset ℕ} (hU : U.Nonempty) (ord : ℕ → Γ) (s : Γ) (f : ℕ → K[X])
    (hf : ∀ i∈U, f i≠0) : facePoly U ord s f≠0 := by
  classical
  obtain ⟨i,hi⟩ := exists_minAt U hU ord s
  intro e; apply hf i hi.1
  simpa [coeff_facePoly,hi] using congrArg (fun p : K[X][X] => p.coeff i) e

/-- A Taylor slice of a bivariate polynomial in its coefficient variable. -/
def slice (P : K[X][X]) (c : K) (j : ℕ) : K[X] :=
  ∑ i ∈ P.support, monomial i (((taylor c) (P.coeff i)).coeff j)

lemma coeff_slice (P : K[X][X]) (c : K) (j i : ℕ) :
    (slice P c j).coeff i = ((taylor c) (P.coeff i)).coeff j := by
  classical
  by_cases h : i∈P.support <;> simp [slice,coeff_monomial,h]
  simp [notMem_support_iff.mp h]

def TaylorOrders (P : K[X][X]) (c : K) : Finset ℕ :=
  P.support.biUnion (fun i => ((taylor c) (P.coeff i)).support)

def vanOrder (P : K[X][X]) (c : K) : ℕ := by
  classical exact if h : (TaylorOrders P c).Nonempty then (TaylorOrders P c).min' h else 0

/-- Evaluate the first nonzero Taylor coefficient at `T=c` (as a polynomial
in `X`). This removes ALL the common factors `(T-c)` from `P(X,T)`. -/
def firstResidual (P : K[X][X]) (c : K) : K[X] := slice P c (vanOrder P c)

lemma orders_nonempty {P : K[X][X]} (hP : P≠0) (c : K) : (TaylorOrders P c).Nonempty := by
  obtain ⟨i,hi⟩ := support_nonempty.mpr hP
  have hu := (Polynomial.comp_X_add_C_ne_zero_iff (t:=c)).mpr (mem_support_iff.mp hi)
  obtain ⟨j,hj⟩ := support_nonempty.mpr hu
  exact ⟨j,mem_biUnion.mpr ⟨i,hi,by simpa [taylor_apply] using hj⟩⟩

lemma firstResidual_ne {P : K[X][X]} (hP : P≠0) (c : K) : firstResidual P c ≠ 0 := by
  classical
  have h : vanOrder P c ∈ TaylorOrders P c := by
    rw [vanOrder,dif_pos (orders_nonempty hP _)]; exact min'_mem ..
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp h
  apply mt (fun e => congrArg (fun p : K[X] => p.coeff i) e)
  simpa only [firstResidual,coeff_slice, coeff_zero] using mem_support_iff.mp hj

lemma slice_vanish {P : K[X][X]} (hP : P≠0) {c : K} {j : ℕ} (hj : j<vanOrder P c) : slice P c j=0 := by
  classical
  ext i; simp only [coeff_slice,coeff_zero]; by_contra he
  have hi : i∈P.support := by
    by_contra hin; rw [notMem_support_iff.mp hin] at he; simp at he
  have hmem : j ∈ TaylorOrders P c := mem_biUnion.mpr ⟨i,hi,mem_support_iff.mpr he⟩
  rw [vanOrder,dif_pos (orders_nonempty hP c)] at hj
  exact (not_le_of_gt hj) (min'_le _ _ hmem)

lemma firstResidual_support {P : K[X][X]} {c : K} : (firstResidual P c).support ⊆ P.support := by
  intro i hi; by_contra hin
  apply mem_support_iff.mp hi
  rw [firstResidual,coeff_slice,notMem_support_iff.mp hin]; simp

/-- Complete exposed-face bound for polynomial initial data, where the common
factor at each specialized `T=c s` is removed by its exact multiplicity. -/
theorem face_residual_count (U : Finset ℕ) (hU : U.Nonempty) (ord : ℕ → Γ) (S : Finset Γ)
    (f : ℕ → K[X]) (c : Γ → K) (R : Γ → Finset K) (d : ℕ) (hd : ∀ i∈U, i≤d)
    (hf : ∀ i∈U, f i≠0) (hr : ∀ s ∈ S, ∀ x∈R s,
      x≠0 ∧ (firstResidual (facePoly U ord s f) (c s)).eval x=0) :
    (∑ s ∈ S, (R s).card) ≤ d := by
  classical
  refine residual_count U ord S _ _ d hd (fun s _ => firstResidual_ne (facePoly_ne hU ord s f hf) _) ?_ hr
  intro s hs i hi; replace hi := firstResidual_support hi
  by_contra h; exact mem_support_iff.mp hi (by simp [coeff_facePoly,h])


variable {α ι : Type*}

open Classical in
omit [CommRing Γ] [IsStrictOrderedRing Γ] [Field K] in
/-- The tag `none` denotes the ball containing the anchor itself, when its
radius is already sufficient. A tag `some (s,x)` denotes a side direction
of normalized residue `x` at depth `s`. Each such side can host `b` packets. -/
theorem one_anchor (A : Finset ι) (tag : ι → Option (Γ × K)) (S : Finset Γ) (R : Γ→Finset K)
    (b d : ℕ) (hr : (∑ s ∈ S, (R s).card) ≤ d)
    (h : ∀ i∈A, ∀ s x, tag i=some (s,x) → s∈S ∧ x∈R s)
    (hn : (A.filter fun i => tag i=none).card ≤ 1)
    (hf : ∀ s∈S, ∀ x∈R s, (A.filter fun i => tag i=some (s,x)).card ≤ b) :
    A.card ≤ 1+b*d := by
  classical
  let T := S.biUnion (fun s => (R s).image (fun x => some (s,x)))
  have ht : T.card≤d := card_biUnion_le.trans ((sum_le_sum fun _ _ => card_image_le).trans hr)
  let B := A.filter (fun i => tag i≠none)
  have hmap : ∀ i∈B, tag i∈T := by
    intro i hi
    obtain ⟨hia,hin⟩ := mem_filter.mp hi
    cases e : tag i with
    | none => exact (hin e).elim
    | some t =>
      obtain ⟨s,x⟩ := t; obtain ⟨hs,hx⟩ := h _ hia _ _ e
      exact mem_biUnion.mpr ⟨s,hs,mem_image_of_mem _ hx⟩
  have hB : B.card ≤ b*T.card := by
    apply card_le_mul_card_image_of_maps_to hmap
    intro t ht; obtain ⟨s,hs,hst⟩ := mem_biUnion.mp ht; obtain ⟨x,hx,e⟩ := mem_image.mp hst
    subst t; apply le_trans _ (hf _ hs _ hx)
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hsum : (A.filter fun i => tag i=none).card+B.card=A.card := card_filter_add_card_filter_not _
  exact hsum ▸ Nat.add_le_add hn (hB.trans (Nat.mul_le_mul_left _ ht))

open Classical in
/-- If the Newton root/sheet certificates hold around every member of a finite
set of punctures, at most `|C|·(1+b*d)` full-depth packets are occupied. -/
theorem packet_card (A : Finset ι) (C : Finset α) (anchor : ι → α) (tag : ι → Option (Γ × K))
    (U : α → Finset ℕ) (ord : α → ℕ → Γ) (S : α → Finset Γ) (f : α → ℕ → K[X])
    (center : α → Γ → K) (R : α → Γ → Finset K) (b d : ℕ)
    (hA : ∀ i∈A, anchor i∈C) (hu : ∀ a∈C, (U a).Nonempty)
    (hd : ∀ a∈C, ∀ j∈U a, j≤d) (hcoef : ∀ a∈C, ∀ j∈U a, f a j ≠0)
    (hw : ∀ a∈C, ∀ s∈S a, ∀ x∈R a s, x≠0 ∧
      (firstResidual (facePoly (U a) (ord a) s (f a)) (center a s)).eval x=0)
    (ht : ∀ i∈A, ∀ s x, tag i=some (s,x) → s∈S (anchor i) ∧ x∈R (anchor i) s)
    (hn : ∀ a∈C, (A.filter (fun i => anchor i=a ∧ tag i=none)).card ≤ 1)
    (hsheet : ∀ a∈C, ∀ s∈S a, ∀ x∈R a s,
      (A.filter (fun i => anchor i=a ∧ tag i=some (s,x))).card ≤ b) :
    A.card ≤ (1+b*d)*C.card := by
  classical
  apply card_le_mul_card_image_of_maps_to hA
  intro a ha
  apply one_anchor _ tag (S a) (R a) b d
  · exact face_residual_count _ (hu _ ha) _ _ _ _ _ _ (hd _ ha) (hcoef _ ha) (hw _ ha)
  · intro i hi s x h
    exact (mem_filter.mp hi).2 ▸ (ht i (mem_filter.mp hi).1 _ _ h)
  · simpa [filter_filter] using hn a ha
  · intro s hs x hx; simpa [filter_filter] using hsheet a ha s hs x hx

/-- Within a layer count marks in each full-depth ball. Here `r x` is its
endpoint population, and at most `b` marks per endpoint may be charged. -/
theorem layer_sq (B : Finset ι) (m r : ι → ℕ) (b : ℕ)
    (hm : ∀ x∈B, m x ≤ b * r x) (hr : ∀ x∈B, 0 < m x → 2≤r x) :
    (∑ x ∈ B, m x)^2 ≤ 2*b^2*B.card*∑ x ∈ B, r x*(r x-1) := by
  have hp {x : ι} (hx : x∈B) : m x^2 ≤ 2*b^2*(r x*(r x-1)) := by
    by_cases hn : m x=0
    · simp [hn]
    · have h2 := hr _ hx (Nat.pos_of_ne_zero hn)
      have h : r x≤2*(r x-1) := by omega
      have h3 : r x^2≤2*(r x*(r x-1)) := by nlinarith [Nat.mul_le_mul_left (r x) h]
      calc
        (m x)^2 ≤ (b*r x)^2 := Nat.pow_le_pow_left (hm x hx) _
        _ = b^2*(r x)^2 := by ring
        _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (b^2) h3]
  calc
    _ ≤ B.card * ∑ x ∈ B, (m x)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ B.card * ∑ x ∈ B, 2*b^2*(r x*(r x-1)) := Nat.mul_le_mul_left _ (sum_le_sum (fun _ hx => hp hx))
    _ = _ := by rw [← mul_sum]; ring

/-- The final conditional aggregate estimate, before inserting the global
pair-height bound. `pack` bounds packets per layer, and `coll` bounds total
distinct ordered pair collisions across all layers. -/
theorem all_layers_sq (L : Finset α) (B : α → Finset ι) (m r : α → ι → ℕ) (b pack coll : ℕ)
    (hb : ∀ l∈L, (B l).card ≤ pack)
    (hm : ∀ l∈L, ∀ x∈B l, m l x ≤ b * r l x)
    (hr : ∀ l∈L, ∀ x∈B l, 0 < m l x → 2≤r l x)
    (hc : (∑ l∈L, ∑ x∈B l, r l x*(r l x-1))≤coll) :
    (∑ l∈L, ∑ x∈B l, m l x)^2 ≤ 2*b^2*pack*L.card*coll := by
  calc
    _ ≤ L.card * ∑ l∈L, (∑ x∈B l, m l x)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ L.card * ∑ l∈L, (2*b^2*pack)*∑ x∈B l, r l x*(r l x-1) := by
      apply Nat.mul_le_mul_left; apply sum_le_sum; intro l hl
      exact (layer_sq _ _ _ _ (hm l hl) (hr l hl)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hb l hl)))
    _ = (2*b^2*pack*L.card)*(∑ l∈L, ∑ x∈B l, r l x*(r l x-1)) := by rw [← mul_sum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

end
end Erdos104.NewtonPackets
