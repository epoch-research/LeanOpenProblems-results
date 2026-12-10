import FormalConjecturesUtil

/-! # Extracting full pair-product identities from a dense linear design

With at most `N` sites per slot and at least `N²/K` events, pair-injectivity
ensures that every bilinear equation on marked pairs extends to the full
support product after a positive-density restriction. Constants depend only
on `K` and the sum of the slot feature dimensions, not on `N` or on the list
of equations. -/

namespace Erdos101.FeatureCarrier
open Finset Function
open scoped Classical

variable {k V I X E Y : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Feature span of the sites used by these events. -/
noncomputable def spanAt (f : E → V) (T : Finset E) : Submodule k V :=
  Submodule.span k (f '' (T : Set E))

lemma spanAt_mono (f : E → V) {T F : Finset E} (h : T ⊆ F) :
    spanAt (k := k) f T ≤ spanAt f F := by
  apply Submodule.span_mono
  rintro _ ⟨e, he, rfl⟩; exact ⟨e,h he,rfl⟩

section Rank
variable [Fintype I] [FiniteDimensional k V]

noncomputable def weight (f : I → E → V) (T : Finset E) : ℕ :=
  ∑ i, Module.finrank k (spanAt (k := k) (f i) T)

theorem weight_drop (f : I → E → V) (T F : Finset E) (ht : T ⊆ F) (i : I)
    (S : Submodule k V) (hkeep : ∀ e ∈ T, f i e ∈ S) (ho : ∃ e ∈ F, f i e ∉ S) :
    weight (k := k) f T < weight (k := k) f F := by
  have ha : spanAt (k := k) (f i) T ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩; exact hkeep e he
  obtain ⟨e,he,hne⟩ := ho
  apply sum_lt_sum (fun j _ ↦ Submodule.finrank_mono (spanAt_mono (k := k) (f j) ht))
  refine ⟨i,mem_univ _,Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (spanAt_mono _ ht) fun h ↦ hne (ha (h ?_)))⟩
  exact Submodule.subset_span ⟨e,he,rfl⟩

theorem weight_le_dim (f : I → E → V) (T : Finset E) :
    weight (k := k) f T ≤ Fintype.card I * Module.finrank k V := by
  calc
    _ ≤ ∑ _ : I, Module.finrank k V := sum_le_sum (fun i _ ↦ Submodule.finrank_le (spanAt (k := k) (f i) T))
    _ = _ := by simp
end Rank

/-- A two-step row shadow of quadratic size: for at least one occurring left
site, the union of right-site fibers of its incident events covers a
positive fraction of all events. -/
theorem row_shadow (W : Finset E) (l : E → X) (r : E → Y) (hw : W.Nonempty)
    (hp : Set.InjOn (fun e ↦ (l e,r e)) (W : Set E)) :
    ∃ x ∈ W.image l, ∃ T ⊆ W, (∀ e ∈ T, ∃ w ∈ W, l w = x ∧ r w = r e) ∧
      W.card^2 ≤ (W.image r).card * (W.image l).card * T.card := by
  classical
  let L := W.image l
  let R := W.image r
  let ws := fun x ↦ W.filter (fun e ↦ l e = x)
  let deg := fun y ↦ (W.filter (fun e ↦ r e = y)).card
  let m := fun x ↦ ∑ e ∈ ws x, deg (r e)
  have hl : Set.MapsTo l (W : Set E) (L : Set X) := fun _ he ↦ mem_image_of_mem _ he
  have hr : Set.MapsTo r (W : Set E) (R : Set Y) := fun _ he ↦ mem_image_of_mem _ he
  have hsum : W.card = ∑ y ∈ R, deg y := card_eq_sum_card_fiberwise hr
  have hsq : (∑ x ∈ L, m x) = ∑ y ∈ R, deg y ^ 2 := by
    calc
      _ = ∑ e ∈ W, deg (r e) := sum_fiberwise_of_maps_to hl _
      _ = ∑ y ∈ R, ∑ e ∈ W.filter (fun e ↦ r e = y), deg (r e) :=
        (sum_fiberwise_of_maps_to hr _).symm
      _ = _ := by
        apply sum_congr rfl; intro y hy
        calc
          _ = ∑ _ ∈ W.filter (fun e ↦ r e = y), deg y := sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]
          _ = _ := by simp [deg,pow_two]
  obtain ⟨x,hx,hmax⟩ := exists_max_image L m (hw.image l)
  let B := (ws x).image r
  let T := W.filter (fun e ↦ r e ∈ B)
  have hm : m x = T.card := by
    have hinj : Set.InjOn r (ws x : Set E) := by
      intro a ha b hb h
      obtain ⟨haw,hax⟩ := mem_filter.mp ha
      obtain ⟨hbw,hbx⟩ := mem_filter.mp hb
      exact hp haw hbw (Prod.ext (hax.trans hbx.symm) h)
    calc
      _ = ∑ y ∈ B, deg y := (sum_image hinj).symm
      _ = _ := by
        rw [card_eq_sum_card_fiberwise (show Set.MapsTo r (T : Set E) (B : Set Y) from
          fun _ he ↦ (mem_filter.mp he).2)]
        apply sum_congr rfl; intro y hy
        apply congrArg Finset.card; ext e; simp only [T,mem_filter,and_assoc]
        exact ⟨fun ⟨hw,he⟩ ↦ ⟨hw,he ▸ hy,he⟩,fun ⟨hw,_,he⟩ ↦ ⟨hw,he⟩⟩
  refine ⟨x,hx,T,filter_subset _ _,?_,?_⟩
  · intro e he
    obtain ⟨w,hw,hwe⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,hwe⟩
  · calc
      _ = (∑ y ∈ R, deg y)^2 := congrArg (· ^ 2) hsum
      _ ≤ R.card * ∑ y ∈ R, deg y^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ R.card * (L.card * m x) := Nat.mul_le_mul_left _ (by
        rw [← hsq]; exact sum_le_card_nsmul L m (m x) hmax)
      _ = _ := by rw [hm]; exact (mul_assoc _ _ _).symm

/-- Cost of one rank-reducing restriction. -/
def shock (K : ℕ) : ℕ := 4*(K+1)^2

lemma le_shock (K : ℕ) : K ≤ shock K := by unfold shock; nlinarith
lemma le_iter (K d : ℕ) : K ≤ shock^[d] K := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_shock _)

/-- Robust rank stabilization: on the terminal restriction, every further
subset of density at least `1 / shock L` still spans in every slot. -/
theorem dense_terminal [Fintype I] [FiniteDimensional k V]
    (f : I → E → V) (F : Finset E) (N K D : ℕ)
    (hD : weight (k := k) f F ≤ D) (hK : N^2 ≤ K * F.card) :
    ∃ T ⊆ F, ∃ L ≤ shock^[D] K, N^2 ≤ L*T.card ∧
      ∀ U ⊆ T, N^2 ≤ shock L * U.card → weight (k := k) f T ≤ weight (k := k) f U := by
  classical
  induction D generalizing F K with
  | zero => exact ⟨F,Subset.rfl,K,le_rfl,hK,fun _ _ _ ↦ hD.trans (Nat.zero_le _)⟩
  | succ d ih =>
    by_cases good : ∀ U ⊆ F, N^2 ≤ shock K * U.card → weight (k := k) f F ≤ weight (k := k) f U
    · exact ⟨F,Subset.rfl,K,le_iter _ _,hK,good⟩
    · push Not at good
      obtain ⟨U,hUF,hU,hlt⟩ := good
      obtain ⟨T,hTU,L,hL,hN,hT⟩ := ih U (shock K) (by omega) hU
      exact ⟨T,hTU.trans hUF,L,by rwa [iterate_succ_apply],hN,hT⟩

#print axioms dense_terminal

section Product
variable [Fintype I] [FiniteDimensional k V]

/-- All marked-pair bilinear identities extend to full pair-product identities,
with feature vectors assigned to the **sites**, not independently to events. -/
def Rectangular (p : I → E → X) (v : I → X → V) (T : Finset E) : Prop :=
  ∀ i j, i ≠ j → ∀ B : V →ₗ[k] V →ₗ[k] k,
  (∀ e ∈ T, B (v i (p i e)) (v j (p j e)) = 0) →
  ∀ a ∈ T, ∀ b ∈ T, B (v i (p i a)) (v j (p j b)) = 0

/-- On any stabilized dense subset, a non-rectangular bilinear equation would
force a rank drop. First retain the left kernel if large. Otherwise use the
two-step shadow at a left site outside that kernel for a large right kernel. -/
theorem rectangular_of_stable (p : I → E → X) (v : I → X → V) (F : Finset E) (N L : ℕ)
    (hn : ∀ i, (F.image (p i)).card ≤ N)
    (hp : ∀ i j, i ≠ j → Set.InjOn (fun e ↦ (p i e,p j e)) (F : Set E))
    (hd : N^2 ≤ L*F.card)
    (hst : ∀ U ⊆ F, N^2 ≤ shock L * U.card →
      weight (k := k) (fun i e ↦ v i (p i e)) F ≤ weight (k := k) (fun i e ↦ v i (p i e)) U) :
    Rectangular (k := k) p v F := by
  classical
  let f := fun i e ↦ v i (p i e)
  intro i j hij B hB a ha b hb
  by_contra bad
  let S := (B.flip (f j b)).ker
  have hA : f i a ∉ S := bad
  let R := F.filter (fun e ↦ f i e ∈ S)
  let W := F.filter (fun e ↦ f i e ∉ S)
  have hsum : R.card + W.card = F.card := card_filter_add_card_filter_not _
  have hW : W ⊆ F := filter_subset _ _
  have hR : R ⊆ F := filter_subset _ _
  have hn0 : 0 < N := (card_pos.mpr ((show F.Nonempty from ⟨a,ha⟩).image (p i))).trans_le (hn i)
  by_cases hr : F.card ≤ 2*R.card
  · have h := weight_drop f R F hR i S (fun e he ↦ (mem_filter.mp he).2) ⟨a,ha,hA⟩
    apply (not_le.mpr h) (hst R hR ?_)
    calc
      _ ≤ L*(2*R.card) := hd.trans (Nat.mul_le_mul_left _ hr)
      _ = (2*L)*R.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold shock; nlinarith)
  · have hMW : F.card ≤ 2*W.card := by omega
    obtain ⟨x,hx,T,hTW,hm,hs⟩ := row_shadow W (p i) (p j) ⟨a,mem_filter.mpr ⟨ha,hA⟩⟩ ((hp i j hij).mono hW)
    obtain ⟨u,hu,hux⟩ := mem_image.mp hx
    let S' := (B (v i x)).ker
    have hT : T ⊆ F := hTW.trans hW
    have hsmall : weight (k := k) f T < weight (k := k) f F := by
      apply weight_drop f T F hT j S'
      · intro e he
        obtain ⟨w,hw,hwx,hwe⟩ := hm e he
        change B (v i x) (v j (p j e))=0
        rw [← hwx,← hwe]; exact hB w (hW hw)
      · refine ⟨b,hb,?_⟩
        have hbad := (mem_filter.mp hu).2
        change B (v i x) (f j b) ≠ 0
        rw [← hux]; exact hbad
    apply (not_le.mpr hsmall) (hst T hT ?_)
    have hwN : ∀ t, (W.image (p t)).card ≤ N := fun t ↦ (card_le_card (image_subset_image hW)).trans (hn t)
    have hwSq : W.card^2 ≤ N^2 * T.card := hs.trans (Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.mul_le_mul (hwN j) (hwN i)))
    have hWden : N^2 ≤ (2*L)*W.card := calc
      _ ≤ L * (2*W.card) := hd.trans (Nat.mul_le_mul_left _ hMW)
      _ = _ := by ring
    apply Nat.le_of_mul_le_mul_right (c := N^2) _ (by positivity)
    calc
      _ = (N^2)^2 := (pow_two _).symm
      _ ≤ ((2*L)*W.card)^2 := Nat.pow_le_pow_left hWden 2
      _ = (2*L)^2 * W.card^2 := mul_pow _ _ _
      _ ≤ (2*L)^2 * (N^2 * T.card) := Nat.mul_le_mul_left _ hwSq
      _ = (4*L^2*T.card)*N^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold shock; nlinarith))

/-- A positive-density subdesign rectangular for *every* pair and bilinear
identity. Quantitative bound depends only on input reciprocal density, number
of slots and feature dimension. -/
theorem exists_rectangular (p : I → E → X) (v : I → X → V) (F : Finset E) (N K : ℕ)
    (hn : ∀ i, (F.image (p i)).card ≤ N)
    (hp : ∀ i j, i ≠ j → Set.InjOn (fun e ↦ (p i e,p j e)) (F : Set E))
    (hd : N^2 ≤ K*F.card) :
    ∃ T ⊆ F, N^2 ≤ shock^[Fintype.card I * Module.finrank k V] K * T.card ∧
      Rectangular (k := k) p v T := by
  classical
  let f := fun i e ↦ v i (p i e)
  obtain ⟨T,hT,L,hL,hD,hst⟩ := dense_terminal (k := k) f F N K _ (weight_le_dim f F) hd
  refine ⟨T,hT,hD.trans (Nat.mul_le_mul_right _ hL), rectangular_of_stable p v T N L ?_ ?_ hD hst⟩
  · exact fun i ↦ (card_le_card (Finset.image_subset_image hT)).trans (hn i)
  · exact fun i j hij ↦ (hp i j hij).mono hT
end Product

#print axioms row_shadow
#print axioms exists_rectangular

section Polynomial
variable {A : Type*} [Fintype A]

/-- Coefficients of a finite polynomial, applied as a two-slot bilinear
functional on its left- and right-monomial features. -/
noncomputable def coefficientForm {α : Type*} [Fintype α] (c : α → k) :
    ((α ⊕ α) → k) →ₗ[k] ((α ⊕ α) → k) →ₗ[k] k :=
  LinearMap.mk₂ k (fun u w ↦ ∑ a, c a * u (.inl a) * w (.inr a))
    (fun _ _ _ ↦ by simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply,mul_add,sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)

noncomputable def features (U : Finset ((A ⊕ A) →₀ ℕ)) (x : A → k) : (↥U ⊕ ↥U) → k :=
  Sum.elim (fun d ↦ ∏ a, x a ^ d.val (.inl a)) (fun d ↦ ∏ a, x a ^ d.val (.inr a))

lemma evaluation_as_form (U : Finset ((A ⊕ A) →₀ ℕ)) (Q : MvPolynomial (A ⊕ A) k)
    (hQ : Q.support ⊆ U) (x y : A → k) :
    MvPolynomial.eval (Sum.elim x y) Q =
      coefficientForm (fun d : ↥U ↦ Q.coeff d.val) (features U x) (features U y) := by
  classical
  rw [MvPolynomial.eval_eq']
  rw [sum_subset hQ (fun d _ hd ↦ by simp [MvPolynomial.notMem_support_iff.mp hd])]
  rw [sum_subtype U (fun _ ↦ Iff.rfl)]
  apply sum_congr rfl; intro d _
  rw [Fintype.prod_sum_type]; exact (mul_assoc _ _ _).symm

/-- Positive-density extraction turning EVERY marked-pair polynomial identity
with a prescribed monomial support bound into an identity on full products. -/
theorem polynomial_rectangular [Fintype I] (p : I → E → X) (v : I → X → A → k)
    (U : Finset ((A ⊕ A) →₀ ℕ)) (F : Finset E) (N K : ℕ)
    (hn : ∀ i, (F.image (p i)).card ≤ N)
    (hp : ∀ i j, i ≠ j → Set.InjOn (fun e ↦ (p i e,p j e)) (F : Set E))
    (hd : N^2 ≤ K*F.card) :
    ∃ T ⊆ F, N^2 ≤ shock^[Fintype.card I * (U.card + U.card)] K * T.card ∧
      ∀ i j, i ≠ j → ∀ Q : MvPolynomial (A ⊕ A) k, Q.support ⊆ U →
      (∀ e ∈ T, MvPolynomial.eval (Sum.elim (v i (p i e)) (v j (p j e))) Q = 0) →
      ∀ a ∈ T, ∀ b ∈ T, MvPolynomial.eval (Sum.elim (v i (p i a)) (v j (p j b))) Q = 0 := by
  classical
  obtain ⟨T,hT,hD,hR⟩ := exists_rectangular (k := k) p (fun i x ↦ features U (v i x)) F N K hn hp hd
  refine ⟨T,hT,by simpa only [Module.finrank_pi,Fintype.card_sum,Fintype.card_coe] using hD,?_⟩
  intro i j hij Q hQ hs a ha b hb
  simp_rw [evaluation_as_form U Q hQ] at hs ⊢
  exact hR i j hij _ hs a ha b hb
end Polynomial

section Perspective
open Matrix
variable {J : Type*}

/-- Concurrency of a list of homogeneous plane line covectors, zero allowed. -/
def Concurrent (L : J → Fin 3 → k) : Prop :=
  ∃ z : Fin 3 → k, z ≠ 0 ∧ ∀ j, L j ⬝ᵥ z = 0

/-- All `3×3` minors vanish iff the line covectors have a common projective
point. Valid for any number of covectors, including rank 0 and rank 1 cases. -/
theorem concurrent_iff (L : J → Fin 3 → k) :
    Concurrent L ↔ ∀ a b c, L a ⬝ᵥ L b ⨯₃ L c = 0 := by
  classical
  constructor
  · rintro ⟨z,hz,hL⟩ a b c
    rw [triple_product_eq_det]
    apply (Matrix.exists_mulVec_eq_zero_iff (M := (![L a,L b,L c] : Matrix (Fin 3) (Fin 3) k))).mp
    refine ⟨z,hz,funext fun i ↦ ?_⟩
    fin_cases i <;> first | exact hL a | exact hL b | exact hL c
  · intro h
    by_cases hpair : ∃ a b, L a ⨯₃ L b ≠ 0
    · obtain ⟨a,b,hp⟩ := hpair; exact ⟨_,hp,fun j ↦ h j a b⟩
    · push Not at hpair
      by_cases hfull : ∃ (a : J) (w : Fin 3 → k), L a ⨯₃ w ≠ 0
      · obtain ⟨a,w,hp⟩ := hfull; refine ⟨_,hp,fun j ↦ ?_⟩
        rw [← triple_product_permutation, hpair, dotProduct_zero]
      · push Not at hfull
        refine ⟨(![0,1,0] : Fin 3 → k) ⨯₃ ![0,0,1], ?_, fun j ↦ ?_⟩
        · intro hv; have hh := congrFun hv 0; simp [cross_apply] at hh
        · rw [← triple_product_permutation, hfull, dotProduct_zero]

/-- The family of polynomial tests defining perspective. -/
noncomputable def testPolynomial (a b c : J) : MvPolynomial ((J × Fin 3) ⊕ (J × Fin 3)) k :=
  let L := fun j ↦ (fun t ↦ MvPolynomial.X (.inl (j,t))) ⨯₃ (fun t ↦ MvPolynomial.X (.inr (j,t)))
  L a ⬝ᵥ L b ⨯₃ L c

theorem test_eval (a b c : J) (x y : J × Fin 3 → k) :
    let L := fun j ↦ (fun t ↦ x (j,t)) ⨯₃ (fun t ↦ y (j,t))
    MvPolynomial.eval (Sum.elim x y) (testPolynomial a b c) = L a ⬝ᵥ L b ⨯₃ L c := by
  dsimp only [testPolynomial]; simp [cross_apply]

noncomputable def perspectiveSupport [Fintype J] : Finset (((J × Fin 3) ⊕ (J × Fin 3)) →₀ ℕ) :=
  univ.biUnion (fun a : J ↦ univ.biUnion (fun b : J ↦ univ.biUnion (fun c : J ↦
    (testPolynomial (k := k) a b c).support)))

lemma test_support_subset [Fintype J] (a b c : J) :
    (testPolynomial (k := k) a b c).support ⊆ perspectiveSupport (k := k) (J := J) := by
  intro z hz
  exact mem_biUnion.mpr ⟨a,mem_univ _,mem_biUnion.mpr ⟨b,mem_univ _,mem_biUnion.mpr ⟨c,mem_univ _,hz⟩⟩⟩

/-- For a dense family of `J` synchronized projective tuples, if paired tuples
on each marked event are perspective across all views in `J`, then on a dense
subfamily *every* cross-slot pair is perspective, not merely the marked pairs.
No algebraic assumptions on the trajectories, genericity of centers, or bound
on accidental coincidences are needed for this extraction. -/
theorem perspective_subdesign [Fintype I] [Fintype J] (p : I → E → X)
    (v : I → X → J → Fin 3 → k) (F : Finset E) (N K : ℕ)
    (hn : ∀ i, (F.image (p i)).card ≤ N)
    (hp : ∀ i j, i ≠ j → Set.InjOn (fun e ↦ (p i e,p j e)) (F : Set E))
    (hd : N^2 ≤ K*F.card)
    (hc : ∀ i j, i ≠ j → ∀ e ∈ F, Concurrent (fun q ↦ v i (p i e) q ⨯₃ v j (p j e) q)) :
    ∃ T ⊆ F, N^2 ≤ shock^[Fintype.card I * (2*(perspectiveSupport (J := J) (k := k)).card)] K * T.card ∧
      ∀ i j, i ≠ j → ∀ a ∈ T, ∀ b ∈ T, Concurrent (fun q ↦ v i (p i a) q ⨯₃ v j (p j b) q) := by
  classical
  let U := perspectiveSupport (J := J) (k := k)
  let w := fun (i : I) (x : X) (t : J × Fin 3) ↦ v i x t.1 t.2
  obtain ⟨T,hT,hD,hR⟩ := polynomial_rectangular (k := k) p w U F N K hn hp hd
  refine ⟨T,hT,by simpa only [two_mul,U] using hD,?_⟩
  intro i j hij a ha b hb
  apply (concurrent_iff _).mpr; intro q r s
  have htest := hR i j hij (testPolynomial q r s) (test_support_subset q r s) (fun e he ↦ ?_) a ha b hb
  · rw [test_eval] at htest; exact htest
  · rw [test_eval]; exact (concurrent_iff _).mp (hc i j hij e (hT he)) q r s
end Perspective

#print axioms perspective_subdesign


section Visiting
variable {C : Type*} [Fintype I] [FiniteDimensional k V]

/-- With one static slot and a nonempty set of visiting slots, all retained
visitors have the same locus.  `hcap` is a pairwise intersection bound, e.g.
an affine Bézout bound for distinct irreducible plane curves. The curve test
must have a bilinear feature representation (e.g. degree-bounded Veronese
monomials against coefficient vectors), with feature dimension independent
of the number of events. -/
theorem common_visiting_locus (p : I → E → X) (v : I → X → V) (F : Finset E)
    (N K D : ℕ) (s : I) (visitors : Finset I) (hv : visitors.Nonempty)
    (hs : s ∉ visitors) (locus : C → Set X) (label : I → X → C)
    (test : I → V →ₗ[k] V →ₗ[k] k)
    (hcode : ∀ j ∈ visitors, ∀ x y, x ∈ locus (label j y) ↔ test j (v s x) (v j y) = 0)
    (hvis : ∀ j ∈ visitors, ∀ e ∈ F, p s e ∈ locus (label j (p j e)))
    (hcap : ∀ c b, c ≠ b → ∀ U : Finset X, (∀ x ∈ U, x ∈ locus c ∧ x ∈ locus b) → U.card ≤ D)
    (hn : ∀ i, (F.image (p i)).card ≤ N)
    (hp : ∀ i j, i ≠ j → Set.InjOn (fun e ↦ (p i e,p j e)) (F : Set E))
    (hd : N^2 ≤ K*F.card)
    (hsize : D * shock^[Fintype.card I * Module.finrank k V] K < N) :
    ∃ T ⊆ F, N^2 ≤ shock^[Fintype.card I * Module.finrank k V] K * T.card ∧
      ∃ c, ∀ j ∈ visitors, ∀ e ∈ T, label j (p j e) = c := by
  classical
  let L := shock^[Fintype.card I * Module.finrank k V] K
  change D*L < N at hsize
  obtain ⟨T,hT,hD,hR⟩ := exists_rectangular (k := k) p v F N K hn hp hd
  change N^2 ≤ L*T.card at hD
  obtain ⟨j₀,hj₀⟩ := hv
  have hsj : ∀ j ∈ visitors, s ≠ j := fun _ hj h ↦ hs (h ▸ hj)
  let A := T.image (p s)
  have hAN : T.card ≤ A.card * N := calc
    _ ≤ (A ×ˢ (T.image (p j₀))).card := card_le_card_of_injOn _ (fun e he ↦
        mem_product.mpr ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩) ((hp s j₀ (hsj _ hj₀)).mono hT)
    _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul_left _ ((card_le_card (image_subset_image hT)).trans (hn _))
  have hn' : N ≤ L*A.card := by
    apply Nat.le_of_mul_le_mul_right (c := N) _ (by omega)
    simpa only [← pow_two,mul_assoc] using hD.trans (Nat.mul_le_mul_left L hAN)
  have hA : D < A.card := by
    by_contra! h; have := hn'.trans (Nat.mul_le_mul_left L h); rw [mul_comm] at this; omega
  have hN : 0 < N := by omega
  have heT : T.Nonempty := by
    by_contra ht; rw [not_nonempty_iff_eq_empty.mp ht,card_empty,mul_zero] at hD; nlinarith
  obtain ⟨e₀,he₀⟩ := heT
  have hall : ∀ j ∈ visitors, ∀ e ∈ T, ∀ x ∈ A, x ∈ locus (label j (p j e)) := by
    intro j hj e he x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (hcode j hj _ _).mpr (hR s j (hsj j hj) (test j)
      (fun w hw ↦ (hcode j hj _ _).mp (hvis _ hj w (hT hw))) a ha e he)
  refine ⟨T,hT,hD,label j₀ (p j₀ e₀),?_⟩
  intro j hj e he; by_contra hne
  exact (not_le.mpr hA) (hcap _ _ hne A (fun x hx ↦ ⟨hall _ hj e he x hx,hall _ hj₀ e₀ he₀ x hx⟩))
end Visiting

#print axioms common_visiting_locus
end Erdos101.FeatureCarrier
