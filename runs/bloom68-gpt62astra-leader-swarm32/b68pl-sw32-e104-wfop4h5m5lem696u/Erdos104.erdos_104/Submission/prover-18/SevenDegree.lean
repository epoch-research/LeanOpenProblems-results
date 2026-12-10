import Submission.SevenFiber

/-! # The joint degree bound from seven true witness pairs

The other sites of each pair lie in the coefficient field. Neither the true witness
centers nor the selected site must already be algebraic, separable, included in a normal
extension, or of globally bounded height. Two-row recovery places the site in the relative
algebraic closure, and the seven-row test bounds the number of embeddings of its *joint*
coordinate field (not the degrees of its coordinates separately).
-/

namespace Erdos104.SevenDegree
open SevenFiber Polynomial

variable {F K L : Type*} [Field F] [Field K] [Field L]

def onPt (f : F →+* K) (p : F × F) : K × K := (f p.1,f p.2)

theorem onPt_injective (f : F →+* K) : Function.Injective (onPt f) := fun _ _ h ↦
  Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

theorem maps_circle (f : F →+* K) {p c : F × F} (h : Circle p c) : Circle (onPt f p) (onPt f c) := by
  simpa only [SevenFiber.Circle, onPt, map_sub, map_mul, map_one] using congrArg f h

private theorem symm_circle {x y : K × K} (h : Circle x y) : Circle y x := by
  dsimp [SevenFiber.Circle] at h ⊢
  linear_combination h

variable [Algebra F K]

/-- Two base-field sites force *both* coordinates of every common unit center to be
algebraic. The leading coefficient needed for the quadratic is forced nonzero even on
the split affine plane. -/
theorem pair_algebraic (a b : F × F) (hab : a ≠ b) (c : K × K)
    (ha : Circle (onPt (algebraMap F K) a) c) (hb : Circle (onPt (algebraMap F K) b) c) :
    IsAlgebraic F c.1 ∧ IsAlgebraic F c.2 := by
  let m := b.2-a.2
  let f := algebraMap F K
  change (c.1-f a.1)*(c.2-f a.2)=1 at ha
  change (c.1-f b.1)*(c.2-f b.2)=1 at hb
  have h : f m * ((c.1-f a.1)*(c.1-f b.1)) = f (a.1-b.1) := by
    simp only [m,map_sub]; linear_combination (c.1-f b.1)*ha-(c.1-f a.1)*hb
  have hn : m ≠ 0 := by
    intro he
    have h1 : 0 = f (a.1-b.1) := by simpa only [he,map_zero,zero_mul] using h
    exact hab (Prod.ext (sub_eq_zero.mp ((map_eq_zero f).mp h1.symm)) (sub_eq_zero.mp he).symm)
  let p : F[X] := (X - C a.1)*(X - C b.1) - C ((a.1-b.1)/m)
  have hp : p ≠ 0 := by
    intro hp
    have ht := congrArg natDegree (sub_eq_zero.mp hp)
    simp [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)] at ht
  have hcx : IsAlgebraic F c.1 := by
    refine ⟨p,hp,?_⟩
    simp only [p,map_sub,map_mul,aeval_X,aeval_C,map_div₀]
    exact sub_eq_zero.mpr ((eq_div_iff ((_root_.map_ne_zero f).mpr hn)).mpr (by rw [mul_comm]; simpa only [map_sub] using h))
  have hax : c.1 - f a.1 ≠ 0 := fun hz ↦ zero_ne_one (by rwa [hz,zero_mul] at ha)
  have hcy : c.2 = (1/(c.1-f a.1)) + f a.2 := by
    apply (sub_eq_iff_eq_add (b := f a.2)).mp
    exact (eq_div_iff hax).mpr ((mul_comm ..).trans ha)
  have hc := mem_algebraicClosure_iff.mpr hcx
  refine ⟨hcx,mem_algebraicClosure_iff.mp ?_⟩
  rw [hcy]
  exact (algebraicClosure F K).add_mem ((algebraicClosure F K).div_mem (one_mem _)
    ((algebraicClosure F K).sub_mem hc ((algebraicClosure F K).algebraMap_mem _)))
    ((algebraicClosure F K).algebraMap_mem _)

abbrev fieldOf (F : Type*) [Field F] [Algebra F K] (p : K × K) : IntermediateField F K :=
  IntermediateField.adjoin F {p.1,p.2}

def AlgebraicPt (F : Type*) [Field F] [Algebra F K] (p : K × K) : Prop :=
  p.1 ∈ algebraicClosure F K ∧ p.2 ∈ algebraicClosure F K

def algPt {p : K × K} (h : AlgebraicPt F p) : (algebraicClosure F K) × (algebraicClosure F K) :=
  (⟨p.1,h.1⟩,⟨p.2,h.2⟩)

def fieldPt (F : Type*) [Field F] [Algebra F K] (p : K × K) : fieldOf F p × fieldOf F p :=
  (⟨p.1,IntermediateField.subset_adjoin _ _ (Set.mem_insert ..)⟩,
   ⟨p.2,IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩)

/-- Two-distinct-values orbit bound on the *whole tuple* gives a joint quadratic
extension, since homomorphisms of the tuple field are determined by their tuple images. -/
theorem degree_of_orbit [CharZero F] (p : K × K) (ha : AlgebraicPt F p)
    (H : AtMostTwo (fun z : AlgebraicClosure F × AlgebraicClosure F ↦
      ∃ f : algebraicClosure F K →ₐ[F] AlgebraicClosure F, onPt f.toRingHom (algPt ha) = z)) :
    FiniteDimensional F (fieldOf F p) ∧ Module.finrank F (fieldOf F p) ≤ 2 := by
  classical
  let A := fieldOf F p
  let T := algebraicClosure F K
  let Ω := AlgebraicClosure F
  have hfin : FiniteDimensional F A := IntermediateField.finiteDimensional_adjoin_pair
    (mem_algebraicClosure_iff'.mp ha.1) (mem_algebraicClosure_iff'.mp ha.2)
  refine ⟨hfin,?_⟩
  have hsub : A ≤ T := le_algebraicClosure F K A
  let : Algebra A T := (IntermediateField.inclusion hsub).toAlgebra
  have : IsScalarTower F A T := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic A T := Algebra.IsAlgebraic.tower_top _ (K := F)
  let φ (f : A →ₐ[F] Ω) := onPt f.toRingHom (fieldPt F p)
  have hφ (f : A →ₐ[F] Ω) : ∃ g : T →ₐ[F] Ω, onPt g.toRingHom (algPt ha) = φ f := by
    obtain ⟨g,rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := T) f
    exact ⟨g,rfl⟩
  have hφi : Function.Injective φ := by
    intro f g H
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    rcases hz with (rfl|hz)
    · exact congrArg Prod.fst H
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact congrArg Prod.snd H
  let : Fintype (A →ₐ[F] Ω) := minpoly.AlgHom.fintype F A Ω
  rw [← Field.finSepDegree_eq_finrank_of_isSeparable, Field.finSepDegree_eq_of_isAlgClosed _ _ Ω,
    Nat.card_eq_fintype_card]
  by_contra! hN
  obtain ⟨f,g,j,_,_,_,hfg,hfj,hgj⟩ := Finset.two_lt_card_iff.mp (by simpa using hN : 2 < (Finset.univ : Finset (A →ₐ[F] Ω)).card)
  rcases H (hφ f) (hφ g) (hφ j) with h|h|h
  · exact hfg (hφi h)
  · exact hfj (hφi h)
  · exact hgj (hφi h)

def originMap (F : Type*) [Field F] [Algebra F K] := algebraMap F (algebraicClosure F K)

private theorem circle_at_alg {x p : K × K} (hx : AlgebraicPt F x) (hp : AlgebraicPt F p)
    (h : Circle x p) : Circle (algPt hx) (algPt hp) := by
  exact Subtype.ext h

private theorem circle_at_base (a : F × F) {p : K × K} (hp : AlgebraicPt F p)
    (h : Circle (onPt (algebraMap F K) a) p) : Circle (onPt (originMap (K := K) F) a) (algPt hp) := by
  exact Subtype.ext h

/-- The actual seven-witness assertion over split coordinates. -/
theorem split_degree [CharZero F] (p : K × K) (a b : Fin 7 → F × F) (q : Fin 7 ↪ K × K)
    (hab : ∀ i, a i ≠ b i) (hp : ∀ i, Circle p (q i))
    (ha : ∀ i, Circle (onPt (algebraMap F K) (a i)) (q i))
    (hb : ∀ i, Circle (onPt (algebraMap F K) (b i)) (q i)) :
    FiniteDimensional F (fieldOf F p) ∧ Module.finrank F (fieldOf F p) ≤ 2 := by
  classical
  let T := algebraicClosure F K
  let Ω := AlgebraicClosure F
  have hq (i) : AlgebraicPt F (q i) := by
    obtain ⟨h1,h2⟩ := pair_algebraic _ _ (hab i) _ (ha i) (hb i)
    exact ⟨mem_algebraicClosure_iff.mpr h1,mem_algebraicClosure_iff.mpr h2⟩
  have hqi : Function.Injective (fun i ↦ algPt (hq i)) := by
    intro i j he
    apply q.injective
    exact congrArg (onPt (algebraMap T K)) he
  have hpa (i) : Circle (onPt (algebraMap T K) (algPt (hq i))) p := symm_circle (hp i)
  obtain ⟨hz,hw⟩ := pair_algebraic _ _ (hqi.ne (by decide : (0 : Fin 7) ≠ 1)) _ (hpa 0) (hpa 1)
  have hp' : AlgebraicPt F p := ⟨mem_algebraicClosure_iff'.mpr (isIntegral_trans _ hz.isIntegral),
    mem_algebraicClosure_iff'.mpr (isIntegral_trans _ hw.isIntegral)⟩
  apply degree_of_orbit p hp'
  let map0 := onPt (algebraMap F Ω)
  let pred := Candidate (fun i c ↦ Circle (map0 (a i)) c ∧ Circle (map0 (b i)) c) Circle
  have test (f : T →ₐ[F] Ω) : pred (onPt f.toRingHom (algPt hp')) := by
    refine ⟨⟨fun i ↦ onPt f.toRingHom (algPt (hq i)), (onPt_injective _).comp hqi⟩,?_⟩
    intro i
    have hl (t : F × F) : map0 t = onPt f.toRingHom (onPt (originMap (K := K) F) t) :=
      Prod.ext (f.commutes t.1).symm (f.commutes t.2).symm
    refine ⟨⟨(hl (a i)).symm ▸ maps_circle _ (circle_at_base _ (hq i) (ha i)),
      (hl (b i)).symm ▸ maps_circle _ (circle_at_base _ (hq i) (hb i))⟩,
      maps_circle _ (circle_at_alg hp' (hq i) (hp i))⟩
  rintro _ _ _ ⟨f,rfl⟩ ⟨g,rfl⟩ ⟨j,rfl⟩
  exact circle_candidates (map0 ∘ a) (map0 ∘ b) (fun i ↦ (onPt_injective _).ne (hab i))
    (by decide) (test f) (test g) (test j)

/-- Cartesian unit condition, for the actual ordered-field snapshot. -/
def Cart {k : Type*} [Field k] (x c : k × k) : Prop := (c.1-x.1)^2+(c.2-x.2)^2=1

omit [Algebra F K] in
theorem maps_cart (f : F →+* K) {p c : F × F} (h : Cart p c) : Cart (onPt f p) (onPt f c) := by
  simpa only [Cart,onPt,map_add,map_pow,map_sub,map_one] using congrArg f h

private theorem symm_cart {x y : K × K} (h : Cart x y) : Cart y x := by
  dsimp [Cart] at h ⊢; linear_combination h

private def splitPt (i : K) (p : K × K) : K × K := (p.1+i*p.2,p.1-i*p.2)

private theorem split_injective [CharZero K] (i : K) (hi : i ^ 2 = -1) :
    Function.Injective (splitPt i) := by
  have hn : i ≠ 0 := by intro h; rw [h] at hi; norm_num at hi
  intro p q he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  dsimp [splitPt] at h1 h2
  apply Prod.ext
  · apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0); linear_combination h1 + h2
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hn); linear_combination h1 - h2

private theorem split_circle (i : K) (hi : i^2=-1) {p q : K × K} (h : Cart p q) :
    Circle (splitPt i p) (splitPt i q) := by
  dsimp [SevenFiber.Circle,splitPt,Cart] at h ⊢
  linear_combination h - (q.2-p.2)^2 * hi

/-- Pair cap in Cartesian coordinates over an arbitrary field of characteristic zero. -/
theorem cart_pair [CharZero K] {a b : K × K} (hab : a ≠ b) :
    AtMostTwo (fun q ↦ Cart a q ∧ Cart b q) := by
  let Ω := AlgebraicClosure K
  let f := algebraMap K Ω
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Ω) (n := 2) (by norm_num)
  let g := splitPt i ∘ onPt f
  have hg := (split_injective i hi).comp (onPt_injective f)
  have H {p q : K × K} (h : Cart p q) : Circle (g p) (g q) := split_circle i hi (maps_cart f h)
  intro u v t hu hv ht
  rcases circle_pair (hg.ne hab) ⟨H hu.1,H hu.2⟩ ⟨H hv.1,H hv.2⟩ ⟨H ht.1,H ht.2⟩ with h|h|h
  · exact Or.inl (hg h)
  · exact Or.inr (Or.inl (hg h))
  · exact Or.inr (Or.inr (hg h))

/-- Cartesian two-site recovery works over *any* characteristic-zero base, including
fields without an intrinsic square root of minus one. -/
theorem cart_algebraic [CharZero F] (a b : F × F) (hab : a ≠ b) (c : K × K)
    (ha : Cart (onPt (algebraMap F K) a) c) (hb : Cart (onPt (algebraMap F K) b) c) :
    IsAlgebraic F c.1 ∧ IsAlgebraic F c.2 := by
  let Ω := AlgebraicClosure K
  let T := algebraicClosure F Ω
  have : IsAlgClosed T := IsAlgClosure.isAlgClosed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:T) (n := 2) (by norm_num)
  let h := algebraMap T Ω
  let f := algebraMap F T
  let g := algebraMap K Ω
  let σ := algebraMap F K
  let κ := splitPt i ∘ onPt f
  have hκ := (split_injective i hi).comp (onPt_injective f)
  have hτ : (h i)^2 = -1 := by simpa using congrArg h hi
  have tower (x : F) : h (f x) = g (σ x) := (IsScalarTower.algebraMap_apply F T Ω x).symm.trans
    (IsScalarTower.algebraMap_apply F K Ω x)
  have fe (p : F × F) : onPt h (κ p) = splitPt (h i) (onPt g (onPt σ p)) := by
    simp only [κ,Function.comp_apply,splitPt,onPt,map_add,map_mul,map_sub,tower]
  let c' := splitPt (h i) (onPt g c)
  have H (p : F × F) (hh : Cart (onPt σ p) c) : Circle (onPt h (κ p)) c' := by
    rw [fe]; exact split_circle _ hτ (maps_cart g hh)
  obtain ⟨hc1,hc2⟩ := pair_algebraic _ _ (hκ.ne hab) c' (H a ha) (H b hb)
  have h1 : c'.1 ∈ T := mem_algebraicClosure_iff'.mpr (isIntegral_trans _ hc1.isIntegral)
  have h2 : c'.2 ∈ T := mem_algebraicClosure_iff'.mpr (isIntegral_trans _ hc2.isIntegral)
  have hn : h i ≠ 0 := by intro hh; rw [hh] at hτ; norm_num at hτ
  have hx : g c.1 = (c'.1+c'.2)/2 := by
    apply (eq_div_iff (by norm_num)).mpr; dsimp [c',splitPt,onPt]; ring
  have hy : g c.2 = (c'.1 - c'.2)/(2*h i) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hn)).mpr; dsimp [c',splitPt,onPt]; ring
  have hx' : g c.1 ∈ T := hx ▸ T.div_mem (T.add_mem h1 h2) (by norm_num)
  have hy' : g c.2 ∈ T := hy ▸ T.div_mem (T.sub_mem h1 h2) (T.mul_mem (by norm_num) i.2)
  exact ⟨(isAlgebraic_algebraMap_iff g.injective).mp (mem_algebraicClosure_iff.mp hx'),
    (isAlgebraic_algebraMap_iff g.injective).mp (mem_algebraicClosure_iff.mp hy')⟩

/-- Seven *Cartesian* witness pairs give a quadratic at most *joint real coordinate*
extension. Its nontrivial automorphism, if any, acts within that same real field. -/
theorem cart_degree [CharZero F] (p : K × K) (a b : Fin 7 → F × F) (q : Fin 7 ↪ K × K)
    (hab : ∀ i, a i ≠ b i) (hp : ∀ i, Cart p (q i))
    (ha : ∀ i, Cart (onPt (algebraMap F K) (a i)) (q i))
    (hb : ∀ i, Cart (onPt (algebraMap F K) (b i)) (q i)) :
    FiniteDimensional F (fieldOf F p) ∧ Module.finrank F (fieldOf F p) ≤ 2 := by
  classical
  let T := algebraicClosure F K
  let Ω := AlgebraicClosure F
  have hq (i) : AlgebraicPt F (q i) := by
    obtain ⟨h1,h2⟩ := cart_algebraic _ _ (hab i) _ (ha i) (hb i)
    exact ⟨mem_algebraicClosure_iff.mpr h1,mem_algebraicClosure_iff.mpr h2⟩
  have hqi : Function.Injective (fun i ↦ algPt (hq i)) := by
    intro i j he; apply q.injective; exact congrArg (onPt (algebraMap T K)) he
  have hpa (i) : Cart (onPt (algebraMap T K) (algPt (hq i))) p := symm_cart (hp i)
  obtain ⟨hz,hw⟩ := cart_algebraic _ _ (hqi.ne (by decide : (0 : Fin 7) ≠ 1)) _ (hpa 0) (hpa 1)
  have hp' : AlgebraicPt F p := ⟨mem_algebraicClosure_iff'.mpr (isIntegral_trans _ hz.isIntegral),
    mem_algebraicClosure_iff'.mpr (isIntegral_trans _ hw.isIntegral)⟩
  apply degree_of_orbit p hp'
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Ω) (n := 2) (by norm_num)
  let m0 := splitPt u ∘ onPt (algebraMap F Ω)
  let pred := Candidate (fun i c ↦ Circle (m0 (a i)) c ∧ Circle (m0 (b i)) c) Circle
  have test (f : T →ₐ[F] Ω) : pred (splitPt u (onPt f.toRingHom (algPt hp'))) := by
    let v i := splitPt u (onPt f.toRingHom (algPt (hq i)))
    refine ⟨⟨v, (split_injective u hu).comp ((onPt_injective _).comp hqi)⟩,?_⟩
    intro j
    have hl (t : F × F) : onPt (algebraMap F Ω) t = onPt f.toRingHom (onPt (originMap (K := K) F) t) :=
      Prod.ext (f.commutes t.1).symm (f.commutes t.2).symm
    have test1 (t : F × F) (ht : Cart (onPt (algebraMap F K) t) (q j)) : Circle (m0 t) (v j) := by
      apply split_circle u hu
      rw [hl]; exact maps_cart _ (show Cart _ (algPt (hq j)) from Subtype.ext ht)
    exact ⟨⟨test1 (a j) (ha j),test1 (b j) (hb j)⟩,
      split_circle u hu (maps_cart f.toRingHom (show Cart (algPt hp') (algPt (hq j)) from Subtype.ext (hp j)))⟩
  rintro _ _ _ ⟨f,rfl⟩ ⟨g,rfl⟩ ⟨j,rfl⟩
  have h := circle_candidates (m0 ∘ a) (m0 ∘ b)
    (fun i ↦ ((split_injective u hu).comp (onPt_injective _)).ne (hab i)) (by decide) (test f) (test g) (test j)
  rcases h with h|h|h
  · exact Or.inl (split_injective u hu h)
  · exact Or.inr (Or.inl (split_injective u hu h))
  · exact Or.inr (Or.inr (split_injective u hu h))

end Erdos104.SevenDegree
