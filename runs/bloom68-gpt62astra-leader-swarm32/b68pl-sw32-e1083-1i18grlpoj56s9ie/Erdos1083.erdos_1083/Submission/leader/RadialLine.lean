import Submission.RadialForms

/-! Linear carrier case and finite scale assembly for the radial cone incidence
 bound in dimension three. -/

namespace Erdos1083.RadialLine

open Finset MvPolynomial Module

variable {K σ : Type*} [Field K]

/-- A whole affine ruling on a homogeneous zero locus generates the plane
 spanned by that ruling and the origin, including the exceptional direction. -/
theorem zeros_on_span [Infinite K] {f : MvPolynomial σ K} (hf : f.IsHomogeneous f.totalDegree)
    (u v : σ → K) (hline : ∀ t : K, eval (u+t • v) f = 0) :
    ∀ x ∈ Submodule.span K {u,v}, eval x f = 0 := by
  intro x hx
  rcases Submodule.mem_span_pair.mp hx with ⟨s,t,rfl⟩
  have hs' (c : K) (hc : c ≠ 0) : eval (c • u + t • v) f = 0 := by
    have hvec : c • (u+(t/c) • v) = c • u + t • v := by
      rw [smul_add, smul_smul, show c * (t/c) = t by field_simp]
    simpa [hvec, hline] using RadialForms.eval_smul hf (u+(t/c) • v) c
  let phi : σ → Polynomial K := fun i => Polynomial.X*Polynomial.C (u i)+Polynomial.C (t*v i)
  let H := eval₂ Polynomial.C phi f
  have he (s : K) : Polynomial.eval s H = eval (s • u + t • v) f := by
    change ((Polynomial.evalRingHom s)) (eval₂ Polynomial.C phi f) = _
    rw [eval₂_comp_left]
    have hC : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id K := by ext z; simp
    have ht : ⇑(Polynomial.evalRingHom s) ∘ phi = s • u + t • v := by
      funext i; simp [phi]; ring
    rw [hC, eval₂_id, ht]
  have hz : H = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro c hc
    change Polynomial.eval c H = 0
    rw [he, hs' c (by simpa using hc)]
  rw [←he,hz,Polynomial.eval_zero]

/-- Any codimension-one vector subspace of `K³` is the zero set of a degree
 one polynomial. -/
theorem polynomial_hyperplane (W : Submodule K (Fin 3 → K)) (hw : finrank K W = 2) :
    ∃ p : MvPolynomial (Fin 3) K, p.totalDegree = 1 ∧
      ∀ x, eval x p = 0 ↔ x ∈ W := by
  have hQ := W.finrank_quotient_add_finrank
  simp [hw] at hQ
  let e : ((Fin 3 → K) ⧸ W) ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let L := e.toLinearMap.comp W.mkQ
  have hker : L.ker = W := (LinearMap.ker_comp_of_ker_eq_bot _ e.ker).trans W.ker_mkQ
  let p : MvPolynomial (Fin 3) K := ∑ i, C (L ((Pi.basisFun K (Fin 3)) i)) * X i
  have hev x : eval x p = L x := by
    conv_rhs => rw [←(Pi.basisFun K (Fin 3)).sum_repr x]
    simp [p, mul_comm]
  have hp : p ≠ 0 := by
    intro h
    have hL : L = 0 := LinearMap.ext fun x => by simpa [h] using (hev x).symm
    rw [hL,LinearMap.ker_zero] at hker
    have hh : finrank K (⊤ : Submodule K (Fin 3 → K)) = 2 := hker ▸ hw
    simp at hh
  have hp1 : p.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X _ _)
  refine ⟨p,hp1.totalDegree hp,fun x => ?_⟩
  rw [hev, ← LinearMap.mem_ker, hker]

/-- A cone defined by a nonlinear irreducible homogeneous polynomial in three
 variables has no off-vertex line: if `u+t*v` is a whole line of zeros then
 the offset `u` is a multiple of `v` (or `v=0`, excluded). -/
theorem line_through_vertex [IsAlgClosed K] {f : MvPolynomial (Fin 3) K} (hf : Irreducible f)
    (hdegree : 1 < f.totalDegree) (hhom : f.IsHomogeneous f.totalDegree)
    (u v : Fin 3 → K) (hv : v ≠ 0) (hline : ∀ t : K, eval (u+t • v) f = 0) :
    ∃ c : K, c • v = u := by
  classical
  by_contra! hn
  have hlin : LinearIndependent K ![u,v] := linearIndependent_fin2.mpr ⟨hv,hn⟩
  let W := Submodule.span K {u,v}
  have hw : finrank K W = 2 := by
    have hr : Set.range ![u,v] = {u,v} := Matrix.range_cons_cons_empty u v ![]
    change finrank K (Submodule.span K {u,v}) = 2
    rw [←hr]
    exact finrank_span_eq_card hlin
  obtain ⟨L,hL,he⟩ := polynomial_hyperplane W hw
  have hL0 : L ≠ 0 := by intro h; simp [h] at hL
  have hLirr : Irreducible L := irreducible_of_totalDegree_eq_one hL (by
    intro c hc; apply isUnit_iff_ne_zero.mpr; intro hz
    obtain ⟨m,hm⟩ := exists_coeff_ne_zero hL0
    simpa [hz,hm] using hc m)
  let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {L}
  let _ : I.IsPrime := (Ideal.span_singleton_prime hL0).mpr hLirr.prime
  have hmem : f ∈ I := by
    rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I]
    apply mem_vanishingIdeal_iff.mpr; intro x hx
    have hzero := mem_zeroLocus_iff.mp hx L (Ideal.subset_span (Set.mem_singleton L))
    rw [aeval_eq_eval, he] at hzero
    exact zeros_on_span hhom u v hline x hzero
  have hassoc := hLirr.associated_of_dvd hf (Ideal.mem_span_singleton.mp hmem)
  have hcontra := totalDegree_le_of_dvd_of_isDomain hassoc.symm.dvd hL0
  omega

/-- A finite set of apices hosting one fixed affine line is itself supported
 on that line when all the query cones are irreducible and nonlinear. -/
theorem host_on_linear_carrier [IsAlgClosed K] {α : Type*}
    (host : Finset α) (pin : α → Fin 3 → K) (f : α → MvPolynomial (Fin 3) K)
    (origin dir : Fin 3 → K) (hdir : dir ≠ 0)
    (hf : ∀ a ∈ host, Irreducible (f a) ∧ 1 < (f a).totalDegree ∧
      (f a).IsHomogeneous (f a).totalDegree)
    (hl : ∀ a ∈ host, ∀ t : K, eval ((origin+t • dir)-pin a) (f a) = 0) :
    ∀ a ∈ host, ∃ c : K, origin+c • dir = pin a := by
  intro a ha
  rcases hf a ha with ⟨hfi,hi,hhi⟩
  obtain ⟨c,hc⟩ := line_through_vertex hfi hi hhi (origin-pin a) dir hdir (by
    intro s; rw [show origin - pin a + s • dir = origin + s • dir - pin a by abel]; exact hl a ha s)
  refine ⟨-c, ?_⟩
  rw [neg_smul,hc]; abel

/-- For real-valued sites on a complex affine line, two distinct such sites
 recover a real affine line through every real site in that complex line. -/
theorem real_line_mem {a b x : σ → ℝ} (hab : a ≠ b) {u v : σ → ℂ}
    (ha : ∃ t : ℂ, u + t • v = fun i => (a i : ℂ))
    (hb : ∃ t : ℂ, u + t • v = fun i => (b i : ℂ))
    (hx : ∃ t : ℂ, u + t • v = fun i => (x i : ℂ)) :
    ∃ t : ℝ, a + t • (b-a) = x := by
  rcases ha with ⟨ta,ha⟩; rcases hb with ⟨tb,hb⟩; rcases hx with ⟨tx,hx⟩
  have ht : tb ≠ ta := by
    rintro rfl; apply hab
    funext i; exact Complex.ofReal_injective (congrFun (ha.symm.trans hb) i)
  let k := (tx-ta)/(tb-ta)
  have hk : k*(tb-ta)=tx-ta := div_mul_cancel₀ _ (sub_ne_zero.mpr ht)
  refine ⟨k.re, ?_⟩; funext i
  have he z (t : ℂ) (h : u+t • v = fun j => ((z : σ → ℝ) j : ℂ)) :
      (z i : ℂ) = u i+t*v i := (congrFun h i).symm
  have hc : (a i : ℂ)+k*((b i : ℂ)-(a i : ℂ))=(x i : ℂ) := by
    rw [he a ta ha,he b tb hb,he x tx hx]; linear_combination (v i)*hk
  simpa [Complex.mul_re] using congrArg Complex.re hc

open Classical in
/-- Complex affine carrier lines have the same counting cap as real lines
 (provided the cap is at least one), for a finite real cloud. -/
theorem complex_line_cap (P : Finset (σ → ℝ)) (M : ℕ) (hM : 1 ≤ M)
    (hline : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (P.filter fun x => ∃ t : ℝ, a + t • (b-a) = x).card ≤ M)
    (u v : σ → ℂ) :
    (P.filter fun x => ∃ t : ℂ, u+t • v = fun i => (x i : ℂ)).card ≤ M := by
  classical
  let H := P.filter fun x => ∃ t : ℂ, u+t • v = fun i => (x i : ℂ)
  change H.card ≤ M
  by_cases ht : 1 < H.card
  · rcases one_lt_card.mp ht with ⟨a,ha,b,hb,hab⟩
    apply le_trans (b := (P.filter fun x => ∃ t : ℝ, a+t • (b-a)=x).card) _
      (hline a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
    apply card_le_card; intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, real_line_mem hab (mem_filter.mp ha).2
      (mem_filter.mp hb).2 (mem_filter.mp hx).2⟩
  · omega

/-- Numerical assembly of the fixed-scale three-dimensional incidence bound.
 `line` marks linear carriers. Host sets for these are bounded by a physical
 line cap; all distinct nonlinear carriers have bounded common hosts, and a
 single nonlinear carrier of degree greater than `4h` has bounded hosts. The
 latter two bounds are the outputs of the stationary-secant argument. -/
theorem raw_small_scale {α β ι : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (J : Finset ι) (Q : α → Finset β) (bag : ι → Finset β)
    (host : ι → Finset α) (deg : ι → ℕ) (line : ι → Prop) (h n r C₀ : ℕ)
    (hr : 1 ≤ r) (h₀ : 1 ≤ h) (h₁ : h ≤ r) (hC : 1 ≤ C₀)
    (hA : A.card ≤ n) (hn : n ≤ r^3) (hdeg : ∑ i ∈ J, deg i ≤ 54*r^2)
    (hN : ∑ i ∈ J, (bag i).card ≤ n) (hcov : ∀ a ∈ A, Q a ⊆ J.biUnion bag)
    (hhost : ∀ i ∈ J, host i ⊆ A)
    (hproper : ∀ a ∈ A, ∀ i ∈ J, a ∉ host i → (Q a ∩ bag i).card ≤ h*deg i)
    (hmass : ∀ i ∈ J, (bag i).card ≤ (C₀*r^2)*deg i)
    (hl : ∀ i ∈ J, line i → (host i).card ≤ C₀*r^2)
    (hhi : ∀ i ∈ J, ¬line i → 4*h < deg i → (host i).card ≤ C₀*h^2)
    (hco : ∀ i ∈ J, ¬line i → ∀ j ∈ J, ¬line j → i ≠ j →
      (host i ∩ host j).card ≤ C₀*h^2) :
    ∑ a ∈ A, (Q a).card ≤ h * ((54+12*C₀)*n*r^2) := by
  have rr : r ≤ r^2 := by nlinarith [Nat.mul_le_mul_left r hr]
  have hsup : C₀*h^2 ≤ h*(4*C₀*r^2) := calc
    C₀*h^2 = h*(C₀*h) := by ring
    _ ≤ h*(C₀*r^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h₁.trans rr))
    _ ≤ _ := by gcongr; omega
  have hline_le : C₀*r^2 ≤ h*(4*C₀*r^2) := calc
    _ ≤ 4*C₀*r^2 := by gcongr; omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ h₀
  have heavy i (hi : i ∈ J) (ht : h*(4*C₀*r^2)<(host i).card) : ¬line i :=
    fun hx => (Nat.not_le_of_lt ht) ((hl i hi hx).trans hline_le)
  have hcap i (hi : i ∈ J) (ht : h*(4*C₀*r^2)<(host i).card) : (bag i).card ≤ h*(4*C₀*r^2) := by
    have hdi : deg i ≤ 4*h := by
      by_contra! hh; exact (Nat.not_le_of_lt ht) ((hhi i hi (heavy i hi ht) hh).trans hsup)
    calc _ ≤ _ := hmass i hi
         _ ≤ (C₀*r^2)*(4*h) := by gcongr
         _ = _ := by ring
  have hC2 : C₀ ≤ C₀^2 := by nlinarith [Nat.mul_le_mul_left C₀ hC]
  have hr4 : r^3 ≤ r^4 := Nat.pow_le_pow_right hr (by decide)
  have hsc : 2*A.card*(C₀*h^2) ≤ (h*(4*C₀*r^2))^2 := calc
    _ ≤ 2*r^3*(C₀*h^2) := by gcongr; exact hA.trans hn
    _ = 2*C₀*r^3*h^2 := by ring
    _ ≤ 16*C₀^2*r^4*h^2 := by gcongr; norm_num
    _ = _ := by ring
  calc
    _ ≤ h*(n*(54*r^2 + 4*C₀*r^2 + 2*(4*C₀*r^2))) :=
      Radial.incidence_at_scale A J Q bag host deg h (4*C₀*r^2) (C₀*h^2) (4*C₀*r^2)
        (54*r^2) n hcov hhost hproper hcap (fun i hi ht j hj ht' =>
          hco i hi (heavy i hi ht) j hj (heavy j hj ht')) hsc hdeg hA hN
    _ = _ := by ring

/-- Above the cube-root degree scale the same normalized budget is already
 larger than the number of ordered pairs, even on arbitrary queries. -/
theorem raw_large_scale {α β : Type*} (A : Finset α) (Q : α → Finset β) (h n r C : ℕ)
    (hA : A.card ≤ n) (hQ : ∀ a ∈ A, (Q a).card ≤ n) (hn : n ≤ r^3) (hr : r ≤ h) :
    ∑ a ∈ A, (Q a).card ≤ h * ((54+12*C)*n*r^2) := by
  calc
    _ ≤ A.card*n := by simpa using A.sum_le_card_nsmul (fun a => (Q a).card) n hQ
    _ ≤ r^3*n := by gcongr; exact hA.trans hn
    _ = r*(n*r^2) := by ring
    _ ≤ h*((54+12*C)*n*r^2) := by gcongr; exact Nat.le_mul_of_pos_left _ (by omega)

noncomputable section

abbrev Vec (k : Type*) := Fin 3 → k
abbrev Form (k : Type*) [Field k] := MvPolynomial (Fin 3) k

/-- Query family at one dyadic degree bound. -/
def Queries (B : Finset (Vec K)) (q : Vec K → Form K) (h : ℕ) : Prop :=
  ∀ a ∈ B, (Irreducible (q a) ∧ (q a).IsHomogeneous (q a).totalDegree ∧
    1 < (q a).totalDegree) ∧ (q a).totalDegree ≤ h

open Classical in
/-- The pin set whose selected query contains the entire carrier. -/
def pins {ι : Type*} (onCone : Vec K → Form K → ι → Prop)
    (B : Finset (Vec K)) (q : Vec K → Form K) (i : ι) : Finset (Vec K) :=
  B.filter fun a => onCone a (q a) i

open Classical in
/-- The geometric inputs for the radial incidence argument. `i` labels actual
 irreducible curve carriers. Their degree, membership, containment in a query
 cone, and linearity are deliberately kept as parameters, so finite geometry
 is independent of the chosen coordinate-ring implementation. -/
structure CurveData {ι : Type*} [DecidableEq K] (P : Finset (Vec K)) (r C : ℕ)
    (deg : ι → ℕ) (liesOn : ι → Vec K → Prop) (onCone : Vec K → Form K → ι → Prop)
    (line : ι → Prop) : Prop where
  cuts : ∀ f g : Form K, Irreducible f → g ≠ 0 → ¬f ∣ g →
    ∃ S : Finset ι, (∑ i ∈ S, deg i) ≤ f.totalDegree*g.totalDegree ∧
      ∀ x ∈ P, eval x f = 0 → eval x g = 0 → ∃ i ∈ S, liesOn i x
  mass : ∀ i, (P.filter (liesOn i)).card ≤ (C*r^2)*deg i
  proper : ∀ a ∈ P, ∀ f : Form K, Irreducible f → f.IsHomogeneous f.totalDegree →
    1 < f.totalDegree → ∀ i, ¬onCone a f i →
    (P.filter fun x => liesOn i x ∧ eval (x-a) f=0).card ≤ f.totalDegree*deg i
  linear : ∀ B ⊆ P, ∀ h (q : Vec K → Form K), Queries B q h →
    ∀ i, line i → (pins onCone B q i).card ≤ C*r^2
  high : ∀ B ⊆ P, ∀ h (q : Vec K → Form K), Queries B q h →
    ∀ i, ¬line i → 4*h < deg i → (pins onCone B q i).card ≤ C*h^2
  pair : ∀ B ⊆ P, ∀ h (q : Vec K → Form K), Queries B q h →
    ∀ i j, ¬line i → ¬line j → i ≠ j →
      (pins onCone B q i ∩ pins onCone B q j).card ≤ C*h^2

/-- The finite three-dimensional radial estimate from the component
 decomposition, physical palette-curve cap, proper intersection and
 stationary-secant inputs above. Includes every degree, not only the dyadic
 test family. `r` is any positive integer cube-root upper scale. -/
theorem finite_radial {ι : Type*} [Nonempty ι] [DecidableEq K]
    (P : Finset (Vec K)) (r C cap : ℕ) (hr : 1 ≤ r) (hC : 1 ≤ C)
    (hP : P.card ≤ r^3) (hcap : r^2 ≤ cap)
    (deg : ι → ℕ) (liesOn : ι → Vec K → Prop) (onCone : Vec K → Form K → ι → Prop)
    (line : ι → Prop) (data : CurveData P r C deg liesOn onCone line)
    (hplane : ∀ a ∈ P, ∀ v : Vec K, v ≠ 0 →
      (P.filter fun x => (∑ i, v i * (x-a) i)=0).card ≤ cap) :
    ∃ Bad ⊆ P, Bad.card * cap ≤ 2*((54+12*C)*P.card*r^2)*(r.log2+1) ∧
      ∀ a ∈ P, a ∉ Bad → ∀ f : MvPolynomial (Fin 2) K, f ≠ 0 →
        (P.filter fun x => (x-a) 0 ≠ 0 ∧ eval (RadialForms.affineDir (x-a)) f = 0).card ≤
          cap * f.totalDegree := by
  classical
  let u := fun (a x : Vec K) => x-a
  have hmass : P.card ≤ cap*(r+1) := calc _ ≤ _ := hP
                                         _ = r^2*r := by ring
                                         _ ≤ _ := by gcongr; omega
  apply RadialForms.simultaneous_chart_bound P P u r cap _ hmass hplane
  intro B hB j q hq
  let h := 2^(j+1)
  let Q := fun a : Vec K => RadialForms.sites P u a (q a)
  have hsub a : Q a ⊆ P := filter_subset ..
  by_cases hsmall : h ≤ r
  · obtain ⟨J,bag,hdeg,hN,hcov,hon⟩ :=
      CurveCover3.exists_curve_bags deg liesOn P r hr hP data.cuts
    let A := pins onCone B q
    have hsc : ∀ a ∈ B, Q a ⊆ J.biUnion bag := by intro a _; rw [←hcov]; exact hsub _
    have hbag (i) (hi : i ∈ J) : bag i ⊆ P.filter (liesOn i) := by
      intro x hx
      apply mem_filter.mpr
      refine ⟨?_, hon i hi x hx⟩
      rw [hcov]; exact mem_biUnion.mpr ⟨i,hi,hx⟩
    refine raw_small_scale B J Q bag A deg line h P.card r C hr (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
      hsmall hC (card_le_card hB) hP hdeg hN.le hsc (fun _ _ => filter_subset ..)
      ?_ (fun i hi => (card_le_card (hbag i hi)).trans (data.mass i))
      (fun i _ => data.linear B hB h q hq i) (fun i _ => data.high B hB h q hq i)
      (fun i _ hli j _ hlj => data.pair B hB h q hq i j hli hlj)
    intro a ha i hi hn
    have hnc : ¬onCone a (q a) i := fun hc => hn (mem_filter.mpr ⟨ha,hc⟩)
    refine le_trans (b := (P.filter fun x => liesOn i x ∧ eval (x-a) (q a)=0).card) ?_ ?_
    · apply card_le_card; intro x hx
      rcases mem_inter.mp hx with ⟨h1,h2⟩
      exact mem_filter.mpr ⟨hsub _ h1, hon i hi x h2, (mem_filter.mp h1).2⟩
    · exact (data.proper a (hB ha) (q a) (hq a ha).1.1 (hq a ha).1.2.1 (hq a ha).1.2.2 i hnc).trans
        (Nat.mul_le_mul_right (deg i) (hq a ha).2)
  · exact raw_large_scale B Q h P.card r C (card_le_card hB) (fun a _ => card_le_card (hsub a)) hP
      (le_of_not_ge hsmall)

end

end Erdos1083.RadialLine
