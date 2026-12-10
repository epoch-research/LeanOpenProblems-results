import Submission.SeedTwin104

/-! Seven matched proper stars over a base field synchronize all nonsquare discriminants. -/
namespace Erdos104.TwinClass

open Erdos104.Twin

variable {K : Type*} [Field K]

abbrev Pt (K : Type*) := K × K

def D (a b : Pt K) : K := (a.1-b.1)*(a.2-b.2)
def discr (a b : Pt K) : K := D a b * (D a b-4)

def root (a b q : Pt K) : K := (2*q.1-a.1-b.1)*(a.2-b.2)

lemma root_sq {a b q : Pt K} (ha : Inc a q) (hb : Inc b q) :
    (root a b q)^2 = discr a b := by
  have e : (a.2-b.2)*(q.1-a.1)*(q.1-b.1)=b.1-a.1 := by
    unfold Inc at ha hb; linear_combination (q.1-a.1)*hb - (q.1-b.1)*ha
  unfold root discr D; linear_combination 4*(a.2-b.2)*e

lemma noncollinear {p r s q : Pt K} (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (hp : Inc p q) (hr : Inc r q) (hs : Inc s q) :
    (r.1-p.1)*(s.2-p.2) - (r.2-p.2)*(s.1-p.1) ≠ 0 := by
  have h (a : Pt K) (ha : Inc a q) : a.2-p.2= -(a.1-p.1)*(a.2-q.2)*(p.2-q.2) := by
    unfold Inc at hp ha; linear_combination (p.2-q.2)*ha - (a.2-q.2)*hp
  have hn : p.2-q.2 ≠ 0 := by intro he; simp [Inc,he] at hp
  have eid : (r.1-p.1)*(s.2-p.2) - (r.2-p.2)*(s.1-p.1) =
      (r.1-p.1)*(s.1-p.1)*(p.2-q.2)*(r.2-s.2) := by
    rw [h s hs,h r hr]; ring
  rw [eid]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (coords_ne_of_inc hpr hp hr).1.symm)
    (sub_ne_zero.mpr (coords_ne_of_inc hps hp hs).1.symm)) hn)
    (sub_ne_zero.mpr (coords_ne_of_inc hrs hr hs).2)

def In (s : Subfield K) (a : Pt K) : Prop := a.1 ∈ s ∧ a.2 ∈ s

/-- Recover the actual common center from three distinct points on its split circle. -/
lemma center_mem {U : Subfield K} {p r s q : Pt K}
    (hm : In U p) (hm' : In U r) (hm'' : In U s)
    (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (hp : Inc p q) (hr : Inc r q) (hs : Inc s q) : In U q := by
  let a := r.1-p.1
  let b := r.2-p.2
  let c := s.1-p.1
  let d := s.2-p.2
  let n := a*d-b*c
  have hn : n ≠ 0 := noncollinear hpr hps hrs hp hr hs
  let y := r.1*r.2-p.1*p.2
  let z := s.1*s.2-p.1*p.2
  have e (v : Pt K) (hv : Inc v q) : (v.2-p.2)*q.1+(v.1-p.1)*q.2 = v.1*v.2-p.1*p.2 := by
    unfold Inc at hp hv; linear_combination hp-hv
  have e1 : b*q.1+a*q.2=y := e _ hr
  have e2 : d*q.1+c*q.2=z := e _ hs
  have e3 : q.1=(a*z-c*y)/n := by apply (eq_div_iff hn).mpr; dsimp [n]; linear_combination a*e2-c*e1
  have e4 : q.2=(d*y-b*z)/n := by apply (eq_div_iff hn).mpr; dsimp [n]; linear_combination d*e1-b*e2
  have ha := U.sub_mem hm'.1 hm.1
  have hb := U.sub_mem hm'.2 hm.2
  have hc := U.sub_mem hm''.1 hm.1
  have hd := U.sub_mem hm''.2 hm.2
  have hN : n ∈ U := U.sub_mem (U.mul_mem ha hd) (U.mul_mem hb hc)
  have hy : y ∈ U := U.sub_mem (U.mul_mem hm'.1 hm'.2) (U.mul_mem hm.1 hm.2)
  have hz : z ∈ U := U.sub_mem (U.mul_mem hm''.1 hm''.2) (U.mul_mem hm.1 hm.2)
  exact ⟨e3 ▸ U.div_mem (U.sub_mem (U.mul_mem ha hz) (U.mul_mem hc hy)) hN,
         e4 ▸ U.div_mem (U.sub_mem (U.mul_mem hd hy) (U.mul_mem hb hz)) hN⟩

/-- Recover both center coordinates from the signed radical of a single lens. -/
lemma lens_mem [NeZero (2 : K)] {U : Subfield K} {p r q : Pt K} (hm : In U p) (hm' : In U r)
    (hpr : p ≠ r) (hp : Inc p q) (hr : Inc r q) (hd : root p r q ∈ U) : In U q := by
  let t := root p r q
  have h1 := sub_ne_zero.mpr (coords_ne_of_inc hpr hp hr).2
  have ex : q.1=(p.1+r.1+t/(p.2-r.2))/2 := by
    dsimp [t, root]; field_simp [h1]; ring
  have hy : q.2 = p.2-1/(p.1-q.1) := by
    have hn : p.1-q.1 ≠ 0 := by rintro hh; simp [Inc,hh] at hp
    field_simp [hn]; unfold Inc at hp; linear_combination -hp
  have hx : q.1 ∈ U := ex ▸ U.div_mem (U.add_mem (U.add_mem hm.1 hm'.1) (U.div_mem hd (U.sub_mem hm.2 hm'.2))) (ofNat_mem U 2)
  exact ⟨hx,hy ▸ U.sub_mem hm.2 (U.div_mem U.one_mem (U.sub_mem hm.1 hx))⟩

variable {F : Type*} [Field F] [Algebra F K]

omit [Algebra F K] in
private theorem pmap_discr (f : F →+* K) (a b : Pt F) : discr (pmap f a) (pmap f b) = f (discr a b) := by
  simp only [pmap,discr,D,map_mul,map_sub,map_ofNat]

private theorem galois_sq [CharZero F] {I : Type*} [Finite I] (d : I → F) (t : I → K)
    (ht : ∀ i, (t i)^2=algebraMap F K (d i)) : ∃ L : IntermediateField F K,
    (∀ i, t i ∈ L) ∧ FiniteDimensional F L ∧ IsGalois F L := by
  classical
  let P (i : I) : Polynomial F := Polynomial.X^2 - Polynomial.C (d i)
  let E (i : I) := IntermediateField.adjoin F ((P i).rootSet K)
  have hsp (i) : ((P i).map (algebraMap F K)).Splits := by
    have eqn : (P i).map (algebraMap F K) = (Polynomial.X - Polynomial.C (t i)) *
        (Polynomial.X + Polynomial.C (t i)) := by
      simp only [P, Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
      rw [←ht i, map_pow]; ring
    rw [eqn]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_add_C _)
  have sp (i) : Polynomial.IsSplittingField F (E i) (P i) :=
    IntermediateField.adjoin_rootSet_isSplittingField (hsp i)
  have fin (i) : FiniteDimensional F (E i) := Polynomial.IsSplittingField.finiteDimensional _ (P i)
  have nor (i) : Normal F (E i) := Normal.of_isSplittingField (P i)
  let L := ⨆ i, E i
  have : FiniteDimensional F L := by dsimp [L]; infer_instance
  have : Normal F L := by dsimp [L]; infer_instance
  refine ⟨L, ?_, inferInstance, IsGalois.mk⟩
  intro i
  apply le_iSup E i
  apply IntermediateField.subset_adjoin
  apply Polynomial.mem_rootSet.mpr
  refine ⟨Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 2) _, ?_⟩
  simp [P, ht]

/- A two-character lemma: three distinct image pairs under the Galois group would
contradict the binary code. -/
private theorem ratio_square_of_two [IsGalois F K] [FiniteDimensional F K]
    {x y : K} {d e : F} (hd : x^2=algebraMap F K d) (he : y^2=algebraMap F K e)
    (hnd : ¬IsSquare d) (hne : ¬IsSquare e)
    (cap : ∀ f g h : Gal(K/F),
        (f x=g x ∧ f y=g y) ∨ (f x=h x ∧ f y=h y) ∨ (g x=h x ∧ g y=h y)) :
    IsSquare (d/e) := by
  classical
  have move {a : K} {b : F} (hb : a^2=algebraMap F K b) (hn : ¬IsSquare b) : ∃ g : Gal(K/F), g a ≠ a := by
    by_contra! allg
    obtain ⟨u,hu⟩ := (IsGalois.mem_range_algebraMap_iff_fixed a).mpr allg
    apply hn; rw [isSquare_iff_exists_sq]; refine ⟨u, (algebraMap F K).injective ?_⟩
    rw [map_pow,hu, hb]
  obtain ⟨gx,hgx⟩ := move hd hnd
  obtain ⟨gy,hgy⟩ := move he hne
  have same (f : Gal(K/F)) : f x=x ↔ f y=y := by
    constructor
    · intro eqx; rcases cap (AlgEquiv.refl) f gx with h|h|h
      · exact h.2.symm
      · exact False.elim (hgx h.1.symm)
      · exact False.elim (hgx (h.1.symm.trans eqx))
    · intro eqy; rcases cap (AlgEquiv.refl) f gy with h|h|h
      · exact h.1.symm
      · exact False.elim (hgy h.2.symm)
      · exact False.elim (hgy (h.2.symm.trans eqy))
  have signs (f : Gal(K/F)) {a : K} {b : F} (H : a^2=algebraMap F K b) : f a=a ∨ f a= -a := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [← map_pow, H, f.commutes]
  have fixed (f : Gal(K/F)) : f (x/y)=x/y := by
    rw [map_div₀]; by_cases h : f x=x
    · rw [h, (same f).mp h]
    · rw [(signs f hd).resolve_left h,(signs f he).resolve_left (h ∘ (same f).mpr), neg_div_neg_eq]
  obtain ⟨u,hu⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (x/y)).mpr fixed
  rw [isSquare_iff_exists_sq]; refine ⟨u, (algebraMap F K).injective ?_⟩
  rw [map_div₀,map_pow,hu,div_pow,hd,he]

private theorem root_image {E : Type*} [Field E] [Algebra F E] {p r : Pt F} {q c : Pt K}
    (hpr : p ≠ r)
    (hpc : pmap (algebraMap F K) p ≠ c) (hrc : pmap (algebraMap F K) r ≠ c)
    (hp : Inc q (pmap (algebraMap F K) p)) (hr : Inc q (pmap (algebraMap F K) r)) (hc : Inc q c)
    {f g : K →ₐ[F] E} (H : pmap f.toRingHom c = pmap g.toRingHom c) :
    f (root (pmap (algebraMap F K) p) (pmap (algebraMap F K) r) q) =
      g (root (pmap (algebraMap F K) p) (pmap (algebraMap F K) r) q) := by
  have h1 (a : Pt F) : pmap f.toRingHom (pmap (algebraMap F K) a) =
      pmap g.toRingHom (pmap (algebraMap F K) a) := (pmap_comp_base f a).trans (pmap_comp_base g a).symm
  have hf := pmap_inj f.toRingHom
  have eq : pmap f.toRingHom q = pmap g.toRingHom q := by
    apply eq_of_three_inc (fun h => hpr (pmap_inj _ (hf h))) (fun h => hpc (hf h))
      (fun h => hrc (hf h)) (pmap_inc _ (inc_symm.mp hp)) (pmap_inc _ (inc_symm.mp hr))
      (pmap_inc _ (inc_symm.mp hc))
    · rw [h1]; exact pmap_inc _ (inc_symm.mp hp)
    · rw [h1]; exact pmap_inc _ (inc_symm.mp hr)
    · rw [H]; exact pmap_inc _ (inc_symm.mp hc)
  have e : f q.1 = g q.1 := congrArg Prod.fst eq
  simp only [root,pmap,map_mul,map_sub,map_ofNat, AlgHom.commutes,e]

/-- Seven binary lenses at proper distinct marked sites, on ONE common circle in an
arbitrary field over the coefficient field. All nonsquare slot discriminants have the
same squareclass already in the coefficient field. Neither the ambient extension nor
chosen auxiliary witnesses need be assumed algebraic or separable over that field. -/
theorem same_squareclass [CharZero F] {I : Type*} (T : Finset I) (hT : 7 ≤ T.card)
    (p r : I → Pt F) (q : I → Pt K) (c : Pt K) (hq : Set.InjOn q (↑T : Set I))
    (hpr : ∀ i ∈ T, p i ≠ r i)
    (hpc : ∀ i ∈ T, pmap (algebraMap F K) (p i) ≠ c)
    (hrc : ∀ i ∈ T, pmap (algebraMap F K) (r i) ≠ c)
    (hp : ∀ i ∈ T, Inc (q i) (pmap (algebraMap F K) (p i)))
    (hr : ∀ i ∈ T, Inc (q i) (pmap (algebraMap F K) (r i))) (hc : ∀ i ∈ T, Inc (q i) c) :
    ∀ i ∈ T, ∀ j ∈ T, ¬IsSquare (discr (p i) (r i)) → ¬IsSquare (discr (p j) (r j)) →
      IsSquare (discr (p i) (r i) / discr (p j) (r j)) := by
  classical
  have : CharZero K := Algebra.charZero_of_charZero F K
  let a (i : T) := pmap (algebraMap F K) (p i)
  let b (i : T) := pmap (algebraMap F K) (r i)
  let t (i : T) := root (a i) (b i) (q i)
  let d (i : T) := discr (p i) (r i)
  have hsp (i : T) : (t i)^2 = algebraMap F K (d i) :=
    (root_sq (inc_symm.mp (hp i i.2)) (inc_symm.mp (hr i i.2))).trans (pmap_discr _ _ _)
  obtain ⟨L,htL,hfin,hgal⟩ := galois_sq d t hsp
  have hpL (i : T) : In L.toSubfield (a i) :=
    ⟨L.algebraMap_mem ((p i).1),L.algebraMap_mem ((p i).2)⟩
  have hrL (i : T) : In L.toSubfield (b i) :=
    ⟨L.algebraMap_mem ((r i).1),L.algebraMap_mem ((r i).2)⟩
  have hqL (i : T) : In L.toSubfield (q i) := lens_mem (hpL i) (hrL i)
    (fun h => hpr i i.2 (pmap_inj _ h)) (inc_symm.mp (hp i i.2)) (inc_symm.mp (hr i i.2)) (htL i)
  have hT' : 2 < T.card := by omega
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp hT'
  have hcm : In L.toSubfield c := center_mem (hqL ⟨u,hu⟩) (hqL ⟨v,hv⟩) (hqL ⟨w,hw⟩)
    (fun e => huv (hq hu hv e)) (fun e => huw (hq hu hw e)) (fun e => hvw (hq hv hw e))
    (hc u hu) (hc v hv) (hc w hw)
  let C : Pt L := (⟨_,hcm.1⟩,⟨_,hcm.2⟩)
  let Q (i : T) : Pt L := (⟨_,(hqL i).1⟩,⟨_,(hqL i).2⟩)
  let A (i : T) := pmap (algebraMap F L) (p i)
  let B (i : T) := pmap (algebraMap F L) (r i)
  have Ha (i : T) : Inc (Q i) (A i) := by apply Subtype.ext; exact hp i i.2
  have Hb (i : T) : Inc (Q i) (B i) := by apply Subtype.ext; exact hr i i.2
  have Hc (i : T) : Inc (Q i) C := by apply Subtype.ext; exact hc i i.2
  have HaC (i : T) : A i ≠ C := fun e => hpc i i.2 (congrArg (pmap L.val.toRingHom) e)
  have HbC (i : T) : B i ≠ C := fun e => hrc i i.2 (congrArg (pmap L.val.toRingHom) e)
  have Hq : Function.Injective Q := fun i j e => Subtype.ext (hq i.2 j.2 (congrArg (pmap L.val.toRingHom) e))
  let s (i : T) := root (A i) (B i) (Q i)
  have hs (i : T) : (s i)^2=algebraMap F L (d i) :=
    (root_sq (inc_symm.mp (Ha i)) (inc_symm.mp (Hb i))).trans (pmap_discr _ _ _)
  have test (f g h : Gal(L/F)) :
      (∀ i : T, f (s i)=g (s i)) ∨ (∀ i : T, f (s i)=h (s i)) ∨ (∀ i : T, g (s i)=h (s i)) := by
    have H := conjugate_twins (I:=T) Finset.univ (by simpa using hT) (fun i => p i) (fun i => r i)
      (fun i _ => hpr i i.2) Q C Hq.injOn (fun i _ => ⟨Ha i,Hb i,Hc i⟩) f.toAlgHom g.toAlgHom h.toAlgHom
    have get (f g : Gal(L/F)) (e : pmap f.toRingHom C = pmap g.toRingHom C) (i : T) :
        f (s i)=g (s i) := root_image (hpr i i.2) (HaC i) (HbC i) (Ha i) (Hb i) (Hc i)
          (f:=f.toAlgHom) (g:=g.toAlgHom) e
    rcases H with e|e|e
    · exact Or.inl (get f g e)
    · exact Or.inr (.inl (get f h e))
    · exact Or.inr (.inr (get g h e))
  intro i hi j hj hdi hdj
  apply ratio_square_of_two (hs ⟨i,hi⟩) (hs ⟨j,hj⟩) hdi hdj
  intro f g h
  rcases test f g h with e|e|e
  · exact .inl ⟨e _, e _⟩
  · exact .inr (.inl ⟨e _,e _⟩)
  · exact .inr (.inr ⟨e _,e _⟩)

end Erdos104.TwinClass
