import Submission.RealSplit
open Polynomial Erdos104.UnaryCurve Erdos104.TaggedDegree Erdos104.StableCline Erdos104.RealSplit
open scoped ComplexConjugate
namespace Erdos104.StableFactors
noncomputable section
private lemma degree_assoc {f g : Poly} (h : Associated f g) (hf : f ≠ 0) : deg f = deg g := by
  have hn : plane f ≠ 0 := (map_ne_zero_iff _ plane.injective).mpr hf
  have hg : plane g ≠ 0 := (h.map plane).ne_zero_iff.mp hn
  exact le_antisymm (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (h.map plane).dvd hg)
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (h.map plane).dvd' hn)
private lemma deg_pos {f : Poly} (hf : Irreducible f) : 0 < deg f := by
  have h := (MulEquiv.irreducible_iff plane).mpr hf
  apply Nat.pos_of_ne_zero; intro h0
  obtain he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc : MvPolynomial.coeff 0 (plane f) ≠ 0 := fun ht ↦ h.ne_zero (by simpa [ht] using he)
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
theorem raw (p : Poly) (hp : p ≠ 0) : ∃ S : Finset Poly, S.card ≤ deg p ∧
    (∀ f ∈ S, Irreducible f ∧ normalize f = f ∧ deg f ≤ deg p) ∧
    ∀ z : ℂ, OnCurve p z (conj z) ↔ ∃ f ∈ S, OnCurve f z (conj z) := by
  classical
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit u hu =>
    refine ⟨∅,by simp,by simp,fun z ↦ ?_⟩
    simp only [Finset.notMem_empty,false_and,exists_false,iff_false]; intro h
    let φ : Poly →+* ℂ := eval₂RingHom (aeval z).toRingHom (conj z)
    exact (hu.map φ).ne_zero h
  | mul m i hm hi ih =>
    obtain ⟨S,hs,hf,hz⟩ := ih hm
    have hdeg : deg (i*m) = deg i + deg m := by
      rw [deg,map_mul]; exact MvPolynomial.totalDegree_mul_of_isDomain
        ((map_ne_zero_iff _ plane.injective).mpr hi.ne_zero) ((map_ne_zero_iff _ plane.injective).mpr hm)
    let j := normalize i
    have ha : Associated i j := associated_normalize _
    have hj : 0 < deg i := deg_pos hi
    refine ⟨insert j S,(Finset.card_insert_le ..).trans (by omega),?_,?_⟩
    · intro f ht
      rcases Finset.mem_insert.mp ht with rfl | h
      · exact ⟨ha.irreducible hi,normalize_idem _,by rw [← degree_assoc ha hi.ne_zero,hdeg]; omega⟩
      · obtain ⟨irr,hf,hd⟩ := hf f h; exact ⟨irr,hf,by omega⟩
    · intro z
      change eval₂ (aeval z).toRingHom (conj z) (i*m) = 0 ↔ _
      rw [eval₂_mul,mul_eq_zero]
      change OnCurve i z (conj z) ∨ OnCurve m z (conj z) ↔ _
      rw [onCurve_iff_of_associated ha,hz]; simp
structure Thick (D : ℕ) (f : Poly) : Prop where
  irr : Irreducible f
  normalized : normalize f = f
  degree_le : deg f ≤ D
  stable : Associated f (fstar f)
  bidegrees : (Bivariate.swap f).natDegree = f.natDegree
  positive : 0 < f.natDegree
  alternative : 2 ≤ f.natDegree ∨ ∃ g : ClineFold.Cline, ClineFold.Good g ∧ Associated f (ClineFold.splitPoly g)
lemma assoc_iff {d d' : ℕ} {f g : Poly} (h : Thick d f) (k : Thick d' g) : Associated f g ↔ f = g :=
  ⟨fun H ↦ h.normalized.symm.trans ((normalize_eq_normalize_iff_associated.mpr H).trans k.normalized),fun H ↦ .of_eq H⟩
theorem Thick.size {d : ℕ} {f : Poly} (h : Thick d f) (i : ℕ) : (f.coeff i).natDegree ≤ f.natDegree :=
  (coeff_degree_le f i).trans h.bidegrees.le
private lemma classify {D : ℕ} {f : Poly} (hf : Irreducible f) (hn : normalize f=f) (hd : deg f ≤ D) :
    Thick D f ∨ ∃ B : Finset ℂ, B.card ≤ 2*D^2 ∧ ∀ z : ℂ, OnCurve f z (conj z) → z ∈ B := by
  by_cases h : Associated f (fstar f)
  · have hb := RealSplit.equal_degrees hf h
    by_cases hw : f.natDegree ≤ 1
    · have hp := RealSplit.pos_degree hf h
      rcases classify_irreducible hf (by omega) h with hc | he
      · exact .inl ⟨hf,hn,hd,h,hb,hp,.inr hc⟩
      · exact .inr ⟨∅,by simp,fun z hz ↦ (he z hz).elim⟩
    · exact .inl ⟨hf,hn,hd,h,hb,by omega,.inl (by omega)⟩
  · exact .inr <| thin_component hf h hd
theorem components {D : ℕ} (p : P ℝ) (hp : p ≠ 0) (hd : p.totalDegree ≤ D) :
    ∃ (S : Finset Poly) (B : Finset ℂ), S.card ≤ D ∧ B.card ≤ 2*D^3 ∧
      (∀ f ∈ S, Thick D f) ∧
      ∀ z : ℂ, z ∉ B → (MvPolynomial.eval ![z.re,z.im] p = 0 ↔ ∃ f ∈ S, OnCurve f z (conj z)) := by
  classical
  obtain ⟨S,hs,hf,hz⟩ := raw (nested p) (nested_ne_zero hp)
  have d := (degree_nested p).trans hd
  let T := S.filter (Thick D)
  have ec (f : Poly) : ∃ B : Finset ℂ, B.card ≤ 2*D^2 ∧ (f ∈ S → ¬Thick D f →
      ∀ z : ℂ, OnCurve f z (conj z) → z ∈ B) := by
    by_cases hf' : f ∈ S ∧ ¬Thick D f
    · obtain ⟨i,n,e⟩ := hf f hf'.1
      obtain ⟨B,hB,h⟩ := (classify i n (e.trans d)).resolve_left hf'.2
      exact ⟨B,hB,fun _ _ ↦ h⟩
    · exact ⟨∅,by simp,fun e n ↦ (hf' ⟨e,n⟩).elim⟩
  choose E hE using ec
  let B := S.biUnion E
  refine ⟨T,B,Finset.card_filter_le .. |>.trans (hs.trans d),?_,fun _ hf ↦ (Finset.mem_filter.mp hf).2,fun z hzb ↦ ?_⟩
  · calc
      _ ≤ ∑ f ∈ S, (E f).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, (2*D^2) := Finset.sum_le_sum fun f _ ↦ (hE f).1
      _ = S.card*(2*D^2) := by simp
      _ ≤ D*(2*D^2) := Nat.mul_le_mul_right _ (hs.trans d)
      _ = _ := by ring
  · have eq : OnCurve (nested p) z (conj z) ↔ MvPolynomial.eval ![z.re,z.im] p=0 := by
      rw [OnCurve,eval_nested,Complex.ofReal_eq_zero]
    rw [← eq,hz]
    refine ⟨?_,fun ⟨f,h,hh⟩ ↦ ⟨f,(Finset.mem_filter.mp h).1,hh⟩⟩
    rintro ⟨f,hf,h⟩
    exact ⟨f,Finset.mem_filter.mpr ⟨hf,Classical.byContradiction (fun hn ↦ hzb (Finset.mem_biUnion.mpr ⟨f,hf,(hE f).2 hf hn z h⟩))⟩,h⟩
end
end Erdos104.StableFactors
