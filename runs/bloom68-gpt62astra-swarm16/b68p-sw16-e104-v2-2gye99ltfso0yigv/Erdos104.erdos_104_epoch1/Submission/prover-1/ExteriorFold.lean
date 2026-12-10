import Submission.ExteriorSeed
namespace Erdos104.ExteriorFold
noncomputable section
open SplitFoldJet
open ExteriorSeed (Seed)
open SupportMonodromy (nest eval_nest)
open Polynomial
open scoped IntermediateField
variable {k : Type*} [Field k] {f : Plane k} (s : Seed f)
def Z (c : k) : s.K := s.z + algebraMap k s.K c * s.t
def W (c : k) : s.K := s.w + algebraMap k s.K c / s.t
theorem tn : s.t ≠ 0 := by intro h; simpa [h] using s.dt
theorem Z_add (c d : k) : Z s (c+d) = Z s c + algebraMap k s.K d * s.t := by simp [Z]; ring
theorem W_add (c d : k) : W s (c+d) = W s c + algebraMap k s.K d / s.t := by simp [W]; ring
@[simp] theorem Z_zero : Z s 0 = s.z := by simp [Z]
@[simp] theorem W_zero : W s 0 = s.w := by simp [W]
@[simp] theorem Z_succ (c : k) : Z s (c+1) = Z s c + s.t := by rw [Z_add]; simp
@[simp] theorem W_succ (c : k) : W s (c+1) = W s c + s.t⁻¹ := by rw [W_add]; simp
private theorem slope₀ : s.D s.w * s.t ^ 2 = -(s.D s.z) := by
  have h := congrArg s.D s.onCurve
  rw [chain, s.tangent, map_zero] at h
  have hn : val (dz f) s.z s.w ≠ 0 := fun hc ↦ s.smooth (s.tangent.trans (by rw [hc,mul_zero]))
  apply mul_left_cancel₀ hn; linear_combination h
theorem Z_velocity (c : k) : s.D (Z s c) = s.D s.z + algebraMap k s.K c := by
  simp [Z,s.D.leibniz,s.dt,smul_eq_mul]
theorem W_velocity (c : k) : s.D (W s c) * s.t^2 = -s.D (Z s c) := by
  rw [Z_velocity]
  simp only [W,map_add,div_eq_mul_inv,s.D.leibniz,s.D.map_algebraMap,s.D.leibniz_inv,s.dt,
    smul_eq_mul,mul_one,mul_zero,add_zero]
  field_simp [tn s] at *
  linear_combination slope₀ s
theorem nonstationary (c : k) : s.D (Z s c) ≠ 0 := by
  intro h
  have h' := W_velocity s c
  rw [h,neg_zero] at h'
  obtain ⟨a,ha⟩ := s.constants _ h
  obtain ⟨b,hb⟩ := s.constants _ ((mul_eq_zero.mp h').resolve_right (pow_ne_zero 2 (tn s)))
  have hc : c ≠ 0 := by
    rintro rfl
    exact s.trans_z ((Z_zero s ▸ ha) ▸ isAlgebraic_algebraMap (A := s.K) a)
  let E := k⟮s.z⟯
  have hz : s.z ∈ E := IntermediateField.mem_adjoin_simple_self k _
  change s.z + algebraMap k s.K c * s.t = algebraMap k s.K a at ha
  change s.w + algebraMap k s.K c / s.t = algebraMap k s.K b at hb
  have hcK : algebraMap k s.K c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have ht : s.t = (algebraMap k s.K a - s.z) / algebraMap k s.K c := by
    apply (eq_div_iff hcK).mpr; linear_combination ha
  exact s.w_not_mem (show s.w ∈ E by
    rw [eq_sub_of_add_eq hb,ht]
    exact E.sub_mem (E.algebraMap_mem _) (E.div_mem (E.algebraMap_mem _)
      (E.div_mem (E.sub_mem (E.algebraMap_mem _) hz) (E.algebraMap_mem _))))
theorem tangent_at_hit (c : k) (g : Plane k) (h : val g (Z s c) (W s c) = 0) :
    val (dw g) (Z s c) (W s c) = s.t^2 * val (dz g) (Z s c) (W s c) := by
  have he := congrArg s.D h
  rw [chain,map_zero] at he
  apply mul_left_cancel₀ (nonstationary s c)
  linear_combination val (dw g) (Z s c) (W s c) * W_velocity s c - s.t^2 * he
def lineP (g : Plane k) : s.K[X] :=
  val g (C s.z + X*C s.t) (C s.w + X*C s.t⁻¹)
private def ev (u : s.K) : s.K[X] →ₐ[k] s.K := (aeval u : s.K[X] →ₐ[s.K] s.K).restrictScalars k
private theorem ev_apply (u : s.K) (p : s.K[X]) : ev s u p = p.eval u := by
  exact congrFun (Polynomial.coe_aeval_eq_eval u) p
theorem lineP_eval (g : Plane k) (u : s.K) : (lineP s g).eval u =
    val g (s.z+u*s.t) (s.w+u/s.t) := by
  rw [← ev_apply,lineP,map_val]; simp only [ev_apply,eval_add,eval_mul,eval_C,eval_X,div_eq_mul_inv]
theorem lineP_ne_zero [CharZero k] (g : Plane k) (hg : Irreducible g) (hd : 0 < (nest k g).natDegree) :
    lineP s g ≠ 0 := by
  intro h
  have hz : val g s.z s.w = 0 := by
    have := lineP_eval s g 0
    simpa [h] using this.symm
  let d := (derivative' : Derivation s.K s.K[X] s.K[X]).restrictScalars k
  let P := C s.z + X*C s.t
  let Q := C s.w + X*C s.t⁻¹
  have hp : d P = C s.t := by simp [d,P]
  have hq : d Q = C s.t⁻¹ := by simp [d,Q]
  have H : d (val g P Q) = 0 := congrArg d h |>.trans (map_zero d)
  rw [chain, hp, hq] at H
  have H' := congrArg (ev s 0) H
  simp only [map_add,map_mul,map_val,ev_apply,eval_C,map_zero] at H'
  simp [P,Q] at H'
  have ht := tangent_at_hit s 0 g (by simpa using hz)
  rw [Z_zero,W_zero] at ht
  have hn := ExteriorSeed.dw_ne hg hd s.trans_z hz
  have hn' : val (dz g) s.z s.w ≠ 0 := fun e ↦ hn (by rw [ht, e, mul_zero])
  rw [ht] at H'
  field_simp [tn s] at H'
  apply (mul_ne_zero (by norm_num : (2 : s.K) ≠ 0) (mul_ne_zero hn' (tn s)))
  linear_combination H'
theorem finite_hits [CharZero k] (g : Plane k) (hg : Irreducible g) (hd : 0 < (nest k g).natDegree) :
    Set.Finite {j : ℕ | val g (Z s j) (W s j) = 0} := by
  have h := (finite_setOfPred_isRoot (lineP_ne_zero s g hg hd)).preimage
    (Nat.cast_injective (R := s.K)).injOn
  apply h.subset
  intro j hj
  change (lineP s g).eval (j : s.K) = 0
  simpa [lineP_eval, Z, W] using hj
theorem contact_trans [CharZero k] (c : k) (g : Plane k) (hg : Irreducible g)
    (hd : 0 < (nest k g).natDegree) {h : s.K} (hh : h ≠ 0)
    (hp : val g (Z s c+h) (W s c+h⁻¹) = 0) : Transcendental k (Z s c+h) := by
  intro halg
  have hy := UnaryCurve.isAlgebraic_of_algebraic_abscissa ((MulEquiv.irreducible_iff (nest k)).2 hg)
    hd halg ((eval_nest g _ _).trans hp)
  have dx : s.D (Z s c+h) = 0 := by by_contra hn; exact transcendental_of_derivation s.D hn halg
  have dy : s.D (W s c+h⁻¹) = 0 := by by_contra hn; exact transcendental_of_derivation s.D hn hy
  rw [map_add] at dx
  rw [map_add, s.D.leibniz_inv,smul_eq_mul] at dy
  have hdw : s.D (W s c) ≠ 0 := by
    intro H
    apply nonstationary s c
    have e := W_velocity s c
    rwa [H,zero_mul,zero_eq_neg] at e
  have hhh : h^2 = s.t^2 := by
    apply mul_left_cancel₀ hdw
    field_simp [hh] at dy
    linear_combination dy + dx - W_velocity s c
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hhh with h'|h'
  · rw [h', s.dt] at dx
    apply nonstationary s (c+1); rwa [Z_succ, map_add, s.dt]
  · rw [h',map_neg, s.dt] at dx
    apply nonstationary s (c-1)
    rw [Z_velocity, map_sub, map_one, ← add_sub_assoc]
    simpa only [Z_velocity,sub_eq_add_neg] using dx
theorem associated_of_hit {L : Type*} [Field L] [Algebra k L] {x y : L}
    (hx : Transcendental k x) {g g' : Plane k} (hgi : Irreducible g) (hgi' : Irreducible g')
    (hd : 0 < (nest k g).natDegree) (h : val g x y = 0) (h' : val g' x y = 0) : Associated g g' := by
  apply hgi.associated_of_dvd hgi'
  have hn := (UnaryCurve.onCurve_iff_dvd (nest k g) ((MulEquiv.irreducible_iff (nest k)).2 hgi)
    hd hx ((eval_nest g x y).trans h) (nest k g')).mp ((eval_nest g' x y).trans h')
  simpa using map_dvd (nest k).symm hn
theorem acceleration (c : k) : s.D (s.D (Z s c)) ≠ 0 := by
  intro h
  obtain ⟨r,hr⟩ := s.constants _ h
  apply nonstationary s (c-r)
  rw [Z_velocity, map_sub, ← add_sub_assoc, ← Z_velocity,hr,sub_self]
theorem not_bilinear (c a b e r : k)
    (he : ((algebraMap k s.K a)*(Z s c) + algebraMap k s.K b)* W s c +
      (algebraMap k s.K e)*(Z s c)+algebraMap k s.K r = 0) :
    a = 0 ∧ b = 0 ∧ e = 0 ∧ r = 0 := by
  let u := Z s c
  let v := W s c
  let A := algebraMap k s.K a
  let B := algebraMap k s.K b
  let E := algebraMap k s.K e
  let R := algebraMap k s.K r
  change (A*u+B)*v + E*u + R = 0 at he
  have hA : s.D A = 0 := s.D.map_algebraMap a
  have hB : s.D B = 0 := s.D.map_algebraMap b
  have hE : s.D E = 0 := s.D.map_algebraMap e
  have hR : s.D R = 0 := s.D.map_algebraMap r
  have h0 := congrArg s.D he
  simp only [Derivation.leibniz,map_add,map_zero,smul_eq_mul,hA,hB,hE,hR,mul_zero,add_zero] at h0
  have hs : s.D v * s.t^2 = -s.D u := W_velocity s c
  have h1 : (A*v+E)*s.t^2 = A*u+B := by
    apply mul_left_cancel₀ (nonstationary s c)
    linear_combination s.t^2*h0 - (A*u+B)*hs
  have h2 := congrArg s.D h1
  simp only [Derivation.leibniz,map_add,smul_eq_mul,hA,hE,hB,mul_zero,add_zero,
    Derivation.leibniz_pow, s.dt] at h2
  have h3 : (A*v+E)*s.t = A*s.D u := by
    apply mul_left_cancel₀ (by norm_num : (2:s.K) ≠ 0)
    linear_combination h2 - A*hs
  have h4 := congrArg s.D h3
  simp only [Derivation.leibniz,map_add,smul_eq_mul,hA,hE,mul_zero,add_zero,s.dt,mul_one] at h4
  have h5 : A * (s.D (s.D u) * s.t) = 0 := by linear_combination -s.t*h4 + A*hs + h3
  have hA0 : A = 0 := (mul_eq_zero.mp h5).resolve_right (mul_ne_zero (acceleration s c) (tn s))
  rw [hA0,zero_mul,zero_add,zero_mul] at h3
  have hE0 := (mul_eq_zero.mp h3).resolve_right (tn s)
  rw [hA0, hE0] at h1 he
  simp only [zero_mul,add_zero,zero_add] at h1 he
  have hB0 := h1.symm
  rw [hB0,zero_mul,zero_add] at he
  exact ⟨(map_eq_zero _).mp hA0,(map_eq_zero _).mp hB0,(map_eq_zero _).mp hE0,(map_eq_zero _).mp he⟩
theorem still_high (c : k) {g : Plane k} (hg : g ≠ 0) (he : val g (Z s c) (W s c) = 0)
    (hsize : ∀ i, ((nest k g).coeff i).natDegree ≤ (nest k g).natDegree) :
    2 ≤ (nest k g).natDegree := by
  by_contra! h
  set G := nest k g with hG
  have hg1 : G.natDegree ≤ 1 := by omega
  have hgf := eq_X_add_C_of_natDegree_le_one hg1
  let A := (G.coeff 1).coeff 1
  let B := (G.coeff 1).coeff 0
  let E := (G.coeff 0).coeff 1
  let R := (G.coeff 0).coeff 0
  have hm : G.coeff 1 = C A*X + C B := eq_X_add_C_of_natDegree_le_one ((hsize 1).trans hg1)
  have hn : G.coeff 0 = C E*X + C R := eq_X_add_C_of_natDegree_le_one ((hsize 0).trans hg1)
  have p := (eval_nest g (Z s c) (W s c)).trans he
  change G.eval₂ (aeval (Z s c)).toRingHom (W s c) = 0 at p
  rw [hgf, hm, hn] at p
  simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_add,map_mul,
    aeval_C,aeval_X] at p
  obtain ⟨a,b,e,r⟩ := not_bilinear s c A B E R (by linear_combination p)
  apply hg
  apply (nest k).injective
  rw [map_zero,← hG]; calc
    G = C (G.coeff 1) * X + C (G.coeff 0) := hgf
    _ = 0 := by rw [hm,hn,a,b,e,r]; simp
section Maximum
variable [CharZero k] (S : Finset (Plane k))
theorem exists_last (hS : ∀ g∈S, Irreducible g ∧ 0 < (nest k g).natDegree) (hs : f ∈ S) :
    ∃ j : ℕ, ∃ g ∈ S, val g (Z s j) (W s j) = 0 ∧
      ∀ l : ℕ, j < l → ∀ h ∈ S, val h (Z s l) (W s l) ≠ 0 := by
  let Hits : Set ℕ := ⋃ g∈S, {j | val g (Z s j) (W s j) = 0}
  have hf : Hits.Finite := S.finite_toSet.biUnion fun g hg ↦ finite_hits s g (hS g hg).1 (hS g hg).2
  have h0 : 0 ∈ Hits := Set.mem_iUnion₂.mpr ⟨f, hs, by simp [s.onCurve]⟩
  obtain ⟨j,hj,hm⟩ := hf.exists_maximal ⟨0,h0⟩
  obtain ⟨g,hg,he⟩ := Set.mem_iUnion₂.mp hj
  refine ⟨j,g,hg,he, ?_⟩
  intro l hgt h hmem hz
  exact hgt.not_ge (hm (Set.mem_iUnion₂.mpr ⟨h,hmem,hz⟩) hgt.le)
theorem exists_clean (hS : ∀ g∈S, Irreducible g ∧ 0 < (nest k g).natDegree) (hs : f ∈ S)
    (hq : ∀ g∈S, ∀ g'∈S, Associated g g' → g = g') :
    ∃ j : ℕ, ∃ g ∈ S, Normal s.D g (Z s j) (W s j) s.t ∧
      ∀ h∈S, Clean g h (Z s j) (W s j) s.t ∧
       ∀ u, (contact h (Z s j + s.t) (W s j + s.t⁻¹)).IsRoot u →
        Transcendental k (Z s j + s.t + u) := by
  obtain ⟨j,g,hg,hp,hmax⟩ := exists_last s S hS hs
  have hZ := transcendental_of_derivation s.D (nonstationary s (j : k))
  have hn : Normal s.D g (Z s j) (W s j) s.t :=
    ⟨s.dt,hp,tangent_at_hit s j g hp,ExteriorSeed.dw_ne (hS g hg).1 (hS g hg).2 hZ hp, by
      rw [← s.dt, ← map_add, ← Z_succ]; exact nonstationary s _⟩
  refine ⟨j,g,hg,hn,?_⟩
  intro h hh
  let P := contact h (Z s j + s.t) (W s j + s.t⁻¹)
  have nonzero {u : s.K} (hu : P.IsRoot u) : u ≠ 0 := by
    rintro rfl; exact (hn.no_escape (hS h hh).1.ne_zero).1 hu
  have on {u : s.K} (hu : P.IsRoot u) : val h (Z s j + s.t + u) (W s j+s.t⁻¹+u⁻¹) = 0 := by
    apply (mul_eq_zero.mp ((contact_eval h _ _ (nonzero hu)).symm.trans hu)).resolve_left
      (pow_ne_zero _ (nonzero hu))
  have trans {u : s.K} (hu : P.IsRoot u) : Transcendental k (Z s j + s.t + u) := by
    simpa only [Z_succ] using contact_trans s ((j:k)+1) h (hS h hh).1 (hS h hh).2 (nonzero hu)
      (by simpa only [Z_succ,W_succ] using on hu)
  refine ⟨⟨(hS h hh).1.ne_zero,fun u hu ↦ Or.inr (ExteriorSeed.dw_ne (hS h hh).1 (hS h hh).2
    (trans hu) (on hu)), ?_, ?_⟩,fun _ hu ↦ trans hu⟩
  · intro hu
    have he := hmax (j+2) (by omega) h hh
    exfalso; apply he
    simpa only [show j+2=j+1+1 by omega,Nat.cast_add,Nat.cast_one,Z_succ,W_succ] using on hu
  · intro hu
    left
    have he : val h (Z s j) (W s j) = 0 := by simpa using on hu
    exact hq h hh g hg (associated_of_hit hZ (hS h hh).1 (hS g hg).1 (hS h hh).2 he hp)
end Maximum
section Witness
universe u
variable {k : Type u} [Field k] {ι : Type*}
structure Witness (F : ι → k[X][X]) where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra k K]
  [instCharZero : CharZero K]
  [instIsAlgClosed : IsAlgClosed K]
  i : ι
  z : K
  w : K
  t : K
  D : Derivation k K K
  normal : Normal D ((nest k).symm (F i)) z w t
  high : 2 ≤ (F i).natDegree
  clean : ∀ l, Clean ((nest k).symm (F i)) ((nest k).symm (F l)) z w t
  mobile : ∀ l u, (contact ((nest k).symm (F l)) (z+t) (w+t⁻¹)).IsRoot u →
      Transcendental k (z+t+u)
attribute [instance] Witness.instField Witness.instAlgebra Witness.instCharZero Witness.instIsAlgClosed
theorem exists_witness [Finite ι] [CharZero k] [IsAlgClosed k] (F : ι → k[X][X])
    (hf : ∀ i, Irreducible (F i)) (hpos : ∀ i, 0 < (F i).natDegree)
    (hsize : ∀ i r, ((F i).coeff r).natDegree ≤ (F i).natDegree)
    (hq : ∀ i l, Associated (F i) (F l) → F i = F l) (j : ι) (hd : 2 ≤ (F j).natDegree) :
    Nonempty (Witness F) := by
  classical
  have := Fintype.ofFinite ι
  let G := fun i ↦ (nest k).symm (F i)
  let S := Finset.univ.image G
  have mem (i : ι) : G i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have eq_nest (i : ι) : nest k (G i) = F i := (nest k).apply_symm_apply _
  have hS : ∀ g∈S, Irreducible g ∧ 0 < (nest k g).natDegree := by
    intro g hg
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hg
    rw [eq_nest]; exact ⟨(MulEquiv.irreducible_iff (nest k).symm).2 (hf i), hpos i⟩
  have hq' : ∀ g∈S, ∀ h∈S, Associated g h → g = h := by
    intro g hg h hh he
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨l,-,rfl⟩ := Finset.mem_image.mp hh
    apply (nest k).injective; rw [eq_nest,eq_nest]
    apply hq; rw [←eq_nest i, ←eq_nest l]; exact he.map (nest k).toMonoidHom
  have hgj : 2 ≤ (nest k (G j)).natDegree := by rwa [eq_nest]
  obtain ⟨s⟩ := ExteriorSeed.exists_seed (hS (G j) (mem j)).1 hgj
  obtain ⟨J,g,hg,N,h⟩ := exists_clean s S hS (mem j) hq'
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hg
  refine ⟨⟨s.K, i, Z s J, W s J, s.t, s.D, N, ?_, fun l ↦ (h (G l) (mem l)).1,
    fun l ↦ (h (G l) (mem l)).2⟩⟩
  rw [← eq_nest i]
  apply still_high s J (hS _ (mem i)).1.ne_zero N.onCurve
  simpa only [eq_nest] using hsize i
end Witness
end
end Erdos104.ExteriorFold
