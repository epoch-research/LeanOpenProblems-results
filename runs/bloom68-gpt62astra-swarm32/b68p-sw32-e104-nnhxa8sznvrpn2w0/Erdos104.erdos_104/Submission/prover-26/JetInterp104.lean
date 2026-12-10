import FormalConjecturesUtil

/-!
# A nonsingular interpolation lemma for planar jet samples

Given many pairs `(xᵢ,yᵢ)` with distinct `xᵢ`, a large subfamily lies on a
bivariate polynomial of small degree for which all those points are regular
in the `Y` direction. The base field can itself be a function field: the two
entries of the sample may, for example, be `fᵢ` and its derivative.
-/

open Polynomial Function Finset

namespace Erdos104.JetInterp

variable {K : Type*} [Field K]

abbrev Bi (K : Type*) [Field K] := Polynomial K[X]

/-- Coordinate degrees, with the outer polynomial variable denoting `Y`. -/
def Bounded (p : Bi K) (a b : ℕ) : Prop :=
  (∀ k, (p.coeff k).natDegree ≤ a) ∧ p.natDegree ≤ b

theorem Bounded.sum {I : Type*} {S : Finset I} {p : I → Bi K} {a b : ℕ}
    (h : ∀ i ∈ S, Bounded (p i) a b) : Bounded (∑ i ∈ S, p i) a b := by
  constructor
  · intro k
    rw [finsetSum_coeff]
    exact natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).1 k)
  · exact natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).2)

theorem Bounded.mul {p q : Bi K} {a b c d : ℕ}
    (hp : Bounded p a b) (hq : Bounded q c d) : Bounded (p*q) (a+c) (b+d) := by
  constructor
  · intro k
    rw [coeff_mul]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact natDegree_mul_le.trans (Nat.add_le_add (hp.1 _) (hq.1 _))
  · exact natDegree_mul_le.trans (Nat.add_le_add hp.2 hq.2)

private theorem bounded_Ysub (y : K) : Bounded (X - C (C y) : Bi K) 0 1 := by
  constructor
  · intro k
    rcases k with _ | k
    · simp
    · rcases k with _ | k
      · simp
      · simp [coeff_X]
  · exact (natDegree_sub_le _ _).trans (by simp)

private abbrev Ix (d : ℕ) := Fin (d+1) × Fin (d+1)
private abbrev W (K : Type*) (d : ℕ) := Ix d → K

private def valVec (d : ℕ) (x y : K) : W K d := fun j => x^j.1.val * y^j.2.val

private noncomputable def form {d : ℕ} (c : W K d →ₗ[K] K) : Bi K :=
  ∑ j : (Ix d), monomial j.2.val (monomial j.1.val (c ((Pi.basisFun K (Ix d)) j)))

private theorem bounded_form {d : ℕ} (c : W K d →ₗ[K] K) : Bounded (form c) d d := by
  apply Bounded.sum
  intro j _
  constructor
  · intro k
    rw [coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.1.isLt)
    · simp
  · exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.2.isLt)

private theorem eval_form {d : ℕ} (c : W K d →ₗ[K] K) (x y : K) :
    (form c).eval₂ (evalRingHom x) y = c (valVec d x y) := by
  classical
  have h := congrArg c ((Pi.basisFun K (Ix d)).sum_repr (valVec d x y))
  rw [map_sum] at h
  rw [form, eval₂_finsetSum, ← h]
  apply sum_congr rfl
  intro j hj
  simp [valVec, mul_comm, mul_left_comm, mul_assoc]

private theorem coeff_form {d : ℕ} (c : W K d →ₗ[K] K) (k l : Fin (d+1)) :
    ((form c).coeff l.val).coeff k.val = c ((Pi.basisFun K (Ix d)) (k,l)) := by
  classical
  simp only [form, finsetSum_coeff, coeff_monomial]
  rw [sum_eq_single (k,l)]
  · simp
  · rintro ⟨i,j⟩ hij hne
    by_cases h : j=l
    · subst j
      have ht : i.val ≠ k.val := fun ht => hne (by congr 1; exact Fin.ext ht)
      simp [coeff_monomial, ht]
    · simp [show j.val ≠ l.val from fun e => h (Fin.ext e)]
  · simp

private theorem form_ne {d : ℕ} {c : W K d →ₗ[K] K} (hc : c ≠ 0) : form c ≠ 0 := by
  intro hh
  apply hc
  apply (Pi.basisFun K (Ix d)).ext
  rintro ⟨k,l⟩
  simpa [hh] using (coeff_form c k l).symm

private theorem iterate_bounded {p : Bi K} {d : ℕ} (hp : Bounded p d d) (m : ℕ) :
    Bounded (derivative^[m] p) d d := by
  constructor
  · intro k
    rw [coeff_iterate_derivative]
    -- Multiplication by a natural constant does not increase the inner degree.
    simp only [nsmul_eq_mul, ← C_eq_natCast]
    exact natDegree_mul_le.trans (by simpa using hp.1 (k+m))
  · exact (natDegree_iterate_derivative ..).trans ((Nat.sub_le ..).trans hp.2)

private theorem singularCase {I : Type*} [Fintype I] [CharZero K]
    (x y : I → K) (hx : Injective x) {d : ℕ} {p : Bi K}
    (hp : p ≠ 0) (hd : Bounded p d d)
    (hzero : ∀ i, p.eval₂ (evalRingHom (x i)) (y i) = 0)
    (dpos : 0 < d) (hs : d + (d+1) * (d+1)^2 ≤ Fintype.card I) :
    ∃ (S : Finset I) (q : Bi K), (d+1)^2 ≤ S.card ∧ Bounded q d d ∧
      ∀ i ∈ S, q.eval₂ (evalRingHom (x i)) (y i) = 0 ∧
        q.derivative.eval₂ (evalRingHom (x i)) (y i) ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra! hn
    exact hp (Polynomial.ext fun k => by simpa using hn k)
  let T := univ.filter fun i => (p.coeff k).eval (x i) ≠ 0
  let U := univ.filter fun i => (p.coeff k).eval (x i) = 0
  have hu : U.card ≤ d := by
    rw [← card_image_of_injective U hx]
    refine (card_le_degree_of_subset_roots (p := p.coeff k) ?_).trans (hd.1 k)
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact (mem_roots hk).mpr (mem_filter.mp hi).2
  have ht : (d+1) * (d+1)^2 ≤ T.card := by
    have hc : U.card + T.card = Fintype.card I := by
      simpa only [U,T,card_univ] using
        card_filter_add_card_filter_not (s := (univ : Finset I))
          (p := fun i => (p.coeff k).eval (x i) = 0)
    omega
  let v (i : I) := p.map (evalRingHom (x i))
  have hne (i) (hi : i ∈ T) : v i ≠ 0 := by
    intro h
    have ht := congrArg (fun h : K[X] => h.coeff k) h
    simp [v] at ht
    exact (mem_filter.mp hi).2 ht
  let r (i : I) := (v i).rootMultiplicity (y i)
  have hr (i) (hi : i ∈ T) : 0 < r i ∧ r i ≤ d := by
    refine ⟨(rootMultiplicity_pos (hne i hi)).mpr ?_, ?_⟩
    · simpa only [v, IsRoot.def, ← eval₂_eq_eval_map] using hzero i
    · have h := natDegree_le_of_dvd ((v i).pow_rootMultiplicity_dvd (y i)) (hne i hi)
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at h
      exact h.trans (natDegree_map_le.trans hd.2)
  obtain ⟨b, hb, hbig⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := T) (t := range (d+1)) (f := r) (n := (d+1)^2)
    (fun i hi => mem_range.mpr (by have hh := (hr i hi).2; omega))
    (by simp) (by simpa using ht)
  let S := T.filter (fun i => r i = b)
  have hbpos : 0 < b := by
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < (d+1)^2 by positivity) hbig)
    obtain ⟨hT,hb⟩ := mem_filter.mp hi
    exact hb ▸ (hr i hT).1
  let q := derivative^[b-1] p
  refine ⟨S,q,hbig,iterate_bounded hd _,?_⟩
  intro i hi
  obtain ⟨hT,hb⟩ := mem_filter.mp hi
  have hroot (m : ℕ) (hm : m < b) : ((derivative^[m]) (v i)).IsRoot (y i) :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity (show m < r i by omega)
  have hnroot : ¬((derivative^[b]) (v i)).IsRoot (y i) := by
    intro h
    have hbad := (lt_rootMultiplicity_iff_isRoot_iterate_derivative (hne i hT)
      (t := y i) (n := b)).mpr (by
        intro m hm
        rcases hm.lt_or_eq with h' | rfl
        · exact hroot m h'
        · exact h)
    change b < r i at hbad
    omega
  have hbp : b - 1 + 1 = b := by omega
  constructor
  · rw [eval₂_eq_eval_map, show q.map (evalRingHom (x i)) = derivative^[b-1] (v i) by
                              exact (iterate_derivative_map ..).symm]
    exact hroot _ (by omega)
  · rw [eval₂_eq_eval_map, show q.derivative = derivative^[b] p by
                              dsimp [q]; conv_rhs => rw [← hbp, iterate_succ_apply']]
    rw [← iterate_derivative_map]
    exact hnroot

/-- Jet interpolation with a large regular subsample. All degree estimates are
uniform in the field and in the points themselves. -/
theorem exists_nonsingular_jet_subsample {I : Type*} [Fintype I] [CharZero K]
    (x y : I → K) (hx : Injective x) {d : ℕ} (dpos : 0 < d)
    (hs : d + (d+1) * (d+1)^2 ≤ Fintype.card I) :
    ∃ (S : Finset I) (q : Bi K), (d+1)^2 ≤ S.card ∧ Bounded q (2*d) (2*d+1) ∧
      ∀ i ∈ S, q.eval₂ (evalRingHom (x i)) (y i) = 0 ∧
        q.derivative.eval₂ (evalRingHom (x i)) (y i) ≠ 0 := by
  classical
  let v : I → W K d := fun i => valVec d (x i) (y i)
  let V := Submodule.span K (Set.range v)
  by_cases hv : V = ⊤
  · obtain ⟨J,a,ha,hsp,hli⟩ := exists_linearIndependent' K v
    have : Finite J := Finite.of_injective a ha
    let _ := Fintype.ofFinite J
    let b := Module.Basis.mk hli (le_of_eq ((show V = ⊤ from hv).symm.trans hsp.symm))
    have hb (j : J) : b j = v (a j) := Module.Basis.mk_apply ..
    let L (j : J) := form (b.coord j)
    have hL (i j : J) : (L i).eval₂ (evalRingHom (x (a j))) (y (a j)) =
        if i=j then 1 else 0 := by
      dsimp only [L]
      rw [eval_form, ← show v (a j) = valVec d (x (a j)) (y (a j)) from rfl,
        ← hb, Module.Basis.coord_apply, Module.Basis.repr_self]
      simp [Finsupp.single_apply, eq_comm]
    let q : Bi K := ∑ i : J, (X - C (C (y (a i)))) * ((L i)*(L i))
    have hcard : (d+1)^2 = Fintype.card J := by
      convert! Module.finrank_eq_card_basis b using 1
      simp only [Module.finrank_pi, Ix, W, Fintype.card_prod, Fintype.card_fin, sq]
    refine ⟨univ.image a,q,?_,?_,?_⟩
    · rw [card_image_of_injective _ ha, card_univ, hcard]
    · apply Bounded.sum
      intro i _
      convert! (bounded_Ysub (y (a i))).mul ((bounded_form (b.coord i)).mul
        (bounded_form (b.coord i))) using 1 <;> omega
    · intro k hk
      obtain ⟨j, -, rfl⟩ := mem_image.mp hk
      let E := eval₂RingHom (evalRingHom (x (a j))) (y (a j))
      have he (i : J) : E (L i) = if i=j then 1 else 0 := hL i j
      have he₁ (i : J) : E (X - C (C (y (a i)))) = y (a j) - y (a i) := by simp [E]
      change E q = 0 ∧ E q.derivative ≠ 0
      constructor
      · dsimp only [q]
        rw [map_sum]; apply sum_eq_zero
        intro i _
        by_cases e : i=j <;> simp [map_mul, he, he₁, e]
      · suffices E q.derivative = 1 by simp [this]
        dsimp only [q]
        rw [derivative_sum, map_sum, sum_eq_single j]
        · simp [derivative_mul, map_add, map_mul, he₁, he]
        · intro i _ hij
          simp [derivative_mul, map_add, map_mul, he, hij]
        · simp
  · obtain ⟨c,hc,hkill⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hv) inferInstance
    have hz (i : I) : (form c).eval₂ (evalRingHom (x i)) (y i) = 0 := by
      rw [eval_form]
      exact (Submodule.mem_bot K).mp (hkill ▸
        (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self i)) : c (v i) ∈ V.map c))
    obtain ⟨S,q,hcard,hb,h⟩ := singularCase x y hx (form_ne hc) (bounded_form c) hz dpos hs
    exact ⟨S,q,hcard,⟨fun k => (hb.1 k).trans (by omega), hb.2.trans (by omega)⟩,h⟩

end Erdos104.JetInterp
