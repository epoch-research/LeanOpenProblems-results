import Submission.HeightContact9

/-! Projection9. -/

namespace Erdos101.Projection9
noncomputable section
open Finset Matrix Erdos101.HeightContact9
open scoped Matrix
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {d : ℕ}

def row (t : k) : (Fin d → K) →ₗ[K] K where
  toFun x := ∑ i : Fin d, (algebraMap k K t) ^ (i : ℕ) * x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl; intro i _; ring

lemma recover (t : Fin d → k) (ht : Function.Injective t) (x : Fin d → K) :
    ((vandermonde t)⁻¹.map (algebraMap k K)) *ᵥ (fun i => row (t i) x) = x := by
  have hi : IsUnit (vandermonde t).det := by
    rw [isUnit_iff_ne_zero, det_vandermonde]
    refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (ht.ne (ne_of_gt (mem_Ioi.mp hj)))
  have hex : (fun i => row (t i) x) = (vandermonde t).map (algebraMap k K) *ᵥ x := by
    ext i; simp only [row, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct,
      map_apply, vandermonde_apply, map_pow]
  rw [hex, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ hi, Matrix.map_one, one_mulVec] <;> simp

omit [Field k] in
private lemma samples {s : Set k} (h : s.Infinite) (d : ℕ) :
    ∃ t : Fin d → k, Function.Injective t ∧ ∀ i, t i ∈ s := by
  let e := Set.Infinite.natEmbedding s h
  refine ⟨fun i => (e i.val).val, ?_, fun i => (e i.val).property⟩
  intro i j h; exact Fin.ext (e.injective (Subtype.ext h))

lemma finite_zero {x : Fin d → K} (hx : x ≠ 0) : {t : k | row t x = 0}.Finite := by
  by_contra! hi
  obtain ⟨t, ht, hk⟩ := samples hi d
  apply hx
  rw [← recover t ht x, show (fun i => row (t i) x) = 0 from funext hk, mulVec_zero]

lemma finite_drop (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v)
    (htv : ∀ z : k, v (algebraMap k K z) ≤ 1) {x : Fin d → K} (hx : x ≠ 0) :
    {t : k | v (row t x) < box v x}.Finite := by
  by_contra! hi
  obtain ⟨t,ht,hk⟩ := samples hi d
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun a => v (x a))
  change v (x j) = box v x at hj
  let A := (vandermonde t)⁻¹
  have hr : x j = ∑ l, (algebraMap k K (A j l)) * (row (t l) x) :=
    (congrFun (recover t ht x) j).symm
  have H (l) : v ((algebraMap k K (A j l)) * row (t l) x) < box v x := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) (htv _)) (hk l)
  obtain ⟨l,hl⟩ := exists_eq_ciSup_of_finite (f := fun l => v ((algebraMap k K (A j l)) * row (t l) x))
  exact (lt_irrefl _ <| calc box v x = v (x j) := hj.symm
    _ = v (∑ l, (algebraMap k K (A j l)) * (row (t l) x)) := congrArg v hr
    _ ≤ _ := hn.apply_sum_univ_le
    _ = _ := hl.symm
    _ < box v x := H l)

lemma row_le [Nonempty (Fin d)] (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v)
    (htv : ∀ z : k, v (algebraMap k K z) ≤ 1) (x : Fin d → K) (t : k) :
    v (row t x) ≤ box v x := by
  change v (∑ i : Fin d, algebraMap k K t ^ (i:ℕ) * x i) ≤ _
  apply hn.apply_sum_univ_le.trans (ciSup_le (fun i => ?_))
  rw [map_mul, ← map_pow]
  exact (mul_le_of_le_one_left (v.nonneg _) (htv _)).trans (coord_le v x i)

lemma finite_places [Nonempty (Fin d)] {P : Type*} (v : P → AbsoluteValue K ℝ)
    (hs : ∀ c : K, c ≠ 0 → {p | v p c ≠ 1}.Finite) {x : Fin d → K} {s : k}
    (hxs : row s x ≠ 0) : {p | v p (row s x) < box (v p) x}.Finite := by
  have h (i : Fin d) : {p | 1 < v p (x i)}.Finite := by
    by_cases hi : x i = 0
    · simp [hi, show ¬ (1 : ℝ) < 0 by norm_num]
    · exact (hs _ hi).subset fun _ hp => ne_of_gt hp
  refine ((hs _ hxs).union (Set.finite_iUnion h)).subset ?_
  intro p hp
  by_contra! hh
  obtain ⟨h0, h1⟩ := not_or.mp hh
  have hr : v p (row s x) = 1 := not_ne_iff.mp h0
  have he : box (v p) x ≤ 1 := ciSup_le fun i => le_of_not_gt (fun e => h1 <| Set.mem_iUnion.mpr ⟨i, e⟩)
  exact (not_lt_of_ge (he.trans_eq hr.symm)) hp

def proj {r : ℕ} (t : Fin r → k) : (Fin d → K) →ₗ[K] (Fin r → K) :=
  LinearMap.pi fun i => row (t i)

def minor (s t : k) (x y : Fin d → K) := row s x * row t y - row s y * row t x

private def pairCoeffs (s : k) (u : Fin 2 → Fin d → K) : Fin 2 → K := ![-row s (u 1), row s (u 0)]

private def pairVec (s : k) (u : Fin 2 → Fin d → K) : Fin d → K := ∑ i, pairCoeffs s u i • u i

private lemma pairVec_ne (s : k) {u : Fin 2 → Fin d → K}
    (hu : LinearIndependent K u) (hn : row s (u 0) ≠ 0) : pairVec s u ≠ 0 := by
  intro h
  apply hn
  exact Fintype.linearIndependent_iff.mp hu _ h 1

private lemma row_pairVec (s t : k) (u : Fin 2 → Fin d → K) :
    row t (pairVec s u) = minor s t (u 0) (u 1) := by
  simp [pairVec, pairCoeffs, Fin.sum_univ_two, minor, smul_eq_mul]; ring

private def cof (s t : k) (u : Fin 3 → Fin d → K) : Fin 3 → K :=
  ![minor s t (u 1) (u 2), minor s t (u 2) (u 0), minor s t (u 0) (u 1)]

private def cofVec (s t : k) (u : Fin 3 → Fin d → K) : Fin d → K := ∑ i, cof s t u i • u i

private lemma cofVec_ne (s t : k) {u : Fin 3 → Fin d → K} (hu : LinearIndependent K u)
    (hm : minor s t (u 0) (u 1) ≠ 0) : cofVec s t u ≠ 0 := by
  intro h
  apply hm
  exact Fintype.linearIndependent_iff.mp hu _ h 2

private lemma pair_independent_of_minor (s t b : k) (u : Fin 2 → Fin d → K)
    (hm : minor s t (u 0) (u 1) ≠ 0) : LinearIndependent K (proj ![s,t,b] ∘ u) := by
  let A : Matrix (Fin 2) (Fin 2) K := fun i j => row (![s,t] i) (u j)
  have hA : A.det ≠ 0 := by rw [det_fin_two]; simpa [A, minor, mul_comm] using hm
  let f : (Fin 3 → K) →ₗ[K] (Fin 2 → K) := LinearMap.pi fun i => LinearMap.proj i.castSucc
  apply LinearIndependent.of_comp f
  have he : f ∘ (proj ![s,t,b] ∘ u) = A.col := by funext j i; fin_cases i <;> rfl
  rw [he]; exact linearIndependent_cols_of_det_ne_zero hA

private lemma triple_independent_of_cof (s t b : k) (u : Fin 3 → Fin d → K)
    (hm : row b (cofVec s t u) ≠ 0) : LinearIndependent K (proj ![s,t,b] ∘ u) := by
  let A : Matrix (Fin 3) (Fin 3) K := fun i j => row (![s,t,b] i) (u j)
  have he : row b (cofVec s t u) = A.det := by
    rw [det_fin_three]; simp [cofVec, cof, Fin.sum_univ_three, A, minor, smul_eq_mul]; ring
  exact linearIndependent_cols_of_det_ne_zero (A := A) (he ▸ hm)

theorem simultaneous [Infinite k] [Nonempty (Fin d)]
    {P A : Type*} [Finite A] (v : P → AbsoluteValue K ℝ)
    (hn : ∀ p, IsNonarchimedean (v p)) (ht : ∀ p (z : k), v p (algebraMap k K z) ≤ 1)
    (hsupp : ∀ c : K, c ≠ 0 → {p | v p c ≠ 1}.Finite) (x : A → Fin d → K) (hx : ∀ a, x a ≠ 0) :
    ∃ w : Fin 3 → k, (∀ a, proj w (x a) 0 ≠ 0) ∧
      (∀ p a, box (v p) (proj w (x a)) = box (v p) (x a)) ∧
      (∀ j : Fin 2 → A, LinearIndependent K (proj w ∘ (x ∘ j)) ↔ LinearIndependent K (x ∘ j)) ∧
      (∀ j : Fin 3 → A, LinearIndependent K (proj w ∘ (x ∘ j)) ↔ LinearIndependent K (x ∘ j)) := by
  classical
  obtain ⟨s, hsf⟩ := (Set.finite_iUnion (fun a => finite_zero (k := k) (hx a))).exists_notMem
  have hs (a : A) : row s (x a) ≠ 0 := fun h => hsf (Set.mem_iUnion.mpr ⟨a, h⟩)
  let bad (a : A) := {p | v p (row s (x a)) < box (v p) (x a)}
  let D (a : A) := ⋃ p ∈ bad a, {t : k | v p (row t (x a)) < box (v p) (x a)}
  have hD (a : A) : (D a).Finite :=
    (finite_places v hsupp (hs a)).biUnion (fun p _ => finite_drop _ (hn p) (ht p) (hx a))
  let J2 := {j : Fin 2 → A // LinearIndependent K (x ∘ j)}
  let J3 := {j : Fin 3 → A // LinearIndependent K (x ∘ j)}
  have za (j : J2) := finite_zero (k := k) (pairVec_ne s j.2 (hs (j.1 0)))
  obtain ⟨t, ht'⟩ := ((Set.finite_iUnion hD).union (Set.finite_iUnion za)).exists_notMem
  have htD (a : A) (p : P) (hp : p ∈ bad a) : box (v p) (x a) ≤ v p (row t (x a)) := by
    apply le_of_not_gt
    intro h; exact ht' (Or.inl (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp,h⟩⟩⟩))
  have hminor (j : Fin 2 → A) (hj : LinearIndependent K (x ∘ j)) : minor s t (x (j 0)) (x (j 1)) ≠ 0 := by
    intro h
    apply ht' (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩, ?_⟩))
    change row t (pairVec s (x ∘ j)) = 0
    rw [row_pairVec]
    exact h
  have zb (j : J3) : {z : k | row z (cofVec s t (x ∘ j.1)) = 0}.Finite := by
    apply finite_zero (cofVec_ne s t j.2 ?_)
    exact hminor (j.1 ∘ Fin.castSuccEmb) (j.2.comp _ Fin.castSuccEmb.injective)
  obtain ⟨b, hb⟩ := (Set.finite_iUnion zb).exists_notMem
  refine ⟨![s,t,b], hs, ?_, ?_, ?_⟩
  · intro p a
    apply le_antisymm (ciSup_le (fun i => row_le _ (hn p) (ht p) (x a) (![s,t,b] i)))
    by_cases hh : p ∈ bad a
    · exact (htD a p hh).trans (coord_le _ (proj ![s,t,b] (x a)) 1)
    · exact (le_of_not_gt hh).trans (coord_le _ (proj ![s,t,b] (x a)) 0)
  · intro j; refine ⟨LinearIndependent.of_comp _, fun hj => ?_⟩
    exact pair_independent_of_minor s t b _ (hminor j hj)
  · intro j; refine ⟨LinearIndependent.of_comp _, fun hj => ?_⟩
    apply triple_independent_of_cof
    exact fun h => hb (Set.mem_iUnion.mpr ⟨⟨j,hj⟩, h⟩)

lemma proj_matrix {r : ℕ} (w : Fin r → k) (x : Fin d → K) : proj w x =
    ((Matrix.of (fun i j => w i ^ (j : Fin d).val)).map (algebraMap k K)) *ᵥ x := by
  funext i
  simp only [proj, LinearMap.pi_apply, row, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct,
    map_apply, Matrix.of_apply, map_pow]

lemma proj_algHom {r : ℕ} {L : Type*} [Field L] [Algebra k L]
    (f : K →ₐ[k] L) (w : Fin r → k) (x : Fin d → K) : proj w (f ∘ x) = f ∘ proj w x := by
  funext i
  simp only [proj, LinearMap.pi_apply, row, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    map_sum, map_mul, map_pow, AlgHom.commutes]

lemma box_wedge_proj_le {r : ℕ} [Nonempty (Fin d)] [Nonempty (Fin r)]
    (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v) (hc : ∀ z : k, v (algebraMap k K z) ≤ 1)
    (w : Fin r → k) (x y : Fin d → K) : box v (wedge (proj w x) (proj w y)) ≤ box v (wedge x y) := by
  let A (i : Fin r) (j : Fin d) := (algebraMap k K (w i)) ^ j.val
  have ha (i j) : v (A i j) ≤ 1 := by simpa only [A, ←map_pow] using hc ((w i) ^ j.val)
  refine ciSup_le fun ⟨p,q⟩ => ?_
  have he : wedge (proj w x) (proj w y) (p,q) = ∑ i, ∑ j, A p i * A q j * wedge x y (i,j) := by
    change (∑ i, A p i * x i) * (∑ j, A q j * y j) - (∑ j, A q j * x j) * (∑ i, A p i * y i) = _
    rw [mul_comm (∑ j, A q j * x j)]
    simp only [sum_mul, mul_sum, wedge, mul_sub, sum_sub_distrib]
    congr 1 <;> rw [sum_comm] <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring
  rw [he]
  apply hn.apply_sum_univ_le.trans (ciSup_le fun i => ?_)
  apply hn.apply_sum_univ_le.trans (ciSup_le fun j => ?_)
  rw [map_mul, map_mul]
  apply (mul_le_of_le_one_left (v.nonneg _) ?_).trans (coord_le _ _ _)
  exact (mul_le_of_le_one_right (v.nonneg _) (ha q j)).trans (ha p i)

lemma contact_proj_le {r : ℕ} [Nonempty (Fin d)] [Nonempty (Fin r)]
    (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v) (hc : ∀ z : k, v (algebraMap k K z) ≤ 1)
    (w : Fin r → k) (x y : Fin d → K) (hx : box v (proj w x) = box v x)
    (hy : box v (proj w y) = box v y) (hw : wedge (proj w x) (proj w y) ≠ 0) :
    contact v x y ≤ contact v (proj w x) (proj w y) := by
  have h := Real.log_le_log (box_pos v hw) (box_wedge_proj_le v hn hc w x y)
  simp only [contact, hx, hy]; linarith

lemma independent_pair_iff_wedge {I : Type*} (u : Fin 2 → I → K) :
    LinearIndependent K u ↔ wedge (u 0) (u 1) ≠ 0 := by
  constructor
  · intro hi hz
    obtain ⟨j, hj⟩ : ∃ j, u 0 j ≠ 0 := Function.ne_iff.mp (hi.ne_zero 0)
    have e : ∑ i, (![-u 1 j, u 0 j] : Fin 2 → K) i • u i = 0 := by
      ext h
      have hh := congrFun hz (j,h)
      simp [wedge] at hh
      simp [Fin.sum_univ_two, smul_eq_mul]
      linear_combination hh
    exact hj (Fintype.linearIndependent_iff.mp hi _ e 1)
  · intro hw
    obtain ⟨⟨p,q⟩,hpq⟩ := Function.ne_iff.mp hw
    let A : Matrix (Fin 2) (Fin 2) K := fun i j => u j (![p,q] i)
    have hA : A.det ≠ 0 := by
      rw [det_fin_two]
      simpa [A, wedge, mul_comm] using hpq
    let f : (I → K) →ₗ[K] (Fin 2 → K) := LinearMap.pi fun i => LinearMap.proj (![p,q] i)
    exact LinearIndependent.of_comp f (linearIndependent_cols_of_det_ne_zero (A := A) hA)

theorem simultaneous_contacts [Infinite k] [Nonempty (Fin d)]
    {P A : Type*} [Finite A] (v : P → AbsoluteValue K ℝ)
    (hn : ∀ p, IsNonarchimedean (v p)) (ht : ∀ p (z : k), v p (algebraMap k K z) ≤ 1)
    (hsupp : ∀ c : K, c ≠ 0 → {p | v p c ≠ 1}.Finite) (x : A → Fin d → K) (hx : ∀ a, x a ≠ 0) :
    ∃ w : Fin 3 → k, (∀ a, proj w (x a) 0 ≠ 0) ∧
      (∀ p a, box (v p) (proj w (x a)) = box (v p) (x a)) ∧
      (∀ a b, wedge (proj w (x a)) (proj w (x b)) ≠ 0 ↔ wedge (x a) (x b) ≠ 0) ∧
      (∀ j : Fin 3 → A, LinearIndependent K (proj w ∘ (x ∘ j)) ↔ LinearIndependent K (x ∘ j)) ∧
      (∀ p a b, wedge (x a) (x b) ≠ 0 →
        contact (v p) (x a) (x b) ≤ contact (v p) (proj w (x a)) (proj w (x b))) := by
  obtain ⟨w,hchart,hbox,h2,h3⟩ := simultaneous v hn ht hsupp x hx
  have hwed (a b : A) := h2 ![a,b]
  simp only [independent_pair_iff_wedge, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hwed
  refine ⟨w,hchart,hbox,hwed,h3,?_⟩
  exact fun p a b hw => contact_proj_le _ (hn p) (ht p) w (x a) (x b) (hbox p a) (hbox p b) ((hwed a b).mpr hw)

end
end Erdos101.Projection9
