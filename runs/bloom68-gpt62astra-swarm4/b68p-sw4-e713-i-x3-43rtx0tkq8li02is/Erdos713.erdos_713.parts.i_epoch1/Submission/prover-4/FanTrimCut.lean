import Submission.FanFree

/-!
# Cheap degree truncation from a hereditary extremal estimate

For a forbidden graph `F` with `ex(k,F) ≤ A k^α`, partition `Fin n` into
intervals of length `k = #S`.  The ordered edges from `S` into each interval
are charged to the degree sum of an induced graph on at most `2*k` vertices.
This controls the cost of isolating high-degree vertices without changing `n`.
-/

namespace Erdos713.Fan.Trim
open SimpleGraph Finset

section Volume
variable {V W : Type*} [Fintype V] [DecidableEq V] (Q : SimpleGraph V) {F : SimpleGraph W}

open scoped Classical in
/-- Cost of a spanning deletion whenever `S` meets every deleted edge. -/
theorem edge_cost [DecidableRel Q.Adj] (J : SimpleGraph V) (S : Finset V)
    (hit : ∀ ⦃a b⦄, Q.Adj a b → ¬ J.Adj a b → a ∈ S ∨ b ∈ S) :
    Q.edgeFinset.card ≤ J.edgeFinset.card + ∑ v ∈ S, Q.degree v := by
  let lost := S.biUnion fun x => Q.incidenceFinset x
  have hsub : Q.edgeFinset ⊆ J.edgeFinset ∪ lost := by
    rintro e he
    obtain ⟨a, b⟩ := e
    have hab := Q.mem_edgeSet.mp (mem_edgeFinset.mp he)
    by_cases hj : J.Adj a b
    · exact mem_union_left _ (mem_edgeFinset.mpr (J.mem_edgeSet.mpr hj))
    apply mem_union_right J.edgeFinset
    rcases hit hab hj with ha | hb
    · exact mem_biUnion.mpr ⟨a, ha, (Q.mem_incidenceFinset ..).mpr
        (Q.mk'_mem_incidenceSet_iff.mpr ⟨hab, Or.inl rfl⟩)⟩
    · exact mem_biUnion.mpr ⟨b, hb, (Q.mem_incidenceFinset ..).mpr
        (Q.mk'_mem_incidenceSet_iff.mpr ⟨hab, Or.inr rfl⟩)⟩
  have hcost : lost.card ≤ ∑ v ∈ S, Q.degree v := by
    simpa only [card_incidenceFinset_eq_degree] using
      (card_biUnion_le (s := S) (t := fun x => Q.incidenceFinset x))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hcost _))

open scoped Classical in
private theorem rectangle_le (hf : F.Free Q) (S T : Finset V) :
    ∑ x ∈ S, (Q.neighborFinset x ∩ T).card ≤ 2 * extremalNumber (S ∪ T).card F := by
  let U := S ∪ T
  let R := Q.induce (U : Set V)
  have hR : F.Free R := fun h => hf (h.trans ⟨Copy.induce Q _⟩)
  have hdeg (x : (U : Set V)) : (Q.neighborFinset x ∩ U).card = R.degree x := by
    have h := (congrArg Finset.card (map_neighborFinset_induce (G := Q) (s := (U : Set V)) x)).symm
    simp only [toFinset_coe, card_map, card_neighborFinset_eq_degree] at h
    dsimp only [R]; convert! h
  calc
    _ ≤ ∑ x ∈ S, (Q.neighborFinset x ∩ U).card :=
      sum_le_sum fun _ _ => card_le_card (inter_subset_inter_left subset_union_right)
    _ ≤ ∑ x ∈ U, (Q.neighborFinset x ∩ U).card := sum_le_sum_of_subset subset_union_left
    _ = ∑ x : (U : Set V), R.degree x := by
      rw [sum_subtype U (p := fun x => x ∈ (U : Set V)) (fun _ => Iff.rfl)]
      exact sum_congr rfl fun x _ => hdeg x
    _ = 2 * R.edgeFinset.card := R.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [R, U] using card_edgeFinset_le_extremalNumber hR)

end Volume

open scoped Classical in
/-- A hereditary power envelope bounds the whole degree volume on an arbitrary set.
The empty set is allowed; for `1 < α` the bound then reads `0 ≤ 0`. -/
theorem incident_volume {W : Type*} {F : SimpleGraph W} {α A : ℝ}
    (hα : 1 ≤ α) (hα₂ : α ≤ 2) (hA : 0 ≤ A)
    (henv : ∀ k : ℕ, 0 < k → (extremalNumber k F : ℝ) ≤ A * (k : ℝ) ^ α)
    {n : ℕ} (Q : SimpleGraph (Fin n)) (hf : F.Free Q) (S : Finset (Fin n)) :
    (↑(∑ v ∈ S, Q.degree v) : ℝ) ≤ 16 * A * n * (S.card : ℝ) ^ (α - 1) := by
  let k := S.card
  by_cases hk : k = 0
  · have he : S = ∅ := card_eq_zero.mp hk
    subst S; simp; positivity
  have hkp : 0 < k := Nat.pos_of_ne_zero hk
  have hkn : k ≤ n := by simpa only [k, Fintype.card_fin] using S.card_le_univ
  let m := n / k + 1
  let idx (v : Fin n) : Fin m := ⟨v.val / k, Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le)⟩
  let T (i : Fin m) := univ.filter fun v : Fin n => idx v = i
  have hT (i : Fin m) : (T i).card ≤ k := by
    let rem (v : T i) : Fin k := ⟨v.1.val % k, Nat.mod_lt _ hkp⟩
    have hinj : Function.Injective rem := by
      intro a b hab
      apply Subtype.ext; apply Fin.ext
      have qa : a.1.val / k = i.val := congrArg Fin.val (mem_filter.mp a.2).2
      have qb : b.1.val / k = i.val := congrArg Fin.val (mem_filter.mp b.2).2
      have hr : a.1.val % k = b.1.val % k := congrArg Fin.val hab
      rw [← Nat.mod_add_div a.1.val k, ← Nat.mod_add_div b.1.val k, qa, qb, hr]
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective rem hinj
  have hblock (i : Fin m) :
      (↑(∑ x ∈ S, (Q.neighborFinset x ∩ T i).card) : ℝ) ≤ 2 * A * (2 * (k : ℝ)) ^ α := by
    have hcard := (card_union_le S (T i)).trans (Nat.add_le_add_left (hT i) k)
    have hu : 0 < (S ∪ T i).card := hkp.trans_le (card_le_card subset_union_left)
    calc
      _ ≤ ((2 * extremalNumber (S ∪ T i).card F : ℕ) : ℝ) := by exact_mod_cast rectangle_le Q hf S (T i)
      _ ≤ 2 * (A * ((S ∪ T i).card : ℝ) ^ α) := by
        push_cast; gcongr; exact henv _ hu
      _ ≤ 2 * A * (2 * (k : ℝ)) ^ α := by
        rw [mul_assoc]; gcongr; exact_mod_cast (show (S ∪ T i).card ≤ 2 * k by omega)
  have hpart (x : Fin n) : Q.degree x = ∑ i, (Q.neighborFinset x ∩ T i).card := by
    simpa only [T, inter_filter, inter_univ, card_neighborFinset_eq_degree] using
      (card_eq_sum_card_fiberwise (s := Q.neighborFinset x) (t := univ) (f := idx)
        (fun _ _ => mem_univ _))
  have hvol : (↑(∑ v ∈ S, Q.degree v) : ℝ) ≤ (m : ℝ) * (2 * A * (2 * (k : ℝ)) ^ α) := by
    simp_rw [hpart]
    rw [sum_comm, Nat.cast_sum]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => hblock i)
  have hmk : (m : ℝ) * k ≤ 2 * n := by
    exact_mod_cast (show m * k ≤ 2 * n by dsimp [m]; nlinarith [Nat.div_mul_le_self n k])
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkp
  have hpow : (k : ℝ) ^ α = k * (k : ℝ) ^ (α - 1) := by
    rw [Real.rpow_sub hkR, Real.rpow_one, mul_div_cancel₀ _ hkR.ne']
  have htwo : (2 : ℝ) ^ α ≤ 4 := by
    convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα₂ using 1; norm_num
  change _ ≤ 16 * A * n * (k : ℝ) ^ (α - 1)
  calc
    _ ≤ _ := hvol
    _ = 2 * A * ((2 : ℝ) ^ α) * ((m : ℝ) * k) * (k : ℝ) ^ (α - 1) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hkR.le, hpow]; ring
    _ ≤ 2 * A * 4 * (2 * n) * (k : ℝ) ^ (α - 1) := by gcongr
    _ = _ := by ring

private def isolate {V : Type*} (Q : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := Q.Adj a b ∧ a ∉ S ∧ b ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => Q.loopless.irrefl a h.1⟩

open scoped Classical in
/-- Isolate the vertices of degree `> B n^(α-1)`, losing at most `η n^α` edges.
`B` is chosen before `n` and before the free host. -/
theorem cheap_trim {W : Type*} {F : SimpleGraph W} {α A η : ℝ}
    (hα : 1 < α) (hα₂ : α ≤ 2) (hA : 0 < A) (hη : 0 < η)
    (henv : ∀ k : ℕ, 0 < k → (extremalNumber k F : ℝ) ≤ A * (k : ℝ) ^ α) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ}, 0 < n → ∀ Q : SimpleGraph (Fin n), F.Free Q →
      ∃ J : SimpleGraph (Fin n), J ≤ Q ∧ (∀ v, (J.degree v : ℝ) ≤ B * (n : ℝ) ^ (α - 1)) ∧
        (Q.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + η * (n : ℝ) ^ α := by
  let ρ := (η / (16 * A)) ^ (α - 1)⁻¹
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρpow : ρ ^ (α - 1) = η / (16 * A) := Real.rpow_inv_rpow (by positivity) (by linarith)
  let B := 2 * A / ρ
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro n hn Q hf
  let p := (n : ℝ) ^ (α - 1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < p := Real.rpow_pos_of_pos hnR _
  have hpow : (n : ℝ) ^ α = n * p := by
    rw [show α = 1 + (α - 1) by ring, Real.rpow_add hnR, Real.rpow_one]
  let S := univ.filter fun v => B * p < (Q.degree v : ℝ)
  let J := isolate Q S
  have hJ : J ≤ Q := fun _ _ h => h.1
  have hS : (S.card : ℝ) ≤ ρ * n := by
    have hsum : (S.card : ℝ) * (B * p) ≤ (↑(∑ v ∈ S, Q.degree v) : ℝ) := by
      rw [Nat.cast_sum]
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum (s := S) fun v hv => (show B * p < (Q.degree v : ℝ) from (mem_filter.mp hv).2).le)
    have hd : (↑(∑ v ∈ S, Q.degree v) : ℝ) ≤ 2 * (Q.edgeFinset.card : ℝ) := by
      exact_mod_cast (sum_le_sum_of_subset (f := fun v => Q.degree v) (subset_univ S)).trans_eq
        Q.sum_degrees_eq_twice_card_edges
    have he : (Q.edgeFinset.card : ℝ) ≤ A * (n : ℝ) ^ α := by
      apply le_trans _ (henv n hn)
      exact_mod_cast (by simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hf :
        Q.edgeFinset.card ≤ extremalNumber n F)
    apply le_of_mul_le_mul_right (a := B * p) _ (mul_pos hB hp)
    calc
      _ ≤ 2 * (A * (n : ℝ) ^ α) := (hsum.trans hd).trans (by gcongr)
      _ = _ := by rw [hpow]; dsimp only [B]; field_simp
  have hinc := incident_volume hα.le hα₂ hA.le henv Q hf S
  have hcost : (↑(∑ v ∈ S, Q.degree v) : ℝ) ≤ η * (n : ℝ) ^ α := by
    calc
      _ ≤ _ := hinc
      _ ≤ 16 * A * n * (ρ * n) ^ (α - 1) := by gcongr
      _ = _ := by
        rw [Real.mul_rpow hρ.le hnR.le, hρpow, hpow]
        change 16 * A * n * (η / (16 * A) * p) = _
        field_simp
  refine ⟨J, hJ, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · have dz : J.degree v = 0 := (J.degree_eq_zero_iff_notMem_support _).mpr
        (fun ⟨_, h⟩ => h.2.1 hv)
      rw [dz, Nat.cast_zero]; exact (mul_pos hB hp).le
    · have hv' : ¬ B * p < (Q.degree v : ℝ) := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (Nat.cast_le.mpr (degree_le_of_le hJ)).trans (le_of_not_gt hv')
  · have he := edge_cost Q J S (fun {a b} hab h => by
        by_cases ha : a ∈ S
        · exact Or.inl ha
        · exact Or.inr (by by_contra hb; exact h ⟨hab, ha, hb⟩))
    exact (show (Q.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + ↑(∑ v ∈ S, Q.degree v) by
      exact_mod_cast he).trans (by gcongr)

end Erdos713.Fan.Trim

