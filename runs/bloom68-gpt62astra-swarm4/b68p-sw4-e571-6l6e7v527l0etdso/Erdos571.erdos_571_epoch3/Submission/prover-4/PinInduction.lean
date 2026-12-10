import Submission.PinCore
import Submission.lower_Rooted

/-!
# Rational exponent induction for two-pin augmentations

`claim_of_pin` combines the upper operation, a rooted successor inside the full
augmentation, and a base pattern with the clean-power lower bound. The induction
on denominators keeps one pattern giving upper bounds at *every* positive height,
so the height can be chosen after invoking the lower bound.
-/

namespace Erdos571

open PinCore LowerTemplate SimpleGraph Filter Asymptotics

variable (hu : PinEstimate)
  (step : ∀ {r a b : ℕ} (I : Pattern r a b) (s : ℕ), 0 < b →
    ∃ J : Pattern (r+2) (a+s*b) ((s+1)*b+a), ∀ h, 0 < h → J.T.power h ⊑ full I s h)
  (base : ∃ I : Pattern 1 2 2, ∀ h, 0 < h → Upper (I.T.power h) 0)

/-- The exponent, its internal-vertex/edge ratio, and height-uniform availability
of the upper estimate are all carried by the same pattern. -/
private def Good (β : ℝ) : Prop :=
  ∃ r a b : ℕ, ∃ I : Pattern r a b, 0 < a ∧ a ≤ b ∧ 1 - (a : ℝ) / b = β ∧
    ∀ h, 0 < h → Upper (I.T.power h) β

include hu step in
private theorem good_next {β : ℝ} (g : Good β) (s : ℕ) : Good (1 / (s + 2 - β)) := by
  obtain ⟨r, a, b, I, ha, hab, rfl, hupper⟩ := g
  have hb := ha.trans_le hab
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlo : 0 ≤ 1 - (a : ℝ) / b := sub_nonneg.mpr ((div_le_one hb').mpr (by exact_mod_cast hab))
  have hhi : 1 - (a : ℝ) / b < 1 := sub_lt_self _ (div_pos (by exact_mod_cast ha) hb')
  obtain ⟨J, hJ⟩ := step I s hb
  have hlt : a + s*b < (s+1)*b+a := by rw [Nat.add_mul, Nat.one_mul]; omega
  refine ⟨_, _, _, J, Nat.add_pos_left ha _, hlt.le, ?_, fun h hh ↦ ?_⟩
  · push_cast
    have he : (s : ℝ) + 2 - (1 - (a : ℝ) / b) = ((s+1)*b+a : ℝ) / b := by
      field_simp; ring
    rw [he, one_div_div]
    field_simp; ring
  · obtain ⟨C, hC, hbound⟩ := hu I s h hh _ hlo hhi (hupper h hh)
    exact ⟨C, hC, fun n ↦ (Nat.cast_le.mpr (hJ h hh).extremalNumber_le).trans (hbound n)⟩

/-- Choose `s+1 = (q-1)/p = ceil(q/p)-1`. Complement the remainder of `q-1`
inside `[0,p-1]` to obtain the new numerator `t`. In particular, when `p ∣ q`
the predecessor is zero. -/
private theorem predecessor {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    ∃ s t : ℕ, t < p ∧ (1 : ℝ) / (s + 2 - (t : ℝ) / p) = (p : ℝ) / q := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos (by omega : p ≤ q-1) hp).ne'
  let t := p - 1 - (q-1) % p
  have hr := Nat.mod_lt (q-1) hp
  have hd := Nat.div_add_mod (q-1) p
  rw [hs, Nat.mul_succ] at hd
  have hrel : (s+2)*p = q+t := by
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_two]; dsimp [t]; omega
  refine ⟨s, t, by dsimp [t]; omega, ?_⟩
  have he : (s : ℝ) + 2 - (t : ℝ) / p = (q : ℝ) / p := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (by exact_mod_cast hp.ne' : (p : ℝ) ≠ 0)]
    exact_mod_cast hrel
  rw [he, one_div_div]

include hu step base in
private theorem good_fraction (q p : ℕ) (hpq : p < q) : Good ((p : ℝ) / q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    rcases p.eq_zero_or_pos with rfl | hp
    · obtain ⟨I, hI⟩ := base
      rw [Nat.cast_zero, zero_div]
      exact ⟨1, 2, 2, I, by decide, by decide, by norm_num, hI⟩
    · obtain ⟨s, t, ht, he⟩ := predecessor hp hpq
      rw [← he]
      exact good_next hu step (ih p hpq t ht) s

include hu step base in
private theorem good_rat (x : ℚ) (hx : 0 ≤ x) (hx' : x < 1) : Good (x : ℝ) := by
  have hnum : (x.num.toNat : ℝ) = (x.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have he : (x.num.toNat : ℝ) / x.den = (x : ℝ) := by rw [hnum, Rat.cast_def]
  have hlt : (x.num.toNat : ℝ) / x.den < 1 := he ▸ (by exact_mod_cast hx')
  rw [← he]
  exact good_fraction hu step base _ _ (by exact_mod_cast (div_lt_one (Nat.cast_pos.mpr x.pos)).mp hlt)

/-- At height three the base root has at least three neighbors: connectivity
supplies one neighbor at height one, and it is copied on each of the three tags. -/
private theorem base_degree (I : Pattern 1 2 2) : 3 ≤ (I.T.power 3).degree (.inl 0) := by
  let : Nontrivial (Node 1 2 1) := ⟨⟨.inl 0, .inr (0, 0), Sum.inl_ne_inr⟩⟩
  obtain ⟨z | ⟨i, w⟩, hz⟩ := (I.connected 1 (by decide)).preconnected.exists_adj_of_nontrivial (.inl 0)
  · exact (hz.ne (congrArg Sum.inl (Subsingleton.elim _ _))).elim
  · have hj (j : Fin 3) : (I.T.power 3).Adj (.inl 0) (.inr (j, w)) := by
      let e : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ j, Function.injective_of_subsingleton _⟩
      exact (I.T.reindexCopy e).toHom.map_adj hz
    let f (j : Fin 3) : (I.T.power 3).neighborSet (.inl 0) := ⟨_, hj j⟩
    have hf : Function.Injective f := fun _ _ he ↦ congrArg Prod.fst (Sum.inr.inj (Subtype.mk.inj he))
    simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using Fintype.card_le_of_injective f hf

/-- Cycles give the matching linear lower bound for the base: maximum degree
two prevents any copy of the height-three power. -/
private theorem base_lower (I : Pattern 1 2 2) : (fun n : ℕ ↦ (n : ℝ)) =O[atTop]
    (fun n : ℕ ↦ (extremalNumber n (I.T.power 3) : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hf : (I.T.power 3).Free (cycleGraph (m+3)) := by
    rintro ⟨f⟩
    have he := (base_degree I).trans (f.degree_le (.inl 0))
    simp only [cycleGraph_degree_three_le] at he
    omega
  have he := (cycleGraph (m+3)).sum_degrees_eq_twice_card_edges
  have hl := card_edgeFinset_le_extremalNumber hf
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] at he
  simp only [Fintype.card_fin] at hl
  simpa only [Real.norm_natCast, one_mul] using
    (Nat.cast_le (α := ℝ)).mpr (show m+3 ≤ extremalNumber (m+3) (I.T.power 3) by omega)

private def Realizes (α : ℝ) : Prop :=
  ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧ IsTheta atTop
    (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ α)

/-- Choose a numbering by `Fin` only after choosing the power, preserving its
bicoloring and both extremal estimates under the same graph isomorphism. -/
private theorem finish {r a b h : ℕ} (I : Pattern r a b) {β : ℝ}
    (hU : Upper (I.T.power h) β)
    (hL : (fun n : ℕ ↦ (n : ℝ) ^ (1+β)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n (I.T.power h) : ℝ))) : Realizes (1+β) := by
  let H := I.T.power h
  let e := Fintype.equivFin (Node r a h)
  have hcolor : H.IsBipartite := I.T.isBipartite_power h (fun v ↦ finTwoEquiv.symm (I.color v))
    (fun t ↦ finTwoEquiv.symm.injective.ne (by rw [I.left_false, I.right_true]; decide))
  refine ⟨_, H.map e, hcolor.map e.toEmbedding, ?_⟩
  have hr (n : ℕ) : extremalNumber n (H.map e) = extremalNumber n H :=
    extremalNumber_congr rfl (Iso.map e H).symm
  simp_rw [hr]
  refine ⟨isBigO_iff.mpr ?_, hL⟩
  obtain ⟨C, _, hC⟩ := hU
  refine ⟨C, Eventually.of_forall fun n ↦ ?_⟩
  simpa only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hC n

include hu step base in
/-- Conditional assembly of the full rational-exponent assertion, including the
linear endpoint. The only hypotheses are the two-pin upper estimate, the rooted
successor embedding, and the base upper estimate. -/
theorem claim_of_pin :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα h₂
  change Realizes (α : ℝ)
  rcases eq_or_lt_of_le hα with rfl | h₁
  · obtain ⟨I, hI⟩ := base
    simpa only [Rat.cast_one, add_zero] using
      finish I (hI 3 (by decide)) (by simpa only [add_zero, Real.rpow_one] using base_lower I)
  · let β := α - 1
    have hβ : 0 < β := sub_pos.mpr h₁
    have hβ₁ : β < 1 := by dsimp [β]; linarith
    obtain ⟨r, a, b, I, ha, hab, he, hI⟩ := good_rat hu step base β hβ.le hβ₁
    have hlt : a < b := by
      have hb : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
      have hratio : (a : ℝ) / b < 1 := by linarith [Rat.cast_pos (K := ℝ) |>.mpr hβ]
      exact_mod_cast (div_lt_one hb).mp hratio
    obtain ⟨B, hB⟩ := clean_power_lower I.T ha hlt
    have hαβ : (α : ℝ) = 1 + (β : ℝ) := by dsimp [β]; push_cast; ring
    have he' : 2 - (a : ℝ) / b = 1 + (β : ℝ) := by linarith
    rw [hαβ]
    apply finish I (hI (B+1) (Nat.succ_pos B))
    simpa only [he'] using hB _ (Nat.lt_succ_self B)

end Erdos571
