import Submission.Proof.Work12.PadModel
import Submission.Proof.Work.SignedCoords

/-! # Completing the ambient form for reverse padding

Embed the radical block diagonally in one positive and one negative copy of itself.
Fill the remaining positive and negative slots by `sigNeg Q - P` and `sigPos Q - P`
axes, respectively. The adjoint of the embedding is onto the *whole* dual.
-/

noncomputable section
namespace Erdos1083.Pad12
open PolarClaims5 QuadraticMap
open Module (finrank)

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Data about the ambient completion, before making choices for individual carriers. -/
structure Frame (P B : ℕ) (Q : QuadraticForm ℝ V) where
  W : Type
  [add : AddCommGroup W]
  [module : Module ℝ W]
  [fd : FiniteDimensional ℝ W]
  Q' : QuadraticForm ℝ W
  dim : finrank ℝ W = 2 * B + 2
  pos : sigPos Q' = B + 1
  neg : sigNeg Q' = B + 1
  j : V →ₗ[ℝ] W
  inj : Function.Injective j
  form : ∀ v w, associated Q' (j v) (j w) = associated Q v w
  pi : W →ₗ[ℝ] Dual V
  pair : ∀ z v, associated Q' z (j v) = pi z v
  surj : Function.Surjective pi
  axes : P < sigNeg Q → ∃ a : W, pi a = 0 ∧ associated Q' a a = 1 ∧
    (P < sigPos Q → ∃ b : W, pi b = 0 ∧ associated Q' b b = -1 ∧ associated Q' a b = 0)

attribute [instance] Frame.add Frame.module Frame.fd

section Difference
variable (ι κ : Type) [Fintype ι] [Fintype κ]

private abbrev Plane := (ι → ℝ) × (κ → ℝ)

private def difference : LinearMap.BilinForm ℝ (Plane ι κ) :=
  let f := LinearMap.fst ℝ (ι → ℝ) (κ → ℝ)
  let g := LinearMap.snd ℝ (ι → ℝ) (κ → ℝ)
  (dotProductBilin ℝ ℝ).compl₁₂ f f - (dotProductBilin ℝ ℝ).compl₁₂ g g

variable {ι κ}

private theorem difference_apply (v w : Plane ι κ) :
    difference ι κ v w = dotProduct v.1 w.1 - dotProduct v.2 w.2 := rfl

private theorem associated_difference :
    associated (difference ι κ).toQuadraticMap = difference ι κ :=
  associated_left_inverse ℝ fun x y => by
    rw [difference_apply, difference_apply, dotProduct_comm x.1 y.1, dotProduct_comm x.2 y.2]

private theorem dot_self_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < dotProduct x x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm <| mt dotProduct_self_eq_zero.mp hx)

private theorem signature_difference :
    sigPos (difference ι κ).toQuadraticMap = Fintype.card ι ∧
    sigNeg (difference ι κ).toQuadraticMap = Fintype.card κ := by
  let Q' := (difference ι κ).toQuadraticMap
  let i := LinearMap.inl ℝ (ι → ℝ) (κ → ℝ)
  let k := LinearMap.inr ℝ (ι → ℝ) (κ → ℝ)
  have hp : finrank ℝ i.range ≤ sigPos Q' := by
    apply le_sigPos_of_posDef
    rintro ⟨_, x, rfl⟩ hx
    have hx' : x ≠ 0 := fun h => hx (Subtype.ext (by simp [h]))
    change 0 < dotProduct x x - dotProduct (0 : κ → ℝ) 0
    simpa using dot_self_pos hx'
  have hn : finrank ℝ k.range ≤ sigNeg Q' := by
    apply le_sigNeg_of_negDef
    rintro ⟨_, x, rfl⟩ hx
    have hx' : x ≠ 0 := fun h => hx (Subtype.ext (by simp [h]))
    change 0 < -(dotProduct (0 : ι → ℝ) 0 - dotProduct x x)
    simpa using dot_self_pos hx'
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q')
  rw [LinearMap.finrank_range_of_inj (show Function.Injective i from LinearMap.inl_injective),
    Module.finrank_fintype_fun_eq_card] at hp
  rw [LinearMap.finrank_range_of_inj (show Function.Injective k from LinearMap.inr_injective),
    Module.finrank_fintype_fun_eq_card] at hn
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  change sigPos Q' = _ ∧ sigNeg Q' = _
  omega

end Difference

private abbrev Slots (p r a : ℕ) := Fin p ⊕ Fin r ⊕ Fin a

/-- Put the active and radical coordinates in their slots, leaving the extra axes empty. -/
private def pack {p r a : ℕ} (x : SignedCoords.Coord p) (z : SignedCoords.Coord r) :
    Slots p r a → ℝ := Sum.elim x (Sum.elim z 0)

private theorem dot_pack {p r a : ℕ} (x y : SignedCoords.Coord p) (z w : SignedCoords.Coord r) :
    dotProduct (pack (a := a) x z) (pack y w) = dotProduct x y + dotProduct z w := by
  simp [dotProduct, Fintype.sum_sum_type, pack]

private def doubleBlock (p n r a b : ℕ) :
    SignedCoords.Model p n r →ₗ[ℝ] Plane (Slots p r a) (Slots n r b) where
  toFun t := (pack t.1 t.2.2, pack t.2.1 t.2.2)
  map_add' x y := by
    apply Prod.ext <;> funext i <;> rcases i with i | i | i <;> simp [pack]
  map_smul' c x := by
    apply Prod.ext <;> funext i <;> rcases i with i | i | i <;> simp [pack]

private theorem doubleBlock_injective (p n r a b : ℕ) :
    Function.Injective (doubleBlock p n r a b) := by
  intro x y h
  apply Prod.ext
  · exact funext fun i => congrArg (fun t : Plane (Slots p r a) (Slots n r b) => t.1 (.inl i)) h
  apply Prod.ext
  · exact funext fun i => congrArg (fun t : Plane (Slots p r a) (Slots n r b) => t.2 (.inl i)) h
  · exact funext fun i => congrArg (fun t : Plane (Slots p r a) (Slots n r b) => t.1 (.inr (.inl i))) h

/-- The common signed completion. The embedding remembers even vectors in the radical. -/
theorem exists_frame {P B : ℕ} (Q : QuadraticForm ℝ V) (hd : finrank ℝ V = P + B + 1)
    (hp : P ≤ sigPos Q) (hn : P ≤ sigNeg Q) : Nonempty (Frame P B Q) := by
  let p := sigPos Q
  let n := sigNeg Q
  let r := finrank ℝ Q.radical
  let ι := Slots p r (n-P)
  let κ := Slots n r (p-P)
  let W := Plane ι κ
  let D := difference ι κ
  let F := D.toQuadraticMap
  let j : V →ₗ[ℝ] W := (doubleBlock p n r (n-P) (p-P)).comp (SignedCoords.coordinates Q).toLinearMap
  let π : W →ₗ[ℝ] Dual V := j.dualMap.comp D
  have hsum : p + n + r = P + B + 1 := (QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)).trans hd
  change P ≤ p at hp
  change P ≤ n at hn
  have hι : Fintype.card ι = B + 1 := by simp only [ι, Slots, Fintype.card_sum, Fintype.card_fin]; omega
  have hκ : Fintype.card κ = B + 1 := by simp only [κ, Slots, Fintype.card_sum, Fintype.card_fin]; omega
  have hD : associated F = D := associated_difference
  have hsig := signature_difference (ι := ι) (κ := κ)
  have hdim : finrank ℝ W = 2 * B + 2 := by
    change finrank ℝ ((ι → ℝ) × (κ → ℝ)) = _
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, hι, hκ]; omega
  have hij : Function.Injective j := (doubleBlock_injective ..).comp (SignedCoords.coordinates Q).injective
  have hpolar : Function.Surjective D := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp
    apply LinearMap.ker_eq_bot.mp
    rw [← hD, ← radical_eq_ker_associated, ← Submodule.finrank_eq_zero]
    have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := F)
    change sigPos F + sigNeg F + finrank ℝ F.radical = finrank ℝ W at ht
    rw [hsig.1, hsig.2, hι, hκ, hdim] at ht
    omega
  refine ⟨{ W := W, Q' := F, j := j, pi := π, dim := hdim, pos := hsig.1.trans hι,
            neg := hsig.2.trans hκ, inj := hij, surj := (LinearMap.dualMap_surjective_iff.mpr hij).comp hpolar,
            form := ?_, pair := ?_, axes := ?_ }⟩
  · intro v w
    rw [hD, SignedCoords.associated_coordinates]
    change dotProduct (pack (a := n-P) _ _) (pack _ _) - dotProduct (pack (a := p-P) _ _) (pack _ _) = _
    rw [dot_pack, dot_pack, add_sub_add_right_eq_sub]; rfl
  · intro z v
    rw [hD]; rfl
  · intro hpos
    let i : ι := .inr (.inr ⟨0, by omega⟩)
    let a : W := (Pi.single i 1, 0)
    have haz (v : V) : D a (j v) = 0 := by
      change dotProduct (Pi.single i 1) (pack _ _) - dotProduct (0 : κ → ℝ) (pack _ _) = 0
      simp [i, pack]
    refine ⟨a, LinearMap.ext haz, ?_, ?_⟩
    · rw [hD]
      change dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1) - dotProduct (0 : κ → ℝ) 0 = 1
      simp
    · intro hneg
      let l : κ := .inr (.inr ⟨0, by omega⟩)
      let b : W := (0, Pi.single l 1)
      have hbz (v : V) : D b (j v) = 0 := by
        change dotProduct (0 : ι → ℝ) (pack _ _) - dotProduct (Pi.single l 1) (pack _ _) = 0
        simp [l, pack]
      refine ⟨b, LinearMap.ext hbz, ?_, ?_⟩
      · rw [hD]
        change dotProduct (0 : ι → ℝ) 0 - dotProduct (Pi.single l (1 : ℝ)) (Pi.single l 1) = -1
        simp
      · rw [hD]
        change dotProduct (Pi.single i (1 : ℝ)) 0 - dotProduct 0 (Pi.single l (1 : ℝ)) = 0
        simp

omit [FiniteDimensional ℝ V]
variable {P B : ℕ} {Q : QuadraticForm ℝ V}

private theorem Frame.pi_j (A : Frame P B Q) (v : V) : A.pi (A.j v) = associated Q v :=
  LinearMap.ext fun w => (A.pair _ _).symm.trans (A.form v w)

/-- A marked null site in the fiber, together with a kernel direction it detects. -/
private def FiberSite (A : Frame P B Q) (U : Space (Dual V)) : Prop :=
  ∃ x k : A.W, A.pi x ∈ U ∧ A.pi k = 0 ∧ associated A.Q' x x = 0 ∧ associated A.Q' x k ≠ 0

/-- One positive kernel axis and one orthogonal negative point of the fiber suffice. -/
private theorem Frame.site_of_axes (A : Frame P B Q) {U : Space (Dual V)} {a y : A.W}
    (ha : A.pi a = 0) (hy : A.pi y ∈ U) (haa : associated A.Q' a a = 1)
    (hay : associated A.Q' a y = 0) (hyy : associated A.Q' y y < 0) : FiberSite A U := by
  let D := associated A.Q'
  let c := Real.sqrt (-D y y)
  have hc : 0 < c := Real.sqrt_pos_of_pos (neg_pos.mpr hyy)
  have hc2 : c^2 = -D y y := Real.sq_sqrt (neg_nonneg.mpr hyy.le)
  have hya : D y a = 0 := (associated_isSymm ℝ A.Q' y a).trans hay
  change D a a = 1 at haa
  change D a y = 0 at hay
  refine ⟨c • a + y, a, by simpa only [map_add, map_smul, ha, smul_zero, zero_add] using hy, ha, ?_, ?_⟩
  · change D (c • a + y) (c • a + y) = 0
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, haa, hay, hya]
    nlinarith only [hc2]
  · change D (c • a + y) a ≠ 0
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, haa, hya,
      mul_one, add_zero] using hc.ne'

/-- At the Witt boundary the radical itself gives the kernel direction. The ray through it
and a lift of a nonvanishing covector gives a *null* point still pairing nontrivially. -/
private theorem Frame.site_of_transverse (A : Frame P B Q) {U : Space (Dual V)}
    (hU : ¬ U ≤ Q.radical.dualAnnihilator) : FiberSite A U := by
  obtain ⟨u, hu, hu'⟩ := Set.not_subset.mp hU
  change u ∉ Q.radical.dualAnnihilator at hu'
  rw [Submodule.mem_dualAnnihilator] at hu'
  push Not at hu'
  obtain ⟨v, hv, huv⟩ := hu'
  obtain ⟨y, hy⟩ := A.surj u
  let D := associated A.Q'
  let k := A.j v
  have hk : A.pi k = 0 := by
    rw [radical_eq_ker_associated, LinearMap.mem_ker] at hv
    exact (A.pi_j v).trans hv
  have hkk : D k k = 0 := (A.pair k v).trans (by rw [hk]; rfl)
  have hky : D k y ≠ 0 := by
    change associated A.Q' (A.j v) y ≠ 0
    rw [associated_isSymm ℝ A.Q', A.pair, hy]
    exact huv
  let x := QuadricCore.ray D k y
  refine ⟨x, k, ?_, hk, QuadricCore.ray_null ⟨associated_isSymm ℝ A.Q'⟩ hkk y, ?_⟩
  · change A.pi (D y y • k - (2 * D k y) • y) ∈ U
    rw [map_sub, map_smul, map_smul, hk, hy, smul_zero, zero_sub]
    exact U.neg_mem (U.smul_mem _ hu)
  · change associated A.Q' (QuadricCore.ray D k y) k ≠ 0
    rw [associated_isSymm ℝ A.Q']
    change D k (QuadricCore.ray D k y) ≠ 0
    rw [QuadricCore.ray_pair hkk]
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero _ hky))

/-- In either mode every listed fiber has a marked null site. No rank or size condition
on `U` is needed here. -/
theorem Frame.fiber_site (A : Frame P B Q) (m : Mode) (hPB : P ≤ B)
    {X : Finset (Space (Dual V))} (hA : Admissible m P B Q X) (U : Space (Dual V)) (hU : U ∈ X) :
    ∃ x k : A.W, A.pi x ∈ U ∧ A.pi k = 0 ∧ associated A.Q' x x = 0 ∧ associated A.Q' x k ≠ 0 := by
  cases m with
  | witt =>
    rcases hA.2 with hs | htrans
    · obtain ⟨a, ha, haa, hh⟩ := A.axes (lt_min_iff.mp hs).2
      obtain ⟨b, hb, hbb, hab⟩ := hh (lt_min_iff.mp hs).1
      exact A.site_of_axes ha (hb ▸ U.zero_mem) haa hab (hbb.trans_lt (by norm_num))
    · exact A.site_of_transverse (htrans U hU)
  | neg =>
    obtain ⟨a, ha, haa, -⟩ := A.axes (by rw [hA.2.1]; omega)
    obtain ⟨v, hv, hvU⟩ := hA.2.2 U hU
    apply A.site_of_axes ha ((A.pi_j v) ▸ hvU) haa
    · rw [A.pair, ha]; rfl
    · rw [A.form, associated_eq_self_apply]; exact hv

end Erdos1083.Pad12
