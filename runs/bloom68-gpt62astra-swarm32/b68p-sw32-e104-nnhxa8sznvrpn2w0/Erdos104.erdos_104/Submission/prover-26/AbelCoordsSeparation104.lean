import Submission.AbelCoords104
import Submission.CurveSeparation104

/-! # Extracting three unary differential coefficients

Optional companion joining `AbelCoords104` to `CurveSeparation104` (f-211). No
`Differential` instances on fields are exported. The only differential condition on
the input surface is flatness of the logarithmic derivative of the ratio of its two
nonzero coordinate velocities.
-/

namespace AbelCoords104

open IntermediateField Polynomial Erdos104.CurveSeparation

noncomputable section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The constants of *one* of the derivations, as an intermediate field. -/
def constants (D : Derivation k F F) : IntermediateField k F where
  carrier := {x | D x = 0}
  add_mem' := by intro a b ha hb; change D (a+b) = 0; rw [map_add, ha, hb, add_zero]
  mul_mem' := by intro a b ha hb; change D (a*b) = 0; rw [D.leibniz, ha, hb]; simp
  algebraMap_mem' := D.map_algebraMap
  inv_mem' := by intro x hx; change D x⁻¹ = 0; rw [D.leibniz_inv, hx, smul_zero]

@[instance_reducible] private def stableDifferential {A : Type*} [Field A] [Algebra A F] (D : Derivation k F F)
    (K : IntermediateField A F) (hK : ∀ x ∈ K, D x ∈ K) : Differential K where
  deriv := {
    toFun := fun x ↦ ⟨D x, hK x x.2⟩
    map_add' := fun _ _ ↦ Subtype.ext (D.map_add ..)
    map_smul' := fun n x ↦ Subtype.ext ((D.restrictScalars ℤ).map_smul n (x : F))
    map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
    leibniz' := fun _ _ ↦ Subtype.ext (D.leibniz ..) }

namespace Coords

variable [CharZero k] {u v z : F} (c : Coords k u v)

/-- The scaled eigenfunction in the first unary field, for the *actual* surface-field
derivations. Apply f-211 to `ker B ⊂ (ker B)(v) ⊂ F`. -/
theorem scaled_eigen (h : IsTranscendenceBasis k ![u,v]) {r : F} (hr : r ≠ 0)
    (hflat : c.B (c.M r / r) = 0) : ∃ (n : ℕ) (a : F), 0 < n ∧ a ≠ 0 ∧
      c.B a = 0 ∧ c.M a = (n : F) * (c.M r / r) * a := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let A := constants c.B
  let T := A⟮v⟯
  let t : T := AdjoinSimple.gen A v
  let b : A := ⟨c.M r / r, hflat⟩
  have hA (a : F) (ha : a ∈ A) : c.M a ∈ A := by
    change c.B (c.M a) = 0
    rw [← c.comm h, show c.B a = 0 from ha, map_zero]
  have hT (a : F) (ha : a ∈ T) : c.M a ∈ T := by
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha => obtain rfl : a = v := ha; rw [c.M_b]; exact T.zero_mem
    | algebraMap a => exact T.algebraMap_mem (⟨c.M a, hA a a.2⟩ : A)
    | add a b _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
    | inv a ha hda => rw [c.M.leibniz_inv, smul_eq_mul]; exact T.mul_mem (T.neg_mem (pow_mem (T.inv_mem ha) 2)) hda
    | mul a b ha hb hda hdb => rw [c.M.leibniz, smul_eq_mul, smul_eq_mul]; exact T.add_mem (T.mul_mem ha hdb) (T.mul_mem hb hda)
  let : Differential A := stableDifferential c.M A hA
  let : Differential T := stableDifferential c.M T hT
  let : Differential F := ⟨c.M.restrictScalars ℤ⟩
  have : DifferentialAlgebra A T := ⟨fun _ ↦ Subtype.ext rfl⟩
  have : DifferentialAlgebra T F := ⟨fun _ ↦ rfl⟩
  have hu : u ∈ T := T.algebraMap_mem (⟨u, c.B_m⟩ : A)
  have : IsScalarTower k T F := .of_algebraMap_eq fun _ ↦ rfl
  have halg : Algebra.IsAlgebraic T F := (h.isAlgebraic_iff (S := T)).2 fun i ↦ by
    fin_cases i
    · exact isAlgebraic_algebraMap (⟨u, hu⟩ : T)
    · exact isAlgebraic_algebraMap t
  have htr : Transcendental A t := by
    intro ht
    have hv : IsAlgebraic A v := IntermediateField.isAlgebraic_iff.mp ht
    have H := vanishes_of_isSeparable c.B (K := A) (fun a ↦ a.2) (minpoly.irreducible hv.isIntegral).separable
    simp at H
  have htop : A⟮t⟯ = ⊤ := by
    apply lift_injective T
    rw [lift_adjoin_simple, lift_top]; rfl
  obtain ⟨a, ha, hd⟩ := scaled_eigen_descends (A := A) (M := T) (L := F) (t := t) (r := r) (b := b)
    htr (Subtype.ext c.M_b) htop (halg.1 r).isIntegral hr (by change c.M r = c.M r / r * r; field_simp)
  refine ⟨_, a, minpoly.natDegree_pos (halg.1 r).isIntegral, by exact_mod_cast ha, a.2, ?_⟩
  have he := congrArg (algebraMap A F) hd
  rw [map_mul, map_mul, map_natCast] at he
  exact he

/-- Separation in a closed ambient field. Both coefficients have genuinely unary
algebraicity, not just vanishing cross derivatives. -/
theorem separate_ratio [IsAlgClosed F] (h : IsTranscendenceBasis k ![u,v]) {r : F} (hr : r ≠ 0)
    (hflat : c.B (c.M r / r) = 0) : ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧
    IsAlgebraic k⟮u⟯ a ∧ IsAlgebraic k⟮v⟯ b ∧ r = a / b := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨n, a, hn, ha, hYa, hXa⟩ := c.scaled_eigen h hr hflat
  obtain ⟨a, b, ha, hb, hYa, hXb, e⟩ := split_ratio_of_scaled_eigen c.M c.B hr ha hn hYa hXa
  exact ⟨a, b, ha, hb, (unary_iff h (h.1.transcendental 0)
    (by intro he; simpa using Derivation.congr_fun he v) c.B_m).2 hYa,
    (unary_iff h (h.1.transcendental 1) (by intro he; simpa using Derivation.congr_fun he u) c.M_b).2 hXb, e⟩

end Coords

open scoped Algebra in
/-- Unary algebraicity of an element already downstairs can also be *reflected* along
a field embedding. The two polynomial coefficient subalgebras are isomorphic. -/
theorem unary_algebraMap_iff (L : Type*) [Field L] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] {x y : F} :
    IsAlgebraic k⟮algebraMap F L x⟯ (algebraMap F L y) ↔ IsAlgebraic k⟮x⟯ y := by
  let j := algebraMap F L
  have : Algebra.IsIntegral k[x] k[j x] := Algebra.isIntegral_of_surjective
    (Algebra.RingHom.adjoinAlgebraMap_surjective (A := k) (C := L) x)
  have : FaithfulSMul k[x] k[j x] := (faithfulSMul_iff_algebraMap_injective ..).2
    (fun a b hab ↦ Subtype.ext (j.injective (congrArg Subtype.val hab)))
  rw [IntermediateField.isAlgebraic_adjoin_iff, IntermediateField.isAlgebraic_adjoin_iff,
    ← Algebra.IsIntegral.isAlgebraic_iff k[x] k[j x]]
  exact isAlgebraic_algebraMap_iff (algebraMap F L).injective

namespace Coords

variable [CharZero k] {u v z : F} (c : Coords k u v)

/-- f-211's root extraction requires no closure assumption on the input surface field:
it produces two unary coefficients in a **finite** extension inside its algebraic closure. -/
theorem separate_ratio_finite (h : IsTranscendenceBasis k ![u,v]) {r : F} (hr : r ≠ 0)
    (hflat : c.B (c.M r / r) = 0) :
    ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ ∃ a b : L,
      a ≠ 0 ∧ b ≠ 0 ∧ IsAlgebraic k⟮algebraMap F L u⟯ a ∧
      IsAlgebraic k⟮algebraMap F L v⟯ b ∧ algebraMap F L r = a / b := by
  let E := AlgebraicClosure F
  let j := algebraMap F E
  let C := c.baseChange E
  have hE := pair_basis_algebraMap E h
  have hf : C.B (C.M (j r) / j r) = 0 := by
    rw [show C.M (j r) = j (c.M r) from c.baseChange_M_apply E r, ← map_div₀,
      show C.B (j (c.M r / r)) = j (c.B (c.M r / r)) from c.baseChange_B_apply E _, hflat, map_zero]
  obtain ⟨a, b, ha, hb, hUa, hVb, eq⟩ := C.separate_ratio hE ((map_ne_zero j).2 hr) hf
  let L := F⟮a,b⟯
  let a' : L := AdjoinPair.gen₁ ..
  let b' : L := AdjoinPair.gen₂ ..
  have : IsScalarTower k L E := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨L, finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral a)
    (Algebra.IsIntegral.isIntegral b), a', b', fun he ↦ ha (congrArg Subtype.val he),
    fun he ↦ hb (congrArg Subtype.val he), (unary_algebraMap_iff E).1 ?_, (unary_algebraMap_iff E).1 ?_,
    Subtype.ext eq⟩
  · exact hUa
  · exact hVb

/-- Convert a factored ratio into all three unary differentials. The identity is
intrinsic: it holds upon applying *every* `k`-derivation. -/
theorem form_of_ratio (h : IsTranscendenceBasis k ![u,v]) (hX : c.M z ≠ 0) (hY : c.B z ≠ 0)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hUa : IsAlgebraic k⟮u⟯ a) (hVb : IsAlgebraic k⟮v⟯ b)
    (he : c.M z / c.B z = a / b) : ∃ g : F, g ≠ 0 ∧ IsAlgebraic k⟮z⟯ g ∧
      ∀ D : Derivation k F F, a * D u + b * D v = g * D z := by
  let g := a / c.M z
  have hgX : g * c.M z = a := div_mul_cancel₀ _ hX
  have hgY : g * c.B z = b := by
    dsimp [g]; field_simp [hX, hY, hb] at he ⊢; linear_combination -he
  have hz : Transcendental k z := fun ht ↦ hX (vanishes_of_isSeparable c.M c.M.map_algebraMap
    (minpoly.irreducible ht.isIntegral).separable)
  let T := c.B z • c.M - c.M z • c.B
  have ht : T ≠ 0 := fun h0 ↦ hY (by simpa [T] using Derivation.congr_fun h0 u)
  have htz : T z = 0 := by simp [T, mul_comm]
  refine ⟨g, div_ne_zero ha hX, (unary_iff h hz ht htz).2 ?_, fun D ↦ ?_⟩
  · exact last_slot c.M c.B (c.comm h z).symm hgX hgY (vanishes_unary c.B c.B_m hUa)
      (vanishes_unary c.M c.M_b hVb)
  · rw [c.eval_eq h D z, ← hgX, ← hgY]; ring

/-- End-to-end finite-extension field bridge. From the differential flatness identity,
extract nonzero weights on each of `u,v,z`, algebraic over their respective unary
coordinate fields, with the Abel differential identity for every derivation upstairs. -/
theorem unary_form_finite (h : IsTranscendenceBasis k ![u,v]) (hX : c.M z ≠ 0) (hY : c.B z ≠ 0)
    (hflat : let r := c.M z / c.B z; c.B (c.M r / r) = 0) :
    ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧
    ∃ a b g : L, a ≠ 0 ∧ b ≠ 0 ∧ g ≠ 0 ∧
      IsAlgebraic k⟮algebraMap F L u⟯ a ∧ IsAlgebraic k⟮algebraMap F L v⟯ b ∧
      IsAlgebraic k⟮algebraMap F L z⟯ g ∧ ∀ D : Derivation k L L,
        a * D (algebraMap F L u) + b * D (algebraMap F L v) = g * D (algebraMap F L z) := by
  obtain ⟨L, hL, a, b, ha, hb, hUa, hVb, he⟩ := c.separate_ratio_finite h (div_ne_zero hX hY) hflat
  let C := c.baseChange L
  obtain ⟨g, hg, hzg, hD⟩ := C.form_of_ratio (pair_basis_algebraMap L h)
    (z := algebraMap F L z) (by simpa [C] using hX) (by simpa [C] using hY) ha hb hUa hVb
    (by simpa [C] using he)
  exact ⟨L, hL, a, b, g, ha, hb, hg, hUa, hVb, hzg, hD⟩

/-- Ready-to-use input to the inverse-Abel step. The signed coefficients are ordered
`(a,b,-g)`. The same finite field contains the normalized directions, nonzero slot
velocities, transported weights, and the differential relation. Distinct abscissae,
if required downstream, are a separate hypothesis. -/
theorem line_weights_finite {m b : F} (h : IsTranscendenceBasis k ![u,v])
    (hmb : IsTranscendenceBasis k ![m,b]) (hX : c.M z ≠ 0) (hY : c.B z ≠ 0)
    (hflat : let r := c.M z / c.B z; c.B (c.M r / r) = 0) (y : Fin 3 → F)
    (hy : ∀ i, IsAlgebraic k⟮![u,v,z] i⟯ (y i)) (hl : ∀ i, y i = m * ![u,v,z] i + b) :
    ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧
    let x (i : Fin 3) := algebraMap F L (![u,v,z] i)
    ∃ (C : Coords k (algebraMap F L m) (algebraMap F L b)) (w : Fin 3 → L),
      (∀ i, w i ≠ 0 ∧ IsAlgebraic k⟮x i⟯ (w i) ∧ C.B (x i) ≠ 0 ∧
        C.M (x i) = x i * C.B (x i) ∧ (C.M - x i • C.B) (w i) = 0) ∧
      ∀ D : Derivation k L L, ∑ i, w i * D (x i) = 0 := by
  obtain ⟨L, hL, a, d, g, ha, hd, hg, hUa, hVd, hzg, hD⟩ := c.unary_form_finite h hX hY hflat
  let C := (coordinates hmb.1).baseChange L
  let w : Fin 3 → L := ![a,d,-g]
  let j := algebraMap F L
  let x (i : Fin 3) := j (![u,v,z] i)
  have hw (i : Fin 3) : w i ≠ 0 ∧ IsAlgebraic k⟮x i⟯ (w i) := by
    fin_cases i
    · exact ⟨ha, hUa⟩
    · exact ⟨hd, hVd⟩
    · exact ⟨neg_ne_zero.mpr hg, hzg.neg⟩
  refine ⟨L, hL, C, w, fun i ↦ ?_, fun D ↦ ?_⟩
  · have e : j (y i) = j m * x i + j b := by rw [hl, map_add, map_mul]
    have hi := unary_algebraMap L (hy i)
    exact ⟨(hw i).1, (hw i).2, (C.slot hi e).2, (C.slot hi e).1, C.slot_weight hi e (hw i).2⟩
  · rw [Fin.sum_univ_three]
    change a * D (j u) + d * D (j v) + -g * D (j z) = 0
    rw [show a * D (j u) + d * D (j v) = g * D (j z) from hD D]; ring

end Coords

end
end AbelCoords104
