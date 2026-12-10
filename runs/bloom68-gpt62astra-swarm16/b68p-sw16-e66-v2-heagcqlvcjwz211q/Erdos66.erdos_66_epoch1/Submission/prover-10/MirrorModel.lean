import Submission.DigitMirror

/-! # A small-palette separating color from an order-lattice model -/

namespace Erdos66.DigitMirror
open DigitSplit Finset

variable {F K : Type*} [Field F] [Fintype F] [Field K] [CharZero K]
variable {e r D : ℕ}

omit [Field F] in
lemma lift_card_bound (l : F → Vec e) (hl : Function.Injective l) (c : ℕ)
    (hb : ∀ a k, |l a k| ≤ (c:ℤ)) : Fintype.card F ≤ (2*c+1)^e := by
  let L : Finset (Vec e) := Fintype.piFinset fun _ => Icc (-(c:ℤ)) (c:ℤ)
  have hL a : l a ∈ L := Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr (abs_le.mp (hb a i)))
  have hinj : Function.Injective (fun a => (⟨l a,hL a⟩ : L)) := fun _ _ h => hl (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe,L,Fintype.card_piFinset_const,Int.card_Icc] at h
  simpa only [show (((c:ℤ)+1 - -(c:ℤ)).toNat) = 2*c+1 by omega] using h

omit [CharZero K] in
lemma map_as_sum (ι₀ : Vec e →+ K) (x : Vec e) :
    ι₀ x = ∑ j, (x j:K)*ι₀ (Pi.single j 1) := by
  classical
  have hx (j : Fin e) : Pi.single j (x j) = x j • (Pi.single j 1 : Vec e) := by
    funext k
    by_cases hk : k=j <;> simp [hk]
  calc
    _ = ι₀ (∑ j, Pi.single j (x j)) := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum]; apply sum_congr rfl; intro j _; rw [hx j, map_zsmul,zsmul_eq_mul]

/-- `N^r ≤ Cmax * q^D`, with `Cmax` and the lower threshold depending only on fixed model
parameters, not the prime/field. Use `R` and `A` from `exists_order_lifts` and use `G` from
`MomentSize.Color.box_bound` (together with `map_as_sum`). -/
theorem exists_small_color
    (hr : r ≠ 0) (A C G : ℕ) (hA : 0 < A) (ι₀ : Vec e →+ K) (hinj : Function.Injective ι₀)
    (P : (Fin r → K) → K)
    (hP : ∀ B : ℕ, 1 ≤ B → ∃ U : Finset K, U.card ≤ G*B^(D*e) ∧
      ∀ x : Fin r → Vec e, (∀ j k, |x j k| ≤ (B:ℤ)) → P (fun i => ι₀ (x i)) ∈ U)
    (hmir : ∀ (m v : Fin r → K), v ≠ 0 → ∀ T : Finset K,
      (∀ a ∈ T, P (m+a•v) = P (m-a•v)) → T.card ≤ D) :
    ∃ Cmax q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], q₀ < Fintype.card F →
      (2:F) ≠ 0 → ∀ (red : Vec e →+ F) (l : F → Vec e) (R : ℕ),
      R^e ≤ Fintype.card F → (∀ a, red (l a) = a) →
      (∀ a b z, l a + l b = z+z → l (red z) = z) →
      (∀ a k, |l a k| ≤ ((A*R:ℕ):ℤ)) →
      (∀ z, red z=0 → (∀ k, |z k| ≤ (R:ℤ)) → z=0) →
      ∃ N : ℕ, ∃ hue : F → Fin N, N^r ≤ Cmax*(Fintype.card F)^D ∧
        ∀ {ι : Type} (I : Finset ι) (x y : ι → F) (α : ι → K) (M : ι → Matrix (Fin e) (Fin e) ℤ),
        (∀ i ∈ I, ∀ j k, |M i j k| ≤ (C:ℤ)) →
        (∀ i ∈ I, ∀ z, ι₀ ((M i).mulVec z) = α i * ι₀ z) →
        Set.InjOn α (I:Set ι) → (∀ i ∈ I, α i ≠ 0) → (∀ i ∈ I, x i ≠ y i) →
        (∀ i ∈ I, ∀ j ∈ I, x i+y i=x j+y j) →
        (∀ i ∈ I, ∀ j ∈ I, red ((M j).mulVec (l (x i)-l (y i))) =
          red ((M i).mulVec (l (x j)-l (y j)))) →
        (∀ i ∈ I, hue (x i) = hue (y i)) → I.card ≤ D := by
  classical
  obtain ⟨T,U,hT,params⟩ := choose_parameters r e (2*A) C hr (by positivity)
  let Cmax := ((T*2)^(e*r)*G)^r * U^(D*e)
  refine ⟨Cmax, (2*(A*T^r)+1)^e, fun F _ _ hq h2 red l R hRq hred hmid hshort hker => ?_⟩
  have hR : T^r ≤ R := by
    by_contra! hlow
    have hl : Function.Injective l := fun _ _ h => by simpa [hred] using congrArg red h
    have hsmall := lift_card_bound l hl (A*R) hshort
    exact hq.not_ge (hsmall.trans (Nat.pow_le_pow_left (by gcongr) _))
  obtain ⟨B,S,hS,hB,hlow,hup,hsize,hglob⟩ := params R hR
  have hB₁ : (0:ℕ) < B := hB ▸ Nat.mul_pos hT hS
  have hB' : (0:ℤ) < B := by exact_mod_cast hB₁
  have hS' : (0:ℤ) < S := by exact_mod_cast hS
  let off : Vec e := fun _ => (A*R : ℕ)
  have hbox (a : F) (k : Fin e) : 0 ≤ (l a+off) k ∧ (l a+off) k < (B:ℤ)^r := by
    dsimp [off]
    have h1 := abs_le.mp (hshort a k)
    have h2' : (2:ℤ)*((A*R : ℕ):ℤ) < (B:ℤ)^r := by exact_mod_cast (show 2*(A*R)<B^r by simpa [mul_assoc] using hlow)
    omega
  have hT' : (B:ℤ) ≤ (T:ℤ)*(S:ℤ) := by exact_mod_cast hB.le
  obtain ⟨Pals,hPals,hVals⟩ := hP B hB₁
  let Z := CoarsePalette T e r × Pals
  have hcol a : P (coords (B:ℤ) r l ι₀ off a) ∈ Pals :=
    hVals (columns (B:ℤ) r (l a+off)) (fun i j => by
      have h := digit_mem hB' ((l a+off) j) (i:ℕ)
      simpa only [columns, abs_of_nonneg h.1] using h.2.le)
  let key (a : F) : Z := (coarseColor hB' hS' T hT' r (l a+off), ⟨_,hcol a⟩)
  refine ⟨Fintype.card Z, fun a => Fintype.equivFin Z (key a), ?_, ?_⟩
  · change Fintype.card (CoarsePalette T e r × Pals)^r ≤ _
    rw [Fintype.card_prod,card_coarsePalette,Fintype.card_coe]
    calc
      _ ≤ ((T*2)^(e*r) * (G*B^(D*e)))^r := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hPals) _
      _ = ((T*2)^(e*r)*G)^r * (B^r)^(D*e) := by rw [←mul_assoc,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (D*e) r]
      _ ≤ ((T*2)^(e*r)*G)^r * (U*R)^(D*e) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hup _)
      _ = Cmax*(R^e)^D := by dsimp [Cmax]; rw [mul_pow (U) (R), ←pow_mul R, Nat.mul_comm e D]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRq _)
  · intro ι I x y α M hM hmul ha ha' hxy hc hr' hkey
    have ht' (i) (hi : i ∈ I) := (Fintype.equivFin Z).injective (hkey i hi)
    refine digit_collision_bound (B := B) (S := S) (C := C) (R := R) (by exact_mod_cast hB₁)
      hS' (Nat.cast_nonneg _) (by exact_mod_cast hsize) (by exact_mod_cast hglob) red l off ι₀ hinj hred
      hmid h2 hbox hker I x y α M hM hmul ha ha' hxy hc hr' ?_ ?_ hmir
    · exact fun i hi => tags_eq_of_coarseColor_eq hB' hS' T hT' (congrArg Prod.fst (ht' i hi))
    · exact fun i hi => congrArg (fun z : Z => z.2.val) (ht' i hi)

end Erdos66.DigitMirror
