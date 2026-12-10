import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.RadicalWeights22

/-! # Pricing polar flags through a radical quotient

A surjective form-preserving linear map `π` lowers the blue budget by its nullity
when every red covector annihilates its kernel. The red names descend injectively
and the blue names carry the actual multiplicity of their projective fibers.
The center is paid separately. No lower bound on either population is required.
-/

noncomputable section
namespace Erdos1083.RadicalClaim22
open Finset Submodule PolarClaims5 RadicalWeights22 WeightPrice13
open Module (finrank)
open QuadraticMap (associated)

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

open Classical in
/-- The red subspaces in the dual quotient, obtained by inverse image of the dual map. -/
def red (π : V →ₗ[ℝ] W) (X : Finset (Space (Dual V))) : Finset (Space (Dual W)) :=
  X.image (Submodule.comap π.dualMap)

/-- Re-lifting after descending recovers the entire original red carrier, not just its site. -/
theorem up_down (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π) {U : Space (Dual V)}
    (hu : U ≤ π.ker.dualAnnihilator) : (U.comap π.dualMap).map π.dualMap = U :=
  Submodule.map_comap_eq_of_le <| (π.range_dualMap_eq_dualAnnihilator_ker_of_surjective hπ).symm ▸ hu

theorem red_injOn (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π) {X : Finset (Space (Dual V))}
    (hkill : ∀ U ∈ X, U ≤ π.ker.dualAnnihilator) : Set.InjOn (Submodule.comap π.dualMap) (↑X) := by
  intro U hu T ht h
  calc
    U = _ := (up_down π hπ (hkill U hu)).symm
    _ = _ := congrArg (Submodule.map π.dualMap) h
    _ = T := up_down π hπ (hkill T ht)

/-- The projected red names keep *all* original low-flat caps, at the original radius. -/
theorem red_good (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π) {X : Finset (Space (Dual V))}
    (hkill : ∀ U ∈ X, U ≤ π.ker.dualAnnihilator) {P e R : ℕ} (hX : Good LinearCarrier P e R X) :
    Good LinearCarrier P e R (red π X) := by
  classical
  let hi := LinearMap.dualMap_injective_of_surjective hπ
  have hrank (T : Space (Dual W)) : finrank ℝ T = finrank ℝ (T.map π.dualMap) :=
    (T.equivMapOfInjective π.dualMap hi).finrank_eq
  refine ⟨?_, card_image_le.trans hX.size, ?_⟩
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT
    exact (hrank _).trans ((congrArg (fun J : Space (Dual V) => finrank ℝ J) (up_down π hπ (hkill U hU))).trans
      (hX.mem_carrier U hU))
  · intro l hel hl J hJ
    have hh : inside (red π X) J ⊆ (inside X (J.map π.dualMap)).image (Submodule.comap π.dualMap) := by
      intro W' hW'
      obtain ⟨hmem,hle⟩ := mem_inside.mp hW'
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hmem
      refine mem_image.mpr ⟨U, mem_inside.mpr ⟨hU, ?_⟩, rfl⟩
      rw [← up_down π hπ (hkill U hU)]
      exact Submodule.map_mono hle
    exact (card_le_card hh).trans <| card_image_le.trans <|
      hX.cap l hel hl _ ((hrank _).symm.trans hJ)

/-- Exact test for full-carrier annihilation after passage to the quotient. -/
theorem test_iff (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π) {U : Space (Dual V)}
    (hu : U ≤ π.ker.dualAnnihilator) (S : Space V) :
    Annihilates (U.comap π.dualMap) (S.map π) ↔ Annihilates U S := by
  simp only [annihilates_iff]
  constructor
  · intro h f hf s hs
    rw [← up_down π hπ hu] at hf
    obtain ⟨u,hu',rfl⟩ := hf
    exact h u hu' _ (Submodule.mem_map_of_mem hs)
  · intro h f hf s hs
    obtain ⟨v,hv,rfl⟩ := hs
    exact h _ hf v hv


open Classical in
/-- The true downstairs weighted flag count is precisely the upstairs off-center count
with its normalization, even when the projection has many repeated blue labels. -/
theorem amount_eq (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π) {X : Finset (Space (Dual V))}
    (hkill : ∀ U ∈ X, U ≤ π.ker.dualAnnihilator) (Y : Finset (Space V)) (H : ℝ) :
    amount (red π X) (imagePts π Y) (fun _ => 1) (fun T => (weight π Y T : ℝ)/H)
      (fun U S => if Annihilates U S then 1 else 0) =
      ((flags Annihilates X (off π Y)).card : ℝ)/H := by
  classical
  rw [← amount_flags Annihilates X (off π Y)]
  simp only [amount, one_mul, red, sum_image (red_injOn π hπ hkill), sum_div]
  apply sum_congr rfl
  intro U hU
  rw [sum_weight_image_div π Y H (fun T => if Annihilates (U.comap π.dualMap) T then 1 else 0)]
  rw [sum_div]
  exact sum_congr rfl fun S _ => by rw [test_iff π hπ (hkill U hU) S]

/-- Partition into off-center incidences and the complete red × center rectangle. -/
theorem separate_center (π : V →ₗ[ℝ] W) (X : Finset (Space (Dual V))) (Y : Finset (Space V)) :
    (flags Annihilates X Y).card ≤
      (flags Annihilates X (off π Y)).card + X.card * (inside Y π.ker).card := by
  classical
  let A := flags Annihilates X (off π Y)
  let C := X ×ˢ inside Y π.ker
  have h : flags Annihilates X Y ⊆ A ∪ C := by
    intro p hp
    obtain ⟨hU,hS,ht⟩ := mem_flags.mp hp
    by_cases hs : p.2 ≤ π.ker
    · exact mem_union_right _ (mem_product.mpr ⟨hU, mem_inside.mpr ⟨hS, hs⟩⟩)
    · exact mem_union_left _ (mem_flags.mpr ⟨hU, mem_off.mpr ⟨hS, hs⟩, ht⟩)
  simpa only [A, C, card_product] using (card_le_card h).trans (card_union_le A C)

/-- Restoring one factor of `R` for each kernel dimension restores the exact missing
blue exponent.  This identity uses the strictly positive reduced blue budget. -/
theorem price_restore {a b R r : ℕ} (hb : 0 < b) (hR : 0 < R) (ε : ℝ) :
    price a b R ε * ((R ^ r : ℕ) : ℝ) = price a (b+r) R ε := by
  have h : a+(b+r)-1 = a+b-1+r := by omega
  have hp : 0 < (R:ℝ) := by exact_mod_cast hR
  simp only [price,h,Nat.cast_add,Nat.cast_pow]
  rw [show ((a+b-1 : ℕ):ℝ) + r + ε = (((a+b-1 : ℕ):ℝ)+ε) + r by ring,
    Real.rpow_add hp (((a+b-1 : ℕ):ℝ)+ε) (r:ℝ), Real.rpow_natCast]

/-- A compressed terminal bound in the image space implies the original price in each
radical-killing branch. The constant is chosen **before both ambient spaces and the map**.
The upper blue budget is `b+r`, where the reduced budget is `b>0` and `r` is the nullity.
Only admissibility *after* projection is needed, so this handles both signs/modes, including
when an originally degenerate restriction gives rise to a negative nonsingular quotient. -/
theorem collapse_bound {P b e r : ℕ} {ε : ℝ} (m : Mode) (he : e<P) (hb : 0<b) (hε : 0 ≤ ε)
    (lower : TermClaim RealCanon m P b e 0 ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (V W : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (π : V →ₗ[ℝ] W),
      Function.Surjective π → finrank ℝ π.ker = r → ∀ (B : LinearMap.BilinForm ℝ V) (Q : QuadraticForm ℝ W),
      (∀ x y, B x y = associated Q (π x) (π y)) → finrank ℝ W = P+b+1 → ∀ R : ℕ, 1 ≤ R →
      ∀ (X : Finset (Space (Dual V))) (Y : Finset (Space V)),
        Good LinearCarrier P e R X → Good (RealCanon B) (b+r) 0 R Y →
        (∀ U ∈ X, U ≤ π.ker.dualAnnihilator) → Admissible m P b Q (red π X) →
        ((flags Annihilates X Y).card:ℝ) ≤ C * price (P-e) (b+r) R ε := by
  classical
  obtain ⟨K,hK,hlo⟩ := weighted_term he hb lower 1 (P-e) 1 (b+r)
  refine ⟨K+1, by positivity, ?_⟩
  intro V W _ _ _ _ _ _ π hπ hr B Q hB hdim R hR X Y hX hY hkill hadm
  subst r
  let r := finrank ℝ π.ker
  let a := P-e
  let H : ℝ := ((R^r:ℕ):ℝ)
  have hHp : 0 < H := by dsimp only [H]; exact_mod_cast (pow_pos hR r)
  have cy := weightedGood_image π hπ hB hb hR hY
  have cx := of_good (red_good π hπ hkill hX)
  have hh := hlo W Q hdim R hR (red π X) (imagePts π Y) _ _ cx cy hadm
  rw [amount_eq π hπ hkill Y H, Nat.sub_zero] at hh
  have offPrice : ((flags Annihilates X (off π Y)).card:ℝ) ≤ K * price a (b+r) R ε := calc
    _ ≤ K * price a b R ε * H := (div_le_iff₀ hHp).mp hh
    _ = _ := by rw [mul_assoc]; exact congrArg (K * ·) (price_restore hb hR ε)
  have center : X.card * (inside Y π.ker).card ≤ R ^ (a+(b+r)-1) := calc
    _ ≤ R^a * R^(r-1) := Nat.mul_le_mul hX.size (inside_kernel_card π hπ hB hY)
    _ = R^(a+(r-1)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hR (by omega)
  have hprice : ((R ^ (a+(b+r)-1) : ℕ) : ℝ) ≤ price a (b+r) R ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (le_add_of_nonneg_right hε)
  have hsum := separate_center π X Y
  calc
    _ ≤ ((flags Annihilates X (off π Y)).card:ℝ) + ((X.card * (inside Y π.ker).card : ℕ):ℝ) := by exact_mod_cast hsum
    _ ≤ K * price a (b+r) R ε + price a (b+r) R ε := add_le_add offPrice (le_trans (by exact_mod_cast center) hprice)
    _ = _ := by dsimp only [a,r]; ring

end Erdos1083.RadicalClaim22
