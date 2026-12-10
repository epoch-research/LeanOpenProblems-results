import Submission.PhysicalRows
import Submission.ChartFlats
import Submission.ShellCapAdapter

/-! # A common set of admissible physical pairs in every intrinsic dimension at least four

The selected directed edges enjoy simultaneously (a) bounded multiplicity in each unit radial
direction; (b) low-span and rich-shell tests for *every* pin. There is one global set of edges:
no deletion depends on a polynomial, target subset or queried high-dimensional direction locus.
-/
namespace Erdos1083.PreparedRows
open Finset Module PhysicalRows
open scoped EuclideanGeometry RealInnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The maximum allowed population of a retained carrier. Taking it constant suffices as only
a positive fraction of physical pairs is required. -/
abbrev cutoff : ℕ := 100000000

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A ready row in unnormalized chart coordinates v. The hyperplane test on physical distances
is `R.shell.test`. If the chart span is large and actually meets the selected row, a rich set of
representatives separates it. The excluded rank-five case is already handled. -/
structure Ready (P : Finset X) (S : Finset (X×X)) (p : X) (v : X → E) (B : ℝ) where
  shell : ShellChart.Data P v
  regular : ∀ x ∈ row P S p, v x ≠ 0
  small : ∀ U : Submodule ℝ E, finrank ℝ U ≤ 2 →
    (((row P S p).filter fun x => v x ∈ U).card : ℝ) ≤ B
  large : ∀ U : Submodule ℝ E, 3 ≤ finrank ℝ U → (∃ x ∈ row P S p, v x ∈ U) →
    ∃ Y ⊆ shell.Y, 2*(distinctDistances P+1) ≤ Y.card ∧
      ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → v y-v z ∉ Uᗮ

private def rejected (P : Finset X) (v : X → E) (L : Finset (Submodule ℝ E)) : Finset X :=
  L.biUnion fun B => P.filter (fun x => v x ∈ Bᗮ)

/-- Single-pin simultaneous prepruning with no enumeration of all query spans. -/
private theorem at_pin (P : Finset X) {p : X} (v : X → E) (D : ShellChart.Data P v)
    (hbudget : ShellChart.Budget (finrank ℝ E) P.card (distinctDistances P)) {B C : ℝ}
    (hc : 0 ≤ C) (hsmall : ∀ U : Submodule ℝ E, finrank ℝ U ≤ 2 →
      ((P.filter fun x => v x ∈ U).card:ℝ) ≤ B)
    (hthree : ∀ U : Submodule ℝ E, finrank ℝ U ≤ 3 →
      ((P.filter fun x => v x ∈ U).card:ℝ) ≤ C)
    (hnz : ∀ x ∈ P, p ≠ x → v x ≠ 0) :
    ∃ Z : Finset X, (Z.card:ℝ) ≤ 2*C ∧ ∀ S : Finset (X×X), S ⊆ P.offDiag →
      (∀ x ∈ row P S p, x ∉ Z) → Nonempty (Ready P S p v B) := by
  obtain ⟨L,hL,hd,hrep⟩ := ShellChart.representatives D le_rfl hbudget
  refine ⟨rejected P v L,?_,?_⟩
  · have hsum : ((rejected P v L).card:ℝ) ≤ ∑ u ∈ L, ((P.filter fun x => v x ∈ uᗮ).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=L) (t:=fun u => P.filter fun x => v x∈uᗮ))
    calc _ ≤ _ := hsum
         _ ≤ ∑ _ ∈ L, C := by
           apply sum_le_sum
           intro U hU
           apply hthree
           have h₁ := hd _ hU
           have h₂ := U.finrank_add_finrank_orthogonal
           omega
         _ ≤ 2*C := by rw [sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast hL
  · intro S hS hs
    refine ⟨⟨D,?_,?_,?_⟩⟩
    · intro x hx
      exact hnz _ (mem_filter.mp hx).1 (mem_offDiag.mp (hS (mem_filter.mp hx).2)).2.2
    · intro U hU
      exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset ..)))).trans
        (hsmall U hU)
    · intro U hU hw
      rcases hrep U hU with h|h
      · obtain ⟨x,hx,hxU⟩ := hw
        exact False.elim (hs _ hx (mem_biUnion.mpr ⟨Uᗮ,h, mem_filter.mpr ⟨(mem_filter.mp hx).1,
          by simpa only [Submodule.orthogonal_orthogonal] using hxU⟩⟩))
      · exact h

/-- The coefficients and exponents of the two flat budgets are uniform over the cloud and pin. -/
private theorem thresholds {d : ℕ} (hd : 4 ≤ d) {ε A C : ℝ} (hε : 0 < ε) (_hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1≤K ∧ ∀ n s : ℕ, K*((s:ℝ)+1)^((d:ℝ)/2+ε) < n →
      A*((s:ℝ)+1)^((d:ℝ)/2+ε) < n ∧ 256*(s+1) ≤ n ∧
      16*(C*((s:ℝ)+1)^((3:ℝ)/2+ε)) ≤ n := by
  refine ⟨max 256 (max A (16*C)),by have := le_max_left (256:ℝ) (max A (16*C)); linarith,?_⟩
  intro n s hn
  let x := (s:ℝ)+1
  have hx : 1 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hd' : (4:ℝ)≤d := by exact_mod_cast hd
  let e := (d:ℝ)/2+ε
  have hxle : x ≤ x^e := by
    calc x = x^(1:ℝ) := (Real.rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by dsimp only [e]; linarith)
  have hdeg : x^((3:ℝ)/2+ε) ≤ x^e := Real.rpow_le_rpow_of_exponent_le hx (by dsimp only [e]; linarith)
  have he : 0 ≤ x^e := Real.rpow_nonneg (by linarith) _
  have h256 := le_max_left (256:ℝ) (max A (16*C))
  have hA' := (le_max_left A (16*C)).trans (le_max_right 256 _)
  have hC' := (le_max_right A (16*C)).trans (le_max_right 256 _)
  change (max 256 (max A (16*C)))*x^e < n at hn
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA' he) hn,?_,?_⟩
  · exact_mod_cast (show 256*((s:ℝ)+1) ≤ n from
      (mul_le_mul_of_nonneg_left hxle (by norm_num : (0:ℝ) ≤ 256)).trans <|
        (mul_le_mul_of_nonneg_right h256 he).trans hn.le)
  · change 16*(C*x^_) ≤ n
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_left hdeg (by positivity : 0≤16*C)).trans <|
      (mul_le_mul_of_nonneg_right hC' he).trans hn.le

omit [MetricSpace X] in
/-- Simultaneously extend occupied-pin row exclusions to a global set-valued function.
Works with dependent chart spaces (for spheres the tangent subtype depends on the pin). -/
private theorem collect {P : Finset X} {T : (p:X) → Finset X → Prop} {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ p ∈ P, ∃ Z : Finset X, (Z.card:ℝ) ≤ 2*C ∧ T p Z) :
    ∃ bad : X → Finset X, (∀ p ∈ P, ((bad p).card:ℝ) ≤ 2*C) ∧ ∀ p ∈ P, T p (bad p) := by
  choose z hc hz using fun p:P => h p p.2
  let b (x:X) : Finset X := if hx : x∈P then z ⟨x,hx⟩ else ∅
  exact ⟨b,fun p hp => by simpa only [b,dif_pos hp] using hc ⟨p,hp⟩,
    fun p hp => by simpa only [b,dif_pos hp] using hz ⟨p,hp⟩⟩

/-- All Euclidean pins and all sufficiently large counterexample clouds admit one family of
physical edges supporting the tests for the entire higher-dimensional angular induction. -/
theorem euclidean {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j)
    {ε : ℝ} (hε : 0 < ε) : ∃ K B : ℝ, 1 ≤ K ∧ 1 ≤ B ∧
    ∀ P : Finset (ℝ^d), K*((distinctDistances P:ℝ)+1)^((d:ℝ)/2+ε) < P.card →
      ∃ S ⊆ P.offDiag, P.card^2 ≤ 4*S.card ∧
      (∀ p u, fiber P S p (fun x => unitVec (x-p)) u ≤ cutoff) ∧
      ∀ p ∈ P, Nonempty (Ready P S p (· - p) (B*((distinctDistances P:ℝ)+1)^((1:ℝ)+ε))) := by
  obtain ⟨A,hA,budget⟩ := ShellCapAdapter.exists_budget hd (fun j hj hjd => (ih j hj hjd).2) hε
  obtain ⟨C,hC,cap3⟩ := ChartFlats.euclidean (E:=ℝ^d) (ih 3 (by decide) (by omega)).1 hε
  obtain ⟨B,hB,cap2⟩ := ChartFlats.euclidean (E:=ℝ^d) (ih 2 (by decide) (by omega)).1 hε
  obtain ⟨K,hK,hth⟩ := thresholds hd hε hA hC
  refine ⟨K,B,hK,hB,?_⟩
  intro P hn
  obtain ⟨hnA,hn256,hn16⟩ := hth _ _ hn
  let G := P
  let b := B*((distinctDistances P:ℝ)+1)^((1:ℝ)+ε)
  let c := C*((distinctDistances P:ℝ)+1)^((3:ℝ)/2+ε)
  have hc : 0≤c := by positivity
  have hw : ShellChart.Budget (finrank ℝ (ℝ^d)) P.card (distinctDistances P) := by
    simpa only [finrank_euclideanSpace,Fintype.card_fin] using budget _ _ hnA
  have hp (p) (hp : p∈P) := at_pin P (p:=p) (· - p) (ShellChart.exists_euclidean P hp).some hw hc
    (B:=b) (by simpa only [Nat.cast_ofNat,show (2:ℝ)/2=1 by norm_num,b] using cap2 P p hp)
    (by simpa only [Nat.cast_ofNat,c] using cap3 P p hp) (fun x _ hpx => sub_ne_zero.mpr hpx.symm)
  obtain ⟨bad,hbad,hready⟩ := collect hc hp
  let S := kept P G (RichLinePrune.discarded P cutoff) bad
  have hS : S ⊆ P.offDiag := kept_subset ..
  refine ⟨S,hS,affine_dense P G bad Subset.rfl (by dsimp only [G]; omega) le_rfl hn256 ?_,
    affine_fibers P G bad cutoff,fun p hp => hready p hp S hS (row_avoids P G _ bad p)⟩
  intro p hp
  have := hbad p hp
  exact_mod_cast (show ((bad p).card:ℝ)*8 ≤ P.card by change 16*c ≤ P.card at hn16; linarith)

/-- For antipode-free unit clouds, the analogous construction uses a different tangent
subtype at every pin, but one and the same angle-independent family of retained edges. -/
theorem spherical {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Spherical j) {ε : ℝ} (hε : 0 < ε) :
    ∃ K B : ℝ, 1 ≤ K ∧ 1 ≤ B ∧
    ∀ P : Finset (ℝ^(d+1)), (∀ x ∈ P, ‖x‖=1) → (∀ x ∈ P, -x ∉ P) →
      K*((distinctDistances P:ℝ)+1)^((d:ℝ)/2+ε) < P.card →
      ∃ S ⊆ P.offDiag, P.card^2 ≤ 4*S.card ∧
      (∀ p u, fiber P S p (tangentDir p) u ≤ cutoff) ∧
      ∀ p ∈ P, Nonempty (Ready P S p ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto)
        (B*((distinctDistances P:ℝ)+1)^((1:ℝ)+ε))) := by
  obtain ⟨A,hA,budget⟩ := ShellCapAdapter.exists_budget hd ih hε
  obtain ⟨C,hC,cap3⟩ := ChartFlats.spherical (E:=ℝ^(d+1)) (ih 3 (by decide) (by omega)) hε
  obtain ⟨B,hB,cap2⟩ := ChartFlats.spherical (E:=ℝ^(d+1)) (ih 2 (by decide) (by omega)) hε
  obtain ⟨K,hK,hth⟩ := thresholds hd hε hA hC
  refine ⟨K,B,hK,hB,?_⟩
  intro P hu ha hn
  obtain ⟨hnA,hn256,hn16⟩ := hth _ _ hn
  let b := B*((distinctDistances P:ℝ)+1)^((1:ℝ)+ε)
  let c := C*((distinctDistances P:ℝ)+1)^((3:ℝ)/2+ε)
  have hc : 0 ≤ c := by positivity
  have sep := ProjectivePrune.separated_of_unit_noAntipodes P hu ha
  have hreg (p) (hp : p∈P) (x) (hx : x∈P) (hpx : p≠x) :
      (ℝ ∙ p)ᗮ.orthogonalProjectionOnto x ≠ 0 := by
    intro he
    have hh := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp he
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hh
    obtain ⟨r,hr⟩ := hh
    exact hpx (sep p hp x hx r hr)
  have hw (p) (hp : p∈P) : ShellChart.Budget (finrank ℝ (ℝ ∙ p)ᗮ) P.card (distinctDistances P) := by
    rw [ChartFlats.tangent_finrank (d:=d) (hu p hp) (by simp [finrank_euclideanSpace])]
    exact budget _ _ hnA
  have hp (p) (hp : p∈P) := at_pin P (p:=p) ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto)
    (ShellChart.exists_spherical P hp hu).some (hw _ hp) hc
    (B:=b) (by simpa only [Nat.cast_ofNat,show (2:ℝ)/2=1 by norm_num,b] using cap2 P hu p hp)
    (by simpa only [Nat.cast_ofNat,c] using cap3 P hu p hp) (hreg p hp)
  obtain ⟨bad,hbad,hready⟩ := collect hc hp
  let S := kept P P (ProjectivePrune.prDiscarded P cutoff) bad
  have hS : S ⊆ P.offDiag := kept_subset ..
  refine ⟨S,hS,spherical_dense P P hu ha bad Subset.rfl (by omega) le_rfl hn256 ?_,
    spherical_fibers P P bad cutoff,fun p hp => hready p hp S hS (row_avoids P P _ bad p)⟩
  intro p hp
  have := hbad p hp
  exact_mod_cast (show ((bad p).card:ℝ)*8 ≤ P.card by change 16*c ≤ P.card at hn16; linarith)

end
end Erdos1083.PreparedRows
