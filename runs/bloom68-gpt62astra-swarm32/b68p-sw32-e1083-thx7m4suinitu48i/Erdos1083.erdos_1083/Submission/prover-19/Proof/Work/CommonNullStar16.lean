import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work12.SplitBaseCount

/-! .                                               

                                                                                
                                                                                
                                                                           
                                                                               
                                                                       
-/

noncomputable section
namespace Erdos1083.CommonNullStar16
open Finset PolarClaims5 QuadraticMap
open Module (finrank)

section Masks
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {d e f R L : ℕ}
variable {X Y X' Y' : Finset (Space V)} {E : Finset (Space V × Space V)}

/-- .                                                                       -/
theorem rich_of_subset {a : ℕ} {M : Space V} (hx : X' ⊆ X) (hr : Rich X' a R L M) :
    Rich X a R L M :=
  hr.trans_le (card_le_card (show inside X' M ⊆ inside X M from fun _ h ↦
    mem_inside.mpr ⟨hx (mem_inside.mp h).1, (mem_inside.mp h).2⟩))

/-- .                                                                       -/
theorem exempt_of_subsets {U S : Space V} (hx : X' ⊆ X) (hy : Y' ⊆ Y)
    (h : Exempt B d e f R L X' Y' U S) : Exempt B d e f R L X Y U S := by
  obtain ⟨M, hM, hU, hS, hr, hs⟩ := h
  exact ⟨M, hM, hU, hS, rich_of_subset hx hr, rich_of_subset hy hs⟩

/-- .                                                              -/
theorem ordinary_restrict (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hE : E ⊆ ordinary B d e f R L X Y)
    (hends : E ⊆ X' ×ˢ Y') : E ⊆ ordinary B d e f R L X' Y' := by
  intro z hz
  obtain ⟨_, _, hp, hn⟩ := mem_flags.mp (hE hz)
  obtain ⟨hu, hv⟩ := mem_product.mp (hends hz)
  exact mem_flags.mpr ⟨hu, hv, hp, fun hc ↦ hn (exempt_of_subsets hx hy hc)⟩

/-- .                                                                           
                                                                                -/
theorem finite_split_rows {ι : Type*} (I : Finset ι) (rows : ι → Finset (Space V))
    (hrows : ∀ i ∈ I, rows i ⊆ X) (hE : E ⊆ ordinary B d e f R L X Y)
    (cover : ∀ z ∈ E, ∃ i ∈ I, z.1 ∈ rows i) :
    E.card ≤ ∑ i ∈ I, (ordinary B d e f R L (rows i) Y).card := by
  classical
  apply (card_le_card (t := I.biUnion (fun i ↦ ordinary B d e f R L (rows i) Y)) ?_).trans card_biUnion_le
  intro z hz
  obtain ⟨i, hi, hr⟩ := cover z hz
  obtain ⟨_, hy, hp, hn⟩ := mem_flags.mp (hE hz)
  exact mem_biUnion.mpr ⟨i, hi, mem_flags.mpr ⟨hr, hy, hp, fun hc ↦ hn (exempt_of_subsets (hrows i hi) Subset.rfl hc)⟩⟩

/-- .                                                                       
                                                             -/
theorem finite_split_rows_price {ι : Type*} {CX CY : ℕ → Space V → Prop}
    (I : Finset ι) (rows : ι → Finset (Space V)) (hrows : ∀ i ∈ I, rows i ⊆ X)
    (hX : Good CX d e R X) (hY : Good CY d f R Y) (hE : E ⊆ ordinary B d e f R L X Y)
    (cover : ∀ z ∈ E, ∃ i ∈ I, z.1 ∈ rows i) {p : ℝ}
    (bill : ∀ i ∈ I, Good CX d e R (rows i) → Good CY d f R Y →
      ((ordinary B d e f R L (rows i) Y).card : ℝ) ≤ p) : (E.card : ℝ) ≤ I.card * p := by
  calc
    (E.card : ℝ) ≤ ∑ i ∈ I, ((ordinary B d e f R L (rows i) Y).card : ℝ) := by
      exact_mod_cast finite_split_rows I rows hrows hE cover
    _ ≤ ∑ _i ∈ I, p := sum_le_sum fun i hi ↦ bill i hi (hX.mono (hrows i hi)) hY
    _ = _ := by simp

end Masks

/-- .                                                                                     
                                                                                     -/
abbrev RedStarPrice (d e L : ℕ) (ε C : ℝ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V),
    finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
    ∀ (H : Space V), finrank ℝ H = e → Perp (associated Q) H H → ∀ (R : ℕ), 1 ≤ R →
    ∀ (X Y : Finset (Space V)), Good (RealCanon (associated Q)) d e R X →
    Good (RealCanon (associated Q)) d 0 R Y →
    (∀ U ∈ X, H ≤ U ∧ Perp (associated Q) U U ∧ finrank ℝ U = e+1) →
    ((ordinary (associated Q) d e 0 R L X Y).card : ℝ) ≤ C * price (d-e) d R ε

/-- .                                                                         
                                                             -/
theorem red_star_of_blue_star {d e L : ℕ} {ε C : ℝ}
    (blue : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V),
      finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (H : Space V), finrank ℝ H = e → Perp (associated Q) H H → ∀ (R : ℕ), 1 ≤ R →
      ∀ (X₀ Yₑ : Finset (Space V)), Good (RealCanon (associated Q)) d 0 R X₀ →
      Good (RealCanon (associated Q)) d e R Yₑ →
      (∀ U ∈ Yₑ, H ≤ U ∧ Perp (associated Q) U U ∧ finrank ℝ U = e+1) →
      ((ordinary (associated Q) d 0 e R L X₀ Yₑ).card : ℝ) ≤ C * price d (d-e) R ε) :
    RedStarPrice d e L ε C := by
  intro V _ _ _ Q hd hp hn H hH hnull R hR X Y hX hY pages
  rw [SplitBaseCount.ordinary_card_swap (show LinearMap.BilinForm.IsSymm (associated Q) from ⟨associated_isSymm ℝ Q⟩)]
  simpa only [price, Nat.add_comm d (d-e)] using blue V Q hd hp hn H hH hnull R hR Y X hY hX pages

/-- .                                                                             
                                                                                 -/
theorem finite_core_selected {d e L R n : ℕ} {ε C : ℝ}
    (one : RedStarPrice d e L ε C) (hC : 0 ≤ C)
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (hd : finrank ℝ V = 2*d+2) (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) (hR : 1 ≤ R)
    {X Y Z : Finset (Space V)} (hX : Good (RealCanon (associated Q)) d e R X)
    (hY : Good (RealCanon (associated Q)) d 0 R Y) (hZ : Z ⊆ X)
    (cores : Finset (Space V)) (hnames : cores.card ≤ n)
    (valid : ∀ H ∈ cores, finrank ℝ H = e ∧ Perp (associated Q) H H)
    (pages : ∀ U ∈ Z, Perp (associated Q) U U ∧ finrank ℝ U = e+1)
    (cover : ∀ U ∈ Z, ∃ H ∈ cores, H ≤ U)
    {E : Finset (Space V × Space V)} (hE : E ⊆ ordinary (associated Q) d e 0 R L X Y)
    (hrows : ∀ z ∈ E, z.1 ∈ Z) : (E.card : ℝ) ≤ (n * C) * price (d-e) d R ε := by
  classical
  let rows (H : Space V) := Z.filter (H ≤ ·)
  have hsub (H) (_ : H ∈ cores) : rows H ⊆ X := (filter_subset ..).trans hZ
  have hc (z) (hz : z ∈ E) : ∃ H ∈ cores, z.1 ∈ rows H := by
    obtain ⟨H, hH, hle⟩ := cover _ (hrows z hz)
    exact ⟨H, hH, mem_filter.mpr ⟨hrows z hz, hle⟩⟩
  have h := finite_split_rows_price cores rows hsub hX hY hE hc (p := C * price (d-e) d R ε) (by
    intro H hH hgood hblue
    apply one V Q hd hp hn H (valid H hH).1 (valid H hH).2 R hR (rows H) Y hgood hblue
    intro U hU
    obtain ⟨hz, hle⟩ := mem_filter.mp hU
    exact ⟨hle, pages U hz⟩)
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnames)
    (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

/-- .                                                                       
                                                                                     -/
theorem two_core_ordinary_of_star {d e L : ℕ} {ε : ℝ}
    (single : ∃ C : ℝ, 0 < C ∧ RedStarPrice d e L ε C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (R : ℕ), 1 ≤ R → ∀ (X Y : Finset (Space V)), Good (RealCanon (associated Q)) d e R X →
      Good (RealCanon (associated Q)) d 0 R Y → ∀ (cores : Finset (Space V)), cores.card ≤ 2 →
      (∀ H ∈ cores, finrank ℝ H = e ∧ Perp (associated Q) H H) →
      (∀ U ∈ X, Perp (associated Q) U U ∧ finrank ℝ U = e+1) → (∀ U ∈ X, ∃ H ∈ cores, H ≤ U) →
      ((ordinary (associated Q) d e 0 R L X Y).card : ℝ) ≤ K * price (d-e) d R ε := by
  obtain ⟨C, hC, one⟩ := single
  refine ⟨2*C, by positivity, ?_⟩
  intro V _ _ _ Q hd hp hn R hR X Y hX hY cores hnum valid pages cover
  exact_mod_cast finite_core_selected one hC.le Q hd hp hn hR hX hY Subset.rfl cores hnum valid
    pages cover (E := ordinary (associated Q) d e 0 R L X Y) Subset.rfl (fun _ hz ↦ (mem_flags.mp hz).1)

end Erdos1083.CommonNullStar16
