import Submission.SphereSlice
import Submission.RichShell

/-! # Rich shells in the affine and spherical models

`Data` supplies a common interface for both models: centered Euclidean coordinates in the
affine case and tangent coordinates in the unit-sphere case. Radius shell representatives
can then be extracted against *all* linear spans, using only a finite set of exceptions.
-/

namespace Erdos1083.ShellChart
open Finset Classical Module
open scoped Finset RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pigeonhole for the actual distance palette of a pin in a nonempty cloud. -/
theorem exists_shell (P : Finset X) {p : X} (hp : p ∈ P) :
    ∃ (Y : Finset X) (r : ℝ), Y ⊆ P ∧ Y.Nonempty ∧
      #P ≤ (distinctDistances P + 1) * #Y ∧ ∀ y ∈ Y, dist p y = r := by
  classical
  let A := insert 0 (distanceSet P)
  let bin (t : ℝ) := P.filter (fun y => dist p y = t)
  obtain ⟨r,hr,hm⟩ := exists_max_image A (fun r => #(bin r)) (insert_nonempty ..)
  have hd (y) (hy : y ∈ P) : dist p y ∈ A := by
    by_cases he : p = y
    · simp [A,he]
    · exact mem_insert_of_mem <| mem_image.mpr ⟨(p,y),mem_offDiag.mpr ⟨hp,hy,he⟩,rfl⟩
  have hc : #P ≤ (distinctDistances P + 1) * #(bin r) := calc
    _ = ∑ t ∈ A, #(bin t) := card_eq_sum_card_fiberwise (f := dist p) hd
    _ ≤ ∑ _ ∈ A, #(bin r) := sum_le_sum hm
    _ = #A * #(bin r) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_insert_le ..)
  exact ⟨bin r,r, filter_subset ..,card_pos.mp (by
    have h0 : 1 ≤ #(bin 0) := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,dist_self p⟩⟩
    exact h0.trans (hm 0 (mem_insert_self ..))),hc,
    fun y hy => (mem_filter.mp hy).2⟩

/-- Coordinates simultaneously straightening the shell and its distance tests. -/
structure Data (P : Finset X) (v : X → E) where
  Y : Finset X
  sub : Y ⊆ P
  rich : #P ≤ (distinctDistances P + 1) * #Y
  normed : ∃ R, ∀ y ∈ Y, ‖v y‖ = R
  iso : ∀ y ∈ Y, ∀ z ∈ Y, dist (v y) (v z) = dist y z
  test : ∀ x ∈ P, ∀ y ∈ Y, ∀ z ∈ Y, dist x y = dist x z ↔ ⟪v x, v y - v z⟫ = 0

/-- Centering at a Euclidean pin straightens any of its radius shells. -/
theorem exists_euclidean (P : Finset E) {p : E} (hp : p ∈ P) : Nonempty (Data P (· - p)) := by
  obtain ⟨Y,r,hY,_,hr,hR⟩ := exists_shell P hp
  refine ⟨⟨Y,hY,hr,⟨r,fun y hy => ?_⟩,fun y _ z _ => ?_,fun x _ y hy z hz => ?_⟩⟩
  · simpa only [dist_eq_norm, norm_sub_rev y p] using hR y hy
  · simp [dist_eq_norm]
  · simpa only [sub_sub_sub_cancel_right] using
      RichShell.equidistant_iff_inner_eq_zero (x := x) ((hR y hy).trans (hR z hz).symm)

variable [FiniteDimensional ℝ E]

/-- Orthogonal projection to the tangent plane straightens a polar shell, including in
rank five; common projection heights give an intrinsic *isometry*, not merely an
angular incidence correspondence. -/
theorem exists_spherical (P : Finset E) {p : E} (hp : p ∈ P) (hS : ∀ y ∈ P, ‖y‖ = 1) :
    Nonempty (Data P ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto)) := by
  classical
  let V : Submodule ℝ E := (ℝ ∙ p)ᗮ
  let pr := V.orthogonalProjectionOnto
  obtain ⟨Y,r,hY,⟨q,hq⟩,hr,hR⟩ := exists_shell P hp
  have hei (x : E) (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) : dist x y = dist x z ↔ ⟪x,y-z⟫ = 0 := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, norm_sub_sq_real,
      norm_sub_sq_real,hS _ (hY hy),hS _ (hY hz),inner_sub_right]
    constructor <;> intro h <;> linarith
  have ht (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) : y-z ∈ V := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact inner_eq_zero_symm.mp <| (hei p y hy z hz).mp ((hR y hy).trans (hR z hz).symm)
  have hsub : Y ⊆ TwoAxes.slice P V q := fun y hy => TwoAxes.mem_slice.mpr ⟨hY hy, ht y hy q hq⟩
  obtain ⟨hD,hN⟩ := SphereSlice.intrinsic_on_slice P V q hS
  refine ⟨⟨Y,hY,hr,⟨‖pr q‖,fun y hy => hN y (hsub hy) q (hsub hq)⟩,
    fun y hy z hz => hD y (hsub hy) z (hsub hz),?_⟩⟩
  intro x _ y hy z hz
  rw [hei x y hy z hz]
  rw [← map_sub]
  have he : pr (y-z) = ⟨y-z,ht y hy z hz⟩ := V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,_⟩
  change ⟪x, y-z⟫ = 0 ↔ ⟪pr x, pr (y-z)⟫ = 0
  rw [he,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- Numeric thresholds consumed by shell representative extraction. `s` bounds the palette,
`n` is the size of the entire configuration, and `k` is the rank of a *fiber* direction.
The only exceptional index is `(d,k)=(5,2)`. -/
structure Budget (d n s : ℕ) : Prop where
  line : (s+1) * (2*(s+1)*2) < n
  regular : ∀ k, 2 ≤ k → k+3 ≤ d → ¬(d=5 ∧ k=2) → ∃ M,
    1 ≤ M ∧ SphereSlice.SphereCap k s M ∧ (s+1) * (2*(s+1)*M) < n
  five : d = 5 → ∃ (T M₃ M₄ : ℕ), 1 ≤ M₃ ∧ 1 ≤ M₄ ∧
    SphereSlice.SphereCap 3 s M₃ ∧ SphereSlice.SphereCap 4 s M₄ ∧
    2*M₃ < T^2 ∧ 2*M₄ < T^2*(T-2) ∧ (s+1)*(T*(2*(2*(s+1)))) < n

/-- The rank-at-least-three projection lemma, including the exceptional rank. The list of
bad planes is fixed for the pin, before choosing the angular span `U`; in particular it
does not depend on an angular variety, its degree, or a bisector. -/
theorem representatives {P : Finset X} {v : X → E} (D : Data P v) {s : ℕ}
    (hs : distinctDistances P ≤ s) (h : Budget (finrank ℝ E) (#P) s) :
    ∃ bad : Finset (Submodule ℝ E), #bad ≤ 2 ∧
      (∀ B ∈ bad, finrank ℝ E = 5 ∧ finrank ℝ B = 2) ∧
      ∀ U : Submodule ℝ E, 3 ≤ finrank ℝ U → Uᗮ ∈ bad ∨
        ∃ S : Finset X, S ⊆ D.Y ∧ 2*(s+1) ≤ #S ∧
          ∀ y ∈ S, ∀ z ∈ S, y ≠ z → v y-v z ∉ Uᗮ := by
  classical
  let Z := D.Y.image v
  have hcopy := SphereSlice.similar_image D.Y v (show 0 < (1:ℝ) by norm_num)
    (fun y hy z hz => by simpa only [one_mul] using D.iso y hy z hz)
  have hcard : #Z = #D.Y := hcopy.1
  have hpal : distinctDistances Z ≤ s :=
    hcopy.2.le.trans ((SphereSlice.distinctDistances_mono D.sub).trans hs)
  obtain ⟨R,hR⟩ := D.normed
  have hzR (y) (hy : y ∈ Z) : ‖y‖ = R := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact hR z hz
  have rich : #P ≤ (s+1)*#Z := by
    rw [hcard]
    exact D.rich.trans (Nat.mul_le_mul_right _ (by omega))
  have threshold {m} (hm : (s+1)*m < #P) : m < #Z := by
    by_contra! hh
    exact (Nat.not_lt.mpr (rich.trans (Nat.mul_le_mul_left _ hh))) hm
  have badList : ∃ L : Finset (Submodule ℝ E), #L ≤ 2 ∧
      ∀ B : Submodule ℝ E, B ∈ L ↔ finrank ℝ E = 5 ∧
        finrank ℝ B = 2 ∧ #(Z.image B.mkQ) ≤ 2*(s+1) := by
    by_cases he : finrank ℝ E = 5
    · obtain ⟨T,M₃,M₄,hM₃,hM₄,h₃,h₄,hT₃,hT₄,hT⟩ := h.five he
      obtain ⟨L, hL, heq⟩ := SphereSlice.exists_bad_planes hzR he.le hpal h₃ h₄ hM₃ hM₄
        hT₃ hT₄ (threshold hT)
      exact ⟨L,hL,by simp [heq,he]⟩
    · exact ⟨∅,by simp,by simp [he]⟩
  obtain ⟨L,hL,hm⟩ := badList
  refine ⟨L,hL,fun B hb => ⟨((hm B).mp hb).1, ((hm B).mp hb).2.1⟩,?_⟩
  intro U hu
  let B := Uᗮ
  have dim := U.finrank_add_finrank_orthogonal
  have hk : finrank ℝ B + 3 ≤ finrank ℝ E := by dsimp only [B]; omega
  by_cases hbad : B ∈ L
  · exact Or.inl hbad
  right
  have enough {M : ℕ} (ht : 2*(s+1)*M < #Z)
      (hM : ∀ a ∈ Z, #(TwoAxes.slice Z B a) ≤ M) : 2*(s+1) ≤ #(Z.image B.mkQ) := by
    have hc := SphereSlice.card_le_cosets_mul Z B hM
    by_contra! hlt
    exact (Nat.not_lt.mpr (hc.trans (Nat.mul_le_mul_right _ hlt.le))) ht
  have hsz : 2*(s+1) ≤ #(Z.image B.mkQ) := by
    by_cases h₁ : finrank ℝ B ≤ 1
    · exact enough (threshold h.line) (fun a _ => SphereSlice.card_slice_le_two hzR B a h₁)
    by_cases h₂ : finrank ℝ E = 5 ∧ finrank ℝ B = 2
    · by_contra! hsmall
      exact hbad ((hm B).mpr ⟨h₂.1,h₂.2,hsmall.le⟩)
    obtain ⟨M,hM,hC,ht⟩ := h.regular _ (by omega) hk h₂
    exact enough (threshold ht) (fun a _ => SphereSlice.card_slice_le hC hM hzR hpal B a le_rfl)
  let f (x : X) := B.mkQ (v x)
  have hsur : Set.SurjOn f D.Y (Z.image B.mkQ) := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact ⟨a,ha,rfl⟩
  obtain ⟨S,hSY,hinj,him⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsur
  refine ⟨S,hSY,(hsz.trans_eq (him ▸ card_image_of_injOn hinj)),?_⟩
  intro y hy z hz hne hn
  exact hne (hinj hy hz (by simpa only [f, Submodule.mkQ_apply, Submodule.Quotient.eq] using hn))

end Erdos1083.ShellChart
