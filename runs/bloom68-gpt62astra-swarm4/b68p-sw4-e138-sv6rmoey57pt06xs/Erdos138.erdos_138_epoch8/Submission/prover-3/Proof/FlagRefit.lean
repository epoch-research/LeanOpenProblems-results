import Submission.Proof.RobustRate
import Submission.Proof.FlagSupport
import Submission.Proof.FlagRows

/-!
# Sparse-flag refitting on the full tail of row lengths

`eventual_flag_refit` is the interval-facing theorem. The stronger
`eventual_flag_refit_with_flags` exposes the actual word and all three
simultaneous flag guarantees. In particular no information about the old
word on the seam is part of the exceptional template library.
-/
namespace Erdos138.Bootstrap
open Filter Finset FiberTransfer Guide FlagSampling FlagRows
universe u

/-- Exact finite selection, before choosing asymptotic rates. All row labels in the
upper bound are included, not just outside labels. The lower bound uses the distinct
labels of a specified outside guide color. Only realized templates matter. -/
theorem select_row_flags {X : Type u} [DecidableEq X] {k L w e l : ℕ} (hk : 2 ≤ k)
    (h : ℕ → Fin 2) (o : ℕ → Bool) (t : ℕ → X) (T : Finset (FlagTemplate k X))
    {ρ z budget : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (hz : 1 ≤ z) (hb : 0 < budget)
    (room : EventBudget (((L : ℝ)+1)^2) (2*(T.card : ℝ)) k w e l ρ z budget) :
    ∃ F : X → Bool,
      (∀ a d, Fits L k a d →
        ((univ.image (fun j : Fin k ↦ t (a+j.val*d))).filter (fun x ↦ F x=true)).card < e) ∧
      (∀ a d, Fits L k a d → flagTemplate k a d o h t ∈ T → ∀ b : Fin 2,
        let S := signs (flagTemplate k a d o h t) b
        w ≤ S.card → ∀ v : Bool, l ≤ (S.filter (fun x ↦ F x=v)).card) ∧
      (((Icc 1 L).filter (fun n ↦ F (t n)=true)).card : ℝ) ≤ budget * L := by
  classical
  let V := (Icc 1 L).image t
  let row (r : ℕ × ℕ) := univ.image (fun j : Fin k ↦ t (r.1+j.val*r.2))
  let R := range (L+1) ×ˢ range (L+1)
  let large := (R.image row).filter (· ⊆ V)
  let I := T ×ˢ (univ : Finset (Fin 2))
  let sig (i : FlagTemplate k X × Fin 2) := signs i.1 i.2
  let small := (I.image sig).filter (fun S ↦ S ⊆ V ∧ w ≤ S.card)
  have hlarge : ∀ S ∈ large, S ⊆ V ∧ S.card ≤ k := by
    intro S hs
    obtain ⟨hS,hV⟩ := mem_filter.mp hs
    obtain ⟨r,_,rfl⟩ := mem_image.mp hS
    exact ⟨hV,card_image_le.trans (by simp)⟩
  have hsmall : ∀ S ∈ small, S ⊆ V ∧ w ≤ S.card := fun _ hs ↦ (mem_filter.mp hs).2
  have hnum : large.card ≤ (L+1)^2 := calc
    _ ≤ (R.image row).card := card_filter_le ..
    _ ≤ R.card := card_image_le
    _ = _ := by simp [R, sq]
  have hsnum : small.card ≤ 2*T.card := calc
    _ ≤ (I.image sig).card := card_filter_le ..
    _ ≤ I.card := card_image_le
    _ = _ := by simp [I, Nat.mul_comm]
  obtain ⟨F,hu,hl,hc⟩ := exists_flags_on_sites (Icc 1 L) t large small hρ hρ' hz hb
    hlarge hsmall (room.mono hρ.le hρ' hz (by exact_mod_cast hnum) (by exact_mod_cast hsnum))
  have hsub (a d : ℕ) (hf : Fits L k a d) : row (a,d) ⊆ V :=
    image_subset_iff.mpr (fun j _ ↦ mem_image_of_mem t (hf.2 j))
  refine ⟨F, ?_, ?_, by simpa [Nat.card_Icc] using hc⟩
  · intro a d hf
    apply hu; apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨(a,d),?_,rfl⟩, hsub a d hf⟩
    have h' : a+d ≤ L := by simpa using (mem_Icc.mp (hf.2 ⟨1, by omega⟩)).2
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  · intro a d hf hm b S hw v
    apply hl
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(flagTemplate k a d o h t,b),
      mem_product.mpr ⟨hm,mem_univ b⟩,rfl⟩, ?_, hw⟩
    exact (image_subset_image (subset_univ _)).trans (hsub a d hf)

/-- Observable certificate for one and the same flag, uniform over all fitting rows.
The second clause gives both flag values on every sufficiently large exceptional
outside guide-color class. Hence neither an all-zero nor an all-one refitted class
can erase an output color there. -/
structure FlagCertificate {X : Type u} [DecidableEq X] (L k : ℕ) (ε δ μ : ℝ)
    (h : ℕ → Fin 2) (o : ℕ → Bool) (t : ℕ → X) (T : Finset (FlagTemplate k X))
    (F : X → Bool) : Prop where
  few : ∀ a d, Fits L k a d →
    ((univ.filter (fun j : Fin k ↦ F (t (a+j.val*d))=true)).card : ℝ) ≤ (ε/16)*k
  both : ∀ a d, Fits L k a d → flagTemplate k a d o h t ∈ T → ∀ b : Fin 2,
    let S := signs (flagTemplate k a d o h t) b
    ε*k ≤ 4*(S.card : ℝ) → ∀ v : Bool, ⌊μ*(k:ℝ)⌋₊ ≤ (S.filter (fun x ↦ F x=v)).card
  cost : (((Icc 1 L).filter (fun n ↦ F (t n)=true)).card : ℝ) ≤ δ*L/2

/-- Selection of a certificate with uniform positive rates. The ambient label type
can depend on *all* earlier parameters, including `k`. -/
theorem eventual_flag_certificate {A ε δ : ℝ} (hA : 1 < A) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ μ : ℝ, 0 < μ ∧ μ ≤ ε/16 ∧ ∀ᶠ k : ℕ in atTop,
      ∀ {X : Type u} [DecidableEq X] (L : ℕ) (h : ℕ → Fin 2) (o : ℕ → Bool)
        (t : ℕ → X) (T : Finset (FlagTemplate k X)),
      (L : ℝ) ≤ 2*A^k → (∀ a d, Fits L k a d → ∀ x : X,
        (univ.filter (fun j : Fin k ↦ t (a+j.val*d)=x)).card ≤ 2) →
      (T.card : ℝ) ≤ (1+ζ)^k → ∃ F : X → Bool, FlagCertificate L k ε δ μ h o t T F := by
  obtain ⟨ρ,z,η,b,hρ,hρ',hz,hη,hb,HB⟩ := exists_flag_rates (A := A)
    (β := ε/4) (eps := ε/32) (budget := δ/2) hA (by positivity) (by positivity) (by positivity)
  let μ := min (ε/16) η
  refine ⟨b-1, by linarith, μ, lt_min (by positivity) hη, min_le_left _ _, ?_⟩
  filter_upwards [HB, eventually_ge_atTop (2:ℕ)] with k H hk
  intro X _ L h o t T hL htwo hT
  have hc : (T.card : ℝ) ≤ b^k := by simpa only [add_sub_cancel] using hT
  have hroom := H.mono hρ.le hρ' hz
    (show ((L:ℝ)+1)^2 ≤ (2*A^k+1)^2 by gcongr)
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨F,hu,hl,hcost⟩ := select_row_flags hk h o t T hρ hρ' hz (by positivity) hroom
  refine ⟨F, ⟨?_, ?_, by linarith only [hcost]⟩⟩
  · intro a d hf
    have h1 := slots_marked_le (fun j : Fin k ↦ t (a+j.val*d)) F (htwo a d hf)
    have h2 := (hu a d hf).le
    have h3 := h1.trans (Nat.mul_le_mul_left 2 h2)
    have h4 := (Nat.cast_le (α := ℝ)).mpr h3
    push_cast at h4
    linarith only [h4, Nat.floor_le (by positivity : 0 ≤ ε/32*(k:ℝ))]
  · intro a d hf hm c S hbig v
    have hw : ⌊ε/4*(k:ℝ)⌋₊ ≤ S.card := Nat.floor_le_of_le (by linarith only [hbig])
    apply le_trans _ (hl a d hf hm c hw v)
    exact Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right (min_le_right _ η)
      (Nat.cast_nonneg k)).trans (Nat.le_ceil _))

/-- Deterministic assembly: sparse-outside rows retain the old margin; rich rows
pay only for marked slots; on exceptional rows use one outside majority class.
Its lower bound does not use the old word at all. -/
theorem refit_of_flag_certificate {X : Type u} [DecidableEq X] {L k : ℕ} {ε δ μ : ℝ}
    (hμ : 0 < μ) (hm : μ ≤ ε/16)
    (f h : ℕ → Fin 2) (o : ℕ → Bool) (t : ℕ → X) (T : Finset (FlagTemplate k X))
    (F : X → Bool) (cert : FlagCertificate L k ε δ μ h o t T F)
    (hmargin : Margin L k ⌊4*ε*(k:ℝ)⌋₊ f)
    (hseam : (((Icc 1 L).filter (fun n ↦ o n = false)).card : ℝ) ≤ δ*L/2)
    (htwo : ∀ a d, Fits L k a d → ∀ x : X,
      (univ.filter (fun j : Fin k ↦ t (a+j.val*d)=x)).card ≤ 2)
    (hcases : ∀ a d, Fits L k a d →
      ε*(k:ℝ) ≤ ((univ.filter (fun j : Fin k ↦ o (a+j.val*d) = true)).card : ℝ) →
      (∀ c : Fin 2, ε*(k:ℝ) ≤ 8*((univ.filter (fun j : Fin k ↦
        o (a+j.val*d) = true ∧ h (a+j.val*d) = c)).card : ℝ)) ∨
        flagTemplate k a d o h t ∈ T) :
    Margin L k ⌊μ*(k:ℝ)⌋₊ (flagWord f h o t F) ∧
      ((err L (flagWord f h o t F) h).card : ℝ) ≤ δ*L := by
  have hmk := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) k)
  constructor
  · intro a d hf c
    let p := flagTemplate k a d o h t
    let O := univ.filter (fun j : Fin k ↦ o (a+j.val*d) = true)
    by_cases hd : ε*(k:ℝ) ≤ (O.card : ℝ)
    · rcases hcases a d hf hd with hr | hT
      · have hh : ε*(k:ℝ) ≤ 8*((slots p (c+1)).card : ℝ) := hr (c+1)
        have cov := (Nat.cast_le (α := ℝ)).mpr (rich_cover (k := k) a d f h o t F c)
        rw [Nat.cast_add] at cov
        apply Nat.floor_le_of_le
        linarith only [cov, hh, cert.few a d hf, hmk]
      · obtain ⟨b,hb⟩ := majority p (htwo a d hf)
        have hbig : ε*(k:ℝ) ≤ 4*((signs p b).card : ℝ) := hd.trans (by exact_mod_cast hb)
        exact (cert.both a d hf hT b hbig (decide (b=c))).trans
          (signs_contribute a d f h o t F b c)
    · have hlt := lt_of_not_ge hd
      have hc : ⌊μ*(k:ℝ)⌋₊ + O.card ≤ ⌊4*ε*(k:ℝ)⌋₊ := by
        apply Nat.le_floor
        push_cast
        linarith only [hlt, hmk, Nat.floor_le (by positivity : 0 ≤ μ*(k:ℝ)),
          Nat.cast_nonneg (α := ℝ) O.card]
      have cov := seam_cover (k := k) a d f h o t F c
      have hbound := hc.trans (hmargin a d hf c)
      dsimp only [O] at hbound
      omega
  · have he := (Nat.cast_le (α := ℝ)).mpr (err_cover L f h o t F)
    rw [Nat.cast_add] at he
    linarith only [he, hseam, cert.cost]

/-- Strong refit theorem: `F` determines `g = flagWord f h o t F`, equal to `f`
on the seam, with sparse flips of `h` elsewhere. The very same `F` witnesses all
the estimates of `FlagCertificate`, not separate choices for different row kinds. -/
theorem eventual_flag_refit_with_flags {A ε δ : ℝ} (hA : 1 < A) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ k : ℕ in atTop,
      ∀ {X : Type u} [DecidableEq X] (L : ℕ) (f h : ℕ → Fin 2) (o : ℕ → Bool)
        (t : ℕ → X) (T : Finset (FlagTemplate k X)),
      (L : ℝ) ≤ 2 * A^k → Margin L k ⌊4*ε*(k:ℝ)⌋₊ f →
      (((Icc 1 L).filter (fun n ↦ o n = false)).card : ℝ) ≤ δ*L/2 →
      (∀ a d, Fits L k a d → ∀ x : X,
        (univ.filter (fun j : Fin k ↦ t (a+j.val*d) = x)).card ≤ 2) →
      (T.card : ℝ) ≤ (1+ζ)^k →
      (∀ a d, Fits L k a d →
        ε*(k:ℝ) ≤ ((univ.filter (fun j : Fin k ↦ o (a+j.val*d) = true)).card : ℝ) →
        (∀ c : Fin 2, ε*(k:ℝ) ≤ 8*((univ.filter (fun j : Fin k ↦
            o (a+j.val*d) = true ∧ h (a+j.val*d) = c)).card : ℝ)) ∨
          flagTemplate k a d o h t ∈ T) →
      ∃ F : X → Bool, FlagCertificate L k ε δ μ h o t T F ∧
        Margin L k ⌊μ*(k:ℝ)⌋₊ (flagWord f h o t F) ∧
        ((err L (flagWord f h o t F) h).card : ℝ) ≤ δ*L := by
  obtain ⟨ζ,hζ,μ,hμ,hm,H⟩ := eventual_flag_certificate.{u} hA hε hδ
  refine ⟨ζ,hζ,μ,hμ,?_⟩
  filter_upwards [H] with k hk
  intro X _ L f h o t T hL hmargin hseam htwo hT hcases
  obtain ⟨F,hF⟩ := hk L h o t T hL htwo hT
  exact ⟨F,hF,refit_of_flag_certificate hμ hm f h o t T F hF hmargin hseam htwo hcases⟩

/-- **Abstract asymptotic sparse flag refit.** Template slack and margin are
positive constants independent of `k`, `L`, the words, the mask, and the label type. -/
theorem eventual_flag_refit {A ε δ : ℝ} (hA : 1 < A) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ k : ℕ in atTop,
      ∀ {X : Type u} [DecidableEq X] (L : ℕ) (f h : ℕ → Fin 2) (o : ℕ → Bool)
        (t : ℕ → X) (T : Finset (FlagTemplate k X)),
      (L : ℝ) ≤ 2 * A^k → Margin L k ⌊4*ε*(k:ℝ)⌋₊ f →
      (((Icc 1 L).filter (fun n ↦ o n = false)).card : ℝ) ≤ δ*L/2 →
      (∀ a d, Fits L k a d → ∀ x : X,
        (univ.filter (fun j : Fin k ↦ t (a+j.val*d) = x)).card ≤ 2) →
      (T.card : ℝ) ≤ (1+ζ)^k →
      (∀ a d, Fits L k a d →
        ε*(k:ℝ) ≤ ((univ.filter (fun j : Fin k ↦ o (a+j.val*d) = true)).card : ℝ) →
        (∀ c : Fin 2, ε*(k:ℝ) ≤ 8*((univ.filter (fun j : Fin k ↦
            o (a+j.val*d) = true ∧ h (a+j.val*d) = c)).card : ℝ)) ∨
          flagTemplate k a d o h t ∈ T) →
      ∃ g : ℕ → Fin 2, Margin L k ⌊μ*(k:ℝ)⌋₊ g ∧ ((err L g h).card : ℝ) ≤ δ*L := by
  obtain ⟨ζ,hζ,μ,hμ,H⟩ := eventual_flag_refit_with_flags.{u} hA hε hδ
  refine ⟨ζ,hζ,μ,hμ,?_⟩
  filter_upwards [H] with k hk
  intro X _ L f h o t T hL hmargin hseam htwo hT hcases
  obtain ⟨F,_,hF⟩ := hk L f h o t T hL hmargin hseam htwo hT hcases
  exact ⟨flagWord f h o t F,hF⟩

end Erdos138.Bootstrap
