import Submission.ShellMasks9

/-! # Phase and hexagon assembly for a quadrilateral honest contact. -/

open Set SimpleGraph Real
namespace HN.HonestLF
noncomputable def hex : Circle := Circle.exp (π/3)
lemma hex_cube : hex^3 = -1 := by
  rw [hex, ← Circle.exp_natCast_mul]
  norm_num
  rw [show (3:ℝ)*(π/3)=π by ring]
  apply Circle.ext
  simp only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one, Complex.exp_pi_mul_I]
lemma hex_six : hex^6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul, hex_cube]; simp
lemma hex_step (u:Circle) : ‖(hex*u:Circle) - (u:ℂ)‖=1 := by
  rw [Circle.coe_mul, ←sub_one_mul, norm_mul, Circle.norm_coe, mul_one, hex,
    Circle.coe_exp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (π/3)/2 = π/6 by ring, Real.sin_pi_div_six]; norm_num

/-- A relative open arc in a closed hue support excludes unit chords ending in that same support. -/
abbrev Transverse (F : Fin 5 → Set ℂ) (x : ℂ) : Prop :=
  ∀ (i : Fin 5) (u v : Circle), u ∈ interior (Trace F x i) → v ∈ Trace F x i → ‖(u:ℂ)-v‖ ≠ 1

/-- The geometry of open mixed sums supplies three closed gaps. -/
abbrev MixedGaps (F : Fin 5 → Set ℂ) (x : ℂ) (e : Fin 5) : Prop :=
  ∀ X Y : Set Circle, IsOpen X → IsOpen Y → X.Nonempty → Y.Nonempty →
    (∀ i, i ≠ e → X ⊆ Trace F x i ∨ Y ⊆ Trace F x i) →
    (∀ u ∈ closure X, ∀ v ∈ closure X, ‖(u:ℂ)-v‖ ≠ 1) ∧
    (∀ u ∈ closure Y, ∀ v ∈ closure Y, ‖(u:ℂ)-v‖ ≠ 1) ∧
    (∀ u ∈ closure X, -u ∉ closure Y)

/-- Sixth-root phase constraint on three open angular states. -/
abbrev PhaseObstruction : Prop :=
  ∀ D : Fin 3 → Set Circle, (∀ c, IsOpen (D c)) → Dense (⋃ i, D i) →
    (∀ c u, u ∈ D c → hex*u ∉ D c) →
    (∀ c : Fin 3, c ≠ 0 → ∀ u ∈ closure (D c), hex*u ∉ closure (D c)) →
    (∀ u ∈ closure (D 1), hex^3*u ∉ closure (D 2)) → False

/-- The ordinary hexagonal single-hue gap applies on the interiors of all three phase types. -/
theorem phase_step {F : Fin 5 → Set ℂ} {x : ℂ} {c : Fin 4 → Fin 5} {e : Fin 5} (tr : Transverse F x)
    (t : Fin 3) (u : Circle) (hu : u ∈ interior (phaseType F x c e t)) : hex*u ∉ interior (phaseType F x c e t) := by
  intro hv
  have h (i : Fin 5) (j : phaseType F x c e t ⊆ Trace F x i) : False :=
    tr i _ _ (interior_mono j hu) (j (interior_subset hv)) (by rw [norm_sub_rev]; exact hex_step u)
  fin_cases t
  · exact h e Subset.rfl
  · exact h (c 0) inter_subset_left
  · exact h (c 1) inter_subset_left

/-- The two opposite-pair types cannot both have open arcs on an honest 4-cycle. -/
theorem quad_no_mixed {F : Fin 5 → Set ℂ} (hF : ∀ i, IsClosed (F i)) {x : ℂ}
    (c : (cycleGraph 4).Copy (graph F x)) {e : Fin 5} (he : x ∉ F e) (ex : Exclusion F x)
    (tr : Transverse F x) (gaps : MixedGaps F x e) (obs : PhaseObstruction) :
    ¬ ((interior (phaseType F x c e 1)).Nonempty ∧ (interior (phaseType F x c e 2)).Nonempty) := by
  let D (j : Fin 3) := interior (phaseType F x c e j)
  rintro ⟨hx,hy⟩
  obtain ⟨-,hall⟩ := quad_enum hF c he
  have hc (i : Fin 5) (hi : i ≠ e) : (D 1 ⊆ Trace F x i) ∨ (D 2 ⊆ Trace F x i) := by
    rcases hall i with rfl|rfl|rfl|rfl|h
    · exact Or.inl (fun _ h => (interior_subset h).1)
    · exact Or.inr (fun _ h => (interior_subset h).1)
    · exact Or.inl (fun _ h => (interior_subset h).2)
    · exact Or.inr (fun _ h => (interior_subset h).2)
    · exact (hi h).elim
  obtain ⟨gapX,gapY,gapOpp⟩ := gaps (D 1) (D 2) isOpen_interior isOpen_interior hx hy hc
  obtain ⟨hcl,htot⟩ := quad_type_cover hF c he ex
  refine obs D (fun _ => isOpen_interior) (dense_iUnion_interior_of_closed hcl htot) (fun j => phase_step tr j) ?_ ?_
  · intro k hk u hu hv
    fin_cases k
    · exact hk rfl
    · exact gapX _ hu _ hv (by rw [norm_sub_rev]; exact hex_step u)
    · exact gapY _ hu _ hv (by rw [norm_sub_rev]; exact hex_step u)
  · intro u hu hv
    exact gapOpp u hu (by simpa [hex_cube] using hv)

/-- In the one-type case the interior union of the surviving type with the spare is dense. -/
theorem one_type_dense {T : Fin 3 → Set Circle} (hT : ∀ i, IsClosed (T i)) (hcov : (⋃ i,T i) = univ)
    (hm : ¬((interior (T 1)).Nonempty ∧ (interior (T 2)).Nonempty)) :
    Dense (interior (T 0) ∪ interior (T 1)) ∨ Dense (interior (T 0) ∪ interior (T 2)) := by
  have hD := dense_iUnion_interior_of_closed hT hcov
  by_cases h2 : (interior (T 2)).Nonempty
  · right; apply hD.mono; intro u hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    fin_cases j
    · exact Or.inl hj
    · exact (hm ⟨⟨u,hj⟩, h2⟩).elim
    · exact Or.inr hj
  · left; apply hD.mono; intro u hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
    · exact (h2 ⟨u,hj⟩).elim

/-- The spare and a fixed opposite root hue cover the entire circle. -/
theorem quad_binary {F : Fin 5 → Set ℂ} (hF : ∀ i, IsClosed (F i)) {x : ℂ}
    (c : (cycleGraph 4).Copy (graph F x)) {e : Fin 5} (he : x ∉ F e) (ex : Exclusion F x)
    (tr : Transverse F x) (gaps : MixedGaps F x e) (obs : PhaseObstruction) :
    ∃ a b : Fin 5, a ≠ b ∧ Binary F x a b := by
  obtain ⟨hne,-⟩ := quad_enum hF c he
  obtain ⟨hT,hcov⟩ := quad_type_cover hF c he ex
  have nm := quad_no_mixed hF c he ex tr gaps obs
  have f (i : Fin 4) (j : Fin 3) (hc : Dense (interior (phaseType F x c e 0) ∪ interior (phaseType F x c e j)))
      (hr : phaseType F x c e j ⊆ Trace F x (c i)) : Binary F x e (c i) := by
    intro u; apply closure_minimal _ ((closedTrace hF x e).union (closedTrace hF x (c i))) (hc u)
    rintro z (hz|hz)
    · exact Or.inl (interior_subset hz)
    · exact Or.inr (hr (interior_subset hz))
  rcases one_type_dense hT hcov nm with h|h
  · exact ⟨e, c 0, Ne.symm (hne _),f 0 1 h inter_subset_left⟩
  · exact ⟨e, c 1, Ne.symm (hne _),f 1 2 h inter_subset_left⟩

/-- In a two-type alternating hexagon, the surviving diagonal covers one of each antipodal
pair at generic angles. The auxiliary dense open set `Q` can exclude all triple contacts. -/
theorem one_type_antipodal {Z Y Q : Set Circle} (hZ : IsOpen Z) (hY : IsOpen Y)
    (hQ : IsOpen Q) (hq : Dense Q) (hd : Dense (Z ∪ Y))
    (sz : ∀ u ∈ Z, hex*u ∉ Z) (sy : ∀ u ∈ Y, hex*u ∉ Y) :
    Dense ((Y ∩ Q) ∪ ((fun u : Circle => -u) ⁻¹' (Y ∩ Q))) := by
  let A := (Z ∪ Y) ∩ Q
  have hA : Dense A := hd.inter_of_isOpen_right hq hQ
  let T (j : Fin 4) := Homeomorph.mulLeft (hex^j.val)
  have hG : Dense (⋂ j : Fin 4, (T j) ⁻¹' A) := dense_iInter_of_isOpen
    (fun j => ((hZ.union hY).inter hQ).preimage (T j).continuous) (fun j => hA.preimage (T j).isOpenMap)
  apply hG.mono; intro u hu
  have h (j : Fin 4) : hex^j.val * u ∈ (Z ∪ Y) ∩ Q := mem_iInter.mp hu j
  have h0 : u ∈ (Z ∪ Y) ∩ Q := by simpa using h 0
  have h1 : hex*u ∈ (Z ∪ Y) ∩ Q := by simpa using h 1
  have h2 : hex*(hex*u) ∈ (Z ∪ Y) ∩ Q := by simpa [pow_two,mul_assoc] using h 2
  have h3 : -u ∈ (Z ∪ Y) ∩ Q := by simpa [hex_cube] using h 3
  rcases h0.1 with hz|hy
  · have hy1 := h1.1.resolve_left (sz u hz)
    have hz2 := h2.1.resolve_right (sy _ hy1)
    have n3 := sz _ hz2
    have he : hex*(hex*(hex*u)) = -u := by rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, hex_cube, neg_one_mul]
    rw [he] at n3
    exact Or.inr ⟨h3.1.resolve_left n3,h3.2⟩
  · exact Or.inl ⟨hy,h0.2⟩

end HN.HonestLF
