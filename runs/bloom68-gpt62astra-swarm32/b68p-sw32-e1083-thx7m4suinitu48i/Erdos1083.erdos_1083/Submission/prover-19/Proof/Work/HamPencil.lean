import Submission.Proof.Work.HamBasic

/-!
# Normal lines and pencils for finite frames

We work on the ordinary function space `Coeff m`, not on `EuclideanSpace`.  Via the
coordinate dot-product equivalence to its dual, each label imposes one linear equation
on a normal. Independent labels impose independent equations. In particular, `m` of
them leave a line of normals, and `m-1` of them leave a plane.
-/

namespace HamCut

open Module

variable {m : ℕ} {α : Type*}

private noncomputable def frameForms (v : α → Coeff m) (S : Finset α) :
    S → Module.Dual ℝ (Coeff m) := fun a => dotProductEquiv ℝ _ (v a)

/-- The coefficient vectors annihilating every label in `S`. -/
noncomputable def normalSpace (v : α → Coeff m) (S : Finset α) : Submodule ℝ (Coeff m) :=
  (Submodule.span ℝ (Set.range (frameForms v S))).dualCoannihilator

theorem mem_normalSpace {v : α → Coeff m} {S : Finset α} {h : Coeff m} :
    h ∈ normalSpace v S ↔ ∀ a ∈ S, dotH (v a) h = 0 := by
  change h ∈ ((Submodule.span ℝ (Set.range (frameForms v S))).dualCoannihilator : Set _) ↔ _
  rw [Submodule.coe_dualCoannihilator_span]
  change (∀ f ∈ Set.range (frameForms v S), f h = 0) ↔ _
  rw [Set.forall_mem_range]
  exact ⟨fun H a ha => H ⟨a, ha⟩, fun H a => H a a.property⟩

private theorem finrank_forms_add_normal (v : α → Coeff m) (S : Finset α) :
    finrank ℝ (Submodule.span ℝ (Set.range (frameForms v S))) +
      finrank ℝ (normalSpace v S) = m + 1 := by
  calc
    _ = finrank ℝ (Coeff m) := Subspace.finrank_add_finrank_dualCoannihilator_eq _
    _ = _ := by simp [Coeff]

/-- Independent labels impose independent linear constraints on the coefficients. -/
theorem finrank_normalSpace {v : α → Coeff m} {S : Finset α}
    (h : LinearIndependent ℝ (fun a : S => v a)) :
    finrank ℝ (normalSpace v S) = m + 1 - S.card := by
  have hi : LinearIndependent ℝ (frameForms v S) :=
    h.map' (dotProductEquiv ℝ _).toLinearMap (dotProductEquiv ℝ _).ker
  have hr := finrank_forms_add_normal v S
  rw [finrank_span_eq_card hi, Fintype.card_coe] at hr
  omega

/-- Any at most `m` labels, even without general position, have a nonzero common normal. -/
theorem exists_frame_normal (v : α → Coeff m) (S : Finset α) (hS : S.card ≤ m) :
    ∃ h : Coeff m, h ≠ 0 ∧ ∀ a ∈ S, dotH (v a) h = 0 := by
  have hr := finrank_forms_add_normal v S
  have hb : finrank ℝ (Submodule.span ℝ (Set.range (frameForms v S))) ≤ S.card := by
    simpa only [Set.finrank, Fintype.card_coe] using finrank_range_le_card (frameForms v S)
  obtain ⟨h, hh⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank ℝ (normalSpace v S) by omega)
  exact ⟨h, fun he => hh (Submodule.coe_eq_zero.mp he), mem_normalSpace.mp h.property⟩

/-- Any two nonzero normals to an independent `m`-point frame differ by a nonzero scalar. -/
theorem frame_normals_proportional_of_independent {v : α → Coeff m} {S : Finset α}
    (hi : LinearIndependent ℝ (fun a : S => v a)) (hS : S.card = m) {h k : Coeff m}
    (hh : h ≠ 0) (hk : k ≠ 0) (hhS : ∀ a ∈ S, dotH (v a) h = 0)
    (hkS : ∀ a ∈ S, dotH (v a) k = 0) : ∃ c : ℝ, c ≠ 0 ∧ k = c • h := by
  let H : normalSpace v S := ⟨h, mem_normalSpace.mpr hhS⟩
  let K : normalSpace v S := ⟨k, mem_normalSpace.mpr hkS⟩
  have hdim : finrank ℝ (normalSpace v S) = 1 := by rw [finrank_normalSpace hi, hS]; omega
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim
    (show H ≠ 0 from fun e => hh (congrArg Subtype.val e)) K
  have he : k = c • h := congrArg Subtype.val hc.symm
  exact ⟨c, fun e => hk (by simpa [e] using he), he⟩

/-- Parameter of the unique member of `u + t • w` vanishing at `z`, when the slope is nonzero. -/
noncomputable def pencilRoot (v : α → Coeff m) (u w : Coeff m) (z : α) : ℝ :=
  -(dotH (v z) u) / dotH (v z) w

/-- Evaluation of a pencil at a vector is affine in its parameter. -/
theorem dotH_pencil (x u w : Coeff m) (t : ℝ) :
    dotH x (u + t • w) = dotH x u + t * dotH x w := by
  change x ⬝ᵥ (u + t • w) = x ⬝ᵥ u + t * (x ⬝ᵥ w)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Factored form of the evaluation, useful for comparing signs across a root. -/
theorem dotH_pencil_factor (v : α → Coeff m) (u w : Coeff m) (z : α) (t : ℝ)
    (hz : dotH (v z) w ≠ 0) :
    dotH (v z) (u + t • w) = (t - pencilRoot v u w z) * dotH (v z) w := by
  rw [dotH_pencil, pencilRoot, sub_mul, div_mul_cancel₀ _ hz]
  ring

/-- A nonzero slope gives exactly one zero along the pencil. -/
theorem dotH_pencil_eq_zero_iff (v : α → Coeff m) (u w : Coeff m) (z : α) (t : ℝ)
    (hz : dotH (v z) w ≠ 0) :
    dotH (v z) (u + t • w) = 0 ↔ t = pencilRoot v u w z := by
  rw [dotH_pencil_factor v u w z t hz]
  simp [hz, sub_eq_zero]

/-- The pencil contains no zero coefficient vector when its generators are independent. -/
theorem pencil_ne_zero {u w : Coeff m} (hi : LinearIndependent ℝ ![u, w]) (t : ℝ) :
    u + t • w ≠ 0 := by
  intro e
  exact one_ne_zero (LinearIndependent.pair_iff.mp hi 1 t (by simpa using e)).1

variable [Fintype α] {v : α → Coeff m}

/-- General-position version of `frame_normals_proportional_of_independent`. -/
theorem frame_normals_proportional (hv : GenPos v) {S : Finset α} (hS : S.card = m)
    {h k : Coeff m} (hh : h ≠ 0) (hk : k ≠ 0)
    (hhS : ∀ a ∈ S, dotH (v a) h = 0) (hkS : ∀ a ∈ S, dotH (v a) k = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ k = c • h :=
  frame_normals_proportional_of_independent (hv S (by omega)) hS hh hk hhS hkS

/-- No nonzero normal can annihilate `m+1` independent labels in general position. -/
theorem normal_eq_zero_of_full_frame (hv : GenPos v) {S : Finset α} (hS : S.card = m + 1)
    {h : Coeff m} (hhS : ∀ a ∈ S, dotH (v a) h = 0) : h = 0 := by
  have hdim : finrank ℝ (normalSpace v S) = 0 := by
    rw [finrank_normalSpace (hv S hS.le), hS, Nat.sub_self]
  have hh := mem_normalSpace.mpr hhS
  rwa [Submodule.finrank_eq_zero.mp hdim, Submodule.mem_bot] at hh

/-- In general position a nonzero frame normal vanishes at exactly the frame labels. -/
theorem dotH_eq_zero_iff_mem_frame (hv : GenPos v) {S : Finset α} (hS : S.card = m)
    {h : Coeff m} (hh : h ≠ 0) (hn : ∀ a ∈ S, dotH (v a) h = 0) (b : α) :
    dotH (v b) h = 0 ↔ b ∈ S := by
  classical
  refine ⟨fun hb => ?_, hn b⟩
  by_contra hnot
  have hc : (insert b S).card = m + 1 := by rw [Finset.card_insert_of_notMem hnot, hS]
  apply hh (normal_eq_zero_of_full_frame hv hc ?_)
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hb
  · exact hn a ha

/-- A new label imposes a genuine additional equation, provided there is room for it. -/
theorem exists_normal_separating_label (hv : GenPos v) {p : Finset α} (hp : p.card ≤ m)
    {b : α} (hb : b ∉ p) : ∃ w ∈ normalSpace v p, dotH (v b) w ≠ 0 := by
  classical
  have hi : (insert b p).card = p.card + 1 := Finset.card_insert_of_notMem hb
  have hd := finrank_normalSpace (hv p (by omega))
  have hd' := finrank_normalSpace (hv (insert b p) (by omega))
  by_contra! hn
  have hle : normalSpace v p ≤ normalSpace v (insert b p) := by
    intro w hw
    apply mem_normalSpace.mpr
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hn w hw
    · exact mem_normalSpace.mp hw a ha
  have := Submodule.finrank_mono hle
  omega

/-- A basis of the normal plane of `p` whose second vector is transverse to every
active label outside `p`. No nonemptiness assumption on the active labels is needed. -/
theorem exists_pencil_vectors (v : α → Coeff m) (hv : GenPos v) (p X : Finset α)
    (hp : p.card + 1 = m) :
    ∃ u w : Coeff m, LinearIndependent ℝ ![u, w] ∧
      (∀ a ∈ p, dotH (v a) u = 0 ∧ dotH (v a) w = 0) ∧
      ∀ b ∈ X, b ∉ p → dotH (v b) w ≠ 0 := by
  classical
  let N := normalSpace v p
  have hd : finrank ℝ N = 2 := by
    rw [show N = normalSpace v p from rfl, finrank_normalSpace (hv p (by omega))]; omega
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank ℝ N by omega)
  -- The extra forbidden line `ℝ ∙ u` also guarantees independence when `X \ p` is empty.
  let L : Option ↥(X \ p) → Submodule ℝ N
    | none => Submodule.span ℝ {u}
    | some b => LinearMap.ker ((dotProductEquiv ℝ _ (v b)).domRestrict N)
  have hL (j : Option ↥(X \ p)) : L j ≠ ⊤ := by
    cases j with
    | none =>
      intro he
      change Submodule.span ℝ {u} = ⊤ at he
      have h1 := finrank_span_singleton (K := ℝ) hu
      rw [he, finrank_top, hd] at h1
      omega
    | some b =>
      have hb := (Finset.mem_sdiff.mp b.property).2
      obtain ⟨w, hw, hw'⟩ := exists_normal_separating_label hv (by omega : p.card ≤ m) hb
      intro he
      have he' : (⟨w, hw⟩ : N) ∈ L (some b) := by rw [he]; trivial
      exact hw' he'
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L hL
  have hu' : (u : Coeff m) ≠ 0 := fun e => hu (Submodule.coe_eq_zero.mp e)
  refine ⟨u, w, (LinearIndependent.pair_iff' hu').mpr ?_, ?_, ?_⟩
  · intro c hc
    exact hw none (Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩)
  · exact fun a ha => ⟨mem_normalSpace.mp u.property a ha, mem_normalSpace.mp w.property a ha⟩
  · exact fun b hb hbp => hw (some ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbp⟩⟩)

/-- A pencil through `p` with all the active crossings finite and distinct. At each
crossing the coefficient vector is a nonzero normal to the resulting `m`-point frame.
This also works when `m = 1` (`p` empty) or when `X` contains no labels outside `p`. -/
theorem exists_pencil [DecidableEq α] (v : α → Coeff m) (hv : GenPos v) (p X : Finset α)
    (hp : p.card + 1 = m) :
    ∃ u w : Coeff m, LinearIndependent ℝ ![u, w] ∧
      (∀ a ∈ p, dotH (v a) u = 0 ∧ dotH (v a) w = 0) ∧
      (∀ b ∈ X, b ∉ p → dotH (v b) w ≠ 0) ∧
      Set.InjOn (pencilRoot v u w) ((X : Set α) \ (p : Set α)) ∧
      ∀ z ∈ X, z ∉ p → u + pencilRoot v u w z • w ≠ 0 ∧
        ∀ a ∈ insert z p, dotH (v a) (u + pencilRoot v u w z • w) = 0 := by
  obtain ⟨u, w, hi, hbase, hslope⟩ := exists_pencil_vectors v hv p X hp
  have hroot (z : α) (hz : z ∈ X) (hzp : z ∉ p) :
      ∀ a ∈ insert z p, dotH (v a) (u + pencilRoot v u w z • w) = 0 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [dotH_pencil_factor v u w _ _ (hslope _ hz hzp), sub_self, zero_mul]
    · simp [dotH_pencil, (hbase a ha).1, (hbase a ha).2]
  refine ⟨u, w, hi, hbase, hslope, ?_, fun z hz hzp => ⟨pencil_ne_zero hi _, hroot z hz hzp⟩⟩
  intro a ha b hb he
  by_contra hab
  have hb' : b ∉ insert a p := fun e => (Finset.mem_insert.mp e).elim (Ne.symm hab) hb.2
  have hcard : (insert b (insert a p)).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem ha.2, hp]
  apply pencil_ne_zero hi (pencilRoot v u w a) (normal_eq_zero_of_full_frame hv hcard ?_)
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · rw [he]
    exact hroot _ hb.1 hb.2 _ (Finset.mem_insert_self _ _)
  · exact hroot a ha.1 ha.2 c hc

end HamCut
