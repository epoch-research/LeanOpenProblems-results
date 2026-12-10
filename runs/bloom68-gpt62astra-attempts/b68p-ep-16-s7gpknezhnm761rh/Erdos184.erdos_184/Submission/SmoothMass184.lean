import Submission.Scene184

/-! Mass bounds and monotonicity for the atoms of a smoothing class. A singleton
right side in an *already present* key is unchanged when the hub set grows. -/
namespace EG184.Smoothing

set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} (J : Scene V t)

theorem key_inl {H : Finset V} {c d : Finset V} :
    (c, Sum.inl d) ∈ J.keys H ↔ c ∈ J.cl ∧ d ∈ J.cl := by
  simp [Scene.keys]

theorem key_inr {H : Finset V} {c : Finset V} {y : V} :
    (c, Sum.inr y) ∈ J.keys H ↔ c ∈ J.cl ∧ y ∈ H := by
  simp [Scene.keys]

theorem keys_mono {H H' : Finset V} (h : H ⊆ H') : J.keys H ⊆ J.keys H' := by
  rintro ⟨c, d | y⟩ hk
  · exact (key_inl J).mpr ((key_inl J).mp hk)
  · exact (key_inr J).mpr ⟨((key_inr J).mp hk).1, h ((key_inr J).mp hk).2⟩

theorem ordinary_initial {H : Finset V} {k : Key V} (hk : k ∈ J.keys H)
    (ho : ordinary k.2) : k ∈ J.keys ∅ := by
  rcases k with ⟨c, d | y⟩
  · exact (key_inl J).mpr ((key_inl J).mp hk)
  · exact ho.elim

theorem right_antitone {H H' : Finset V} {k : Key V} (h : H ⊆ H') (hk : k ∈ J.keys H) :
    Scene.right H' k.2 ⊆ Scene.right H k.2 := by
  rcases k with ⟨c, d | y⟩
  · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h
  · have hy : y ∈ H := ((key_inr J).mp hk).2
    simp [Scene.right, hy, h hy]

theorem atoms_antitone {Z Z' H H' : Finset V} {k : Key V} (hz : Z ⊆ Z') (hh : H ⊆ H')
    (hk : k ∈ J.keys H) : J.atoms Z' H' k ⊆ J.atoms Z H k := by
  apply Finset.filter_subset_filter
  exact Finset.product_subset_product (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hz)
    (Finset.product_subset_product (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hz)
      (right_antitone J hh hk))

theorem atom_spec {Z H : Finset V} {k : Key V} {a : Tri V} : a ∈ J.atoms Z H k ↔
    (a.1 ∈ k.1 \ Z ∧ a.2.1 ∈ J.U \ Z ∧ a.2.2 ∈ Scene.right H k.2) ∧
      k.2 ≠ Sum.inl k.1 ∧ s(a.1, a.2.1) ∈ J.E ∧ s(a.2.1, a.2.2) ∈ J.E := by
  simp only [Scene.atoms, Finset.mem_filter, Finset.mem_product]

theorem atom_on {Z H : Finset V} {k : Key V} {a : Tri V} (ha : a ∈ J.atoms Z H k) :
    a.1 ∈ J.U ∧ a.2.1 ∈ J.U ∧ a.2.2 ∈ J.U := by
  obtain ⟨_, _, he, he'⟩ := (atom_spec J).mp ha
  exact ⟨(J.onE _ _ he).1, (J.onE _ _ he').1, (J.onE _ _ he').2.1⟩

theorem wt_nonneg (a : Tri V) : 0 ≤ J.wt a := inv_nonneg.mpr (Nat.cast_nonneg _)

theorem mass_nonneg (B : Finset (Tri V)) : 0 ≤ J.mass B :=
  Finset.sum_nonneg fun a _ => wt_nonneg J a

theorem mass_mono {A B : Finset (Tri V)} (h : A ⊆ B) : J.mass A ≤ J.mass B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _ => wt_nonneg J a)

theorem W_upper (Z H : Finset V) (k : Key V) : J.W Z H k ≤ (2*(t : ℝ)^1000)^3 := by
  have hw (a : Tri V) : J.wt a ≤ 1 := by
    by_cases h : J.d a.2.1 = 0
    · simp [Scene.wt, h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h))
  have hsub : J.atoms Z H k ⊆ J.U ×ˢ (J.U ×ˢ J.U) := by
    intro a ha; simpa only [Finset.mem_product] using atom_on J ha
  have hc : (J.atoms Z H k).card ≤ (2*t^1000)^3 := calc
    _ ≤ _ := Finset.card_le_card hsub
    _ = J.U.card ^ 3 := by simp only [Finset.card_product]; ring
    _ ≤ _ := Nat.pow_le_pow_left J.hi _
  calc
    J.W Z H k ≤ ∑ _a ∈ J.atoms Z H k, (1 : ℝ) := Finset.sum_le_sum fun a _ => hw a
    _ = ((J.atoms Z H k).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hc

theorem W_lower {Z H : Finset V} {k : Key V} (hw : 0 < J.W Z H k) :
    (2*(t : ℝ)^1000)⁻¹ ≤ J.W Z H k := by
  obtain ⟨a, ha, hpos⟩ := (Finset.sum_pos_iff_of_nonneg
    (s := J.atoms Z H k) (fun a _ => wt_nonneg J a)).mp hw
  have hle : J.d a.2.1 ≤ 2*t^1000 := (Finset.card_le_card
    ((Finset.filter_subset _ _).trans J.core_sub)).trans J.hi
  have hd : 0 < (J.d a.2.1 : ℝ) := inv_pos.mp hpos
  exact (inv_anti₀ hd (by exact_mod_cast hle)).trans
    (Finset.single_le_sum (fun x _ => wt_nonneg J x) ha)

/-- The new atom set is contained in the complement of the entire charged fiber. -/
theorem mass_loss {A B : Finset (Tri V)} (P : Tri V → Prop) (h : B ⊆ A)
    (avoid : ∀ a ∈ B, ¬P a) : J.mass B + J.mass (A.filter P) ≤ J.mass A := by
  have hb : B ⊆ A.filter (fun a => ¬P a) := fun a ha => Finset.mem_filter.mpr ⟨h ha, avoid a ha⟩
  calc
    _ ≤ J.mass (A.filter (fun a => ¬P a)) + J.mass (A.filter P) :=
      add_le_add_left (mass_mono J hb) _
    _ = _ := by rw [add_comm]; exact Finset.sum_filter_add_sum_filter_not A P J.wt

end EG184.Smoothing
