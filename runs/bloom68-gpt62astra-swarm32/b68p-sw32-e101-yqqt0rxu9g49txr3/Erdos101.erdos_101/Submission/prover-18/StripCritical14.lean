import Mathlib

/-!
# A critical square for two oppositely colored roots of the integer lattice

All estimates here are deterministic finite counts. In particular, a bound on bad
sites is an input at the two roots, not a consequence of a limiting density.
The closed squares are definitionally the same as `Erdos101.StripLattice.box`;
this file can also be used without importing that module.
-/

namespace Crit14

abbrev Site := ℤ × ℤ

def axis (z : ℤ) (r : ℕ) : Finset ℤ :=
  letI : Preorder ℤ := Int.instLinearOrder.toPreorder
  Finset.Icc (z - r) (z + r)

def box (c : Site) (r : ℕ) : Finset Site := axis c.1 r ×ˢ axis c.2 r

@[simp] theorem mem_axis {t z : ℤ} {r : ℕ} : t ∈ axis z r ↔ |t - z| ≤ (r : ℤ) := by
  simp only [axis, Finset.mem_Icc, abs_le]
  omega

@[simp] theorem card_axis (z : ℤ) (r : ℕ) : (axis z r).card = 2 * r + 1 := by
  rw [axis, Int.card_Icc]
  omega

@[simp] theorem mem_box {x c : Site} {r : ℕ} :
    x ∈ box c r ↔ |x.1 - c.1| ≤ (r : ℤ) ∧ |x.2 - c.2| ≤ (r : ℤ) := by
  simp only [box, Finset.mem_product, mem_axis]

@[simp] theorem card_box (c : Site) (r : ℕ) : (box c r).card = (2 * r + 1) ^ 2 := by
  simp [box, pow_two]

theorem box_mono (c : Site) {r R : ℕ} (h : r ≤ R) : box c r ⊆ box c R := by
  intro x hx
  have h' : (r : ℤ) ≤ R := by exact_mod_cast h
  exact mem_box.mpr ⟨((mem_box.mp hx).1).trans h', ((mem_box.mp hx).2).trans h'⟩

theorem mem_box_comm {c d : Site} {k : ℕ} : c ∈ box d k ↔ d ∈ box c k := by
  simp only [mem_box, abs_sub_comm c.1 d.1, abs_sub_comm c.2 d.2]

def offset (c d : Site) : ℕ := max (c.1 - d.1).natAbs (c.2 - d.2).natAbs

theorem mem_box_offset (c d : Site) : c ∈ box d (offset c d) := by
  simp only [mem_box, offset, Nat.cast_max, Int.natCast_natAbs]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem inner_box_subset {c d : Site} {k R : ℕ} (hc : c ∈ box d k) (hk : k ≤ R) :
    box c (R - k) ⊆ box d R := by
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_box.mp hx
  obtain ⟨hc₁, hc₂⟩ := mem_box.mp hc
  apply mem_box.mpr
  simpa only [Nat.cast_sub hk, sub_add_cancel] using
    And.intro ((abs_sub_le x.1 c.1 d.1).trans (add_le_add hx₁ hc₁))
      ((abs_sub_le x.2 c.2 d.2).trans (add_le_add hx₂ hc₂))

theorem box_sdiff_card_le_rim {c d : Site} {k R : ℕ} (hc : c ∈ box d k) (hk : k ≤ R) :
    (box c R \ box d R).card ≤ (2 * R + 1) ^ 2 - (2 * (R - k) + 1) ^ 2 := by
  calc
    _ ≤ (box c R \ box c (R - k)).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff_right _ (inner_box_subset hc hk))
    _ = _ := by rw [Finset.card_sdiff_of_subset (box_mono c (Nat.sub_le ..)), card_box, card_box]

theorem box_sdiff_card_le {c d : Site} {k R : ℕ} (hc : c ∈ box d k) (hk : k ≤ R) :
    (box c R \ box d R).card ≤ 4 * k * (2 * R + 1) := by
  refine (box_sdiff_card_le_rim hc hk).trans (Nat.sub_le_iff_le_add.mpr ?_)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  nlinarith

/-! ## Counting a completely arbitrary set of sites -/

noncomputable section

def area (r : ℕ) : ℝ := (2 * (r : ℝ) + 1) ^ 2

theorem area_pos (r : ℕ) : 0 < area r := by unfold area; positivity

@[simp] theorem cast_card_box (c : Site) (r : ℕ) : ((box c r).card : ℝ) = area r := by
  simp [area]

def sites (A : Set Site) (c : Site) (r : ℕ) : Finset Site := by
  classical exact (box c r).filter (· ∈ A)

@[simp] theorem mem_sites {A : Set Site} {c x : Site} {r : ℕ} :
    x ∈ sites A c r ↔ x ∈ box c r ∧ x ∈ A := by classical exact Finset.mem_filter

def mass (A : Set Site) (c : Site) (r : ℕ) : ℝ := (sites A c r).card

def density (A : Set Site) (c : Site) (r : ℕ) : ℝ := mass A c r / area r

theorem le_density_iff {a : ℝ} {A : Set Site} {c : Site} {r : ℕ} :
    a ≤ density A c r ↔ a * area r ≤ mass A c r := le_div_iff₀ (area_pos r)

theorem density_le_iff {a : ℝ} {A : Set Site} {c : Site} {r : ℕ} :
    density A c r ≤ a ↔ mass A c r ≤ a * area r := div_le_iff₀ (area_pos r)

theorem density_eq_one_of_forall {A : Set Site} {c : Site} {r : ℕ}
    (h : ∀ x ∈ box c r, x ∈ A) : density A c r = 1 := by
  have he : sites A c r = box c r := by ext x; exact ⟨fun hx => (mem_sites.mp hx).1,
    fun hx => mem_sites.mpr ⟨hx, h x hx⟩⟩
  rw [density, mass, he, cast_card_box, div_self (area_pos r).ne']

theorem mass_mono_radius (A : Set Site) (c : Site) {r R : ℕ} (h : r ≤ R) :
    mass A c r ≤ mass A c R := by
  apply Nat.cast_le.mpr ∘ Finset.card_le_card
  intro x hx
  exact mem_sites.mpr ⟨box_mono c h (mem_sites.mp hx).1, (mem_sites.mp hx).2⟩

theorem density_mono {A B : Set Site} (h : A ⊆ B) (c : Site) (r : ℕ) :
    density A c r ≤ density B c r := by
  apply div_le_div_of_nonneg_right _ (area_pos r).le
  apply Nat.cast_le.mpr ∘ Finset.card_le_card
  intro x hx
  exact mem_sites.mpr ⟨(mem_sites.mp hx).1, h (mem_sites.mp hx).2⟩

theorem mass_add_mass_compl (A : Set Site) (c : Site) (r : ℕ) :
    mass A c r + mass Aᶜ c r = area r := by
  classical
  have h : (sites A c r).card + (sites Aᶜ c r).card = (box c r).card :=
    @Finset.card_filter_add_card_filter_not Site (box c r) (· ∈ A)
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
  rw [← cast_card_box c r]
  unfold mass
  exact_mod_cast h

@[simp] theorem density_compl (A : Set Site) (c : Site) (r : ℕ) :
    density Aᶜ c r = 1 - density A c r := by
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm, density, density, ← add_div, mass_add_mass_compl, div_self (area_pos r).ne']

theorem density_le_add_of_subset_union {A P B : Set Site} (h : A ⊆ P ∪ B) (c : Site) (r : ℕ) :
    density A c r ≤ density P c r + density B c r := by
  have hsub : sites A c r ⊆ sites P c r ∪ sites B c r := by
    intro x hx
    obtain ⟨hw, hx⟩ := mem_sites.mp hx
    exact Finset.mem_union.mpr ((h hx).imp (fun hp => mem_sites.mpr ⟨hw, hp⟩)
      (fun hb => mem_sites.mpr ⟨hw, hb⟩))
  simp only [density, ← add_div]
  apply div_le_div_of_nonneg_right _ (area_pos r).le
  unfold mass
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem mass_le_rim_add_mass (A : Set Site) {c d : Site} {k R : ℕ}
    (hc : c ∈ box d k) (hk : k ≤ R) :
    mass A c R ≤ 4 * (k : ℝ) * (2 * (R : ℝ) + 1) + mass A d R := by
  have hsub : sites A c R \ sites A d R ⊆ box c R \ box d R := by
    intro x hx
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hw, ha⟩ := mem_sites.mp hx
    exact Finset.mem_sdiff.mpr ⟨hw, fun hd => hn (mem_sites.mpr ⟨hd, ha⟩)⟩
  have h := (Finset.card_le_card hsub).trans (box_sdiff_card_le hc hk)
  unfold mass
  exact_mod_cast (Finset.card_le_card_sdiff_add_card.trans (add_le_add h (le_refl (sites A d R).card)))

theorem density_diff_le (A : Set Site) {c d : Site} {k R : ℕ}
    (hc : c ∈ box d k) (hk : k ≤ R) :
    |density A c R - density A d R| ≤ 4 * (k : ℝ) / (2 * (R : ℝ) + 1) := by
  have hm : |mass A c R - mass A d R| ≤ 4 * (k : ℝ) * (2 * (R : ℝ) + 1) := by
    apply abs_le.mpr
    constructor
    · linarith [mass_le_rim_add_mass A (mem_box_comm.mp hc) hk]
    · linarith [mass_le_rim_add_mass A hc hk]
  rw [density, density, ← sub_div, abs_div, abs_of_pos (area_pos R)]
  calc
    _ ≤ (4 * (k : ℝ) * (2 * (R : ℝ) + 1)) / area R :=
      div_le_div_of_nonneg_right hm (area_pos R).le
    _ = _ := by rw [area, pow_two]; exact mul_div_mul_right _ _ (by positivity)

theorem density_diff_le_half (A : Set Site) (c d : Site) {R : ℕ} (h : 4 * offset c d ≤ R) :
    |density A c R - density A d R| ≤ 1 / 2 := by
  apply (density_diff_le A (mem_box_offset c d) (show offset c d ≤ R by omega)).trans
  apply (div_le_iff₀ (by positivity)).mpr
  have h' : 4 * (offset c d : ℝ) ≤ R := by exact_mod_cast h
  linarith

/-! ## Dyadic threshold crossing -/

theorem area_double_le (r : ℕ) : area (2 * r) ≤ 4 * area r := by
  simp only [area, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

theorem density_le_four_mul_double (A : Set Site) (c : Site) (r : ℕ) :
    density A c r ≤ 4 * density A c (2 * r) := by
  simp only [density, ← mul_div_assoc, div_le_div_iff₀ (area_pos r) (area_pos (2 * r))]
  calc
    _ ≤ mass A c r * (4 * area r) :=
      mul_le_mul_of_nonneg_left (area_double_le r) (Nat.cast_nonneg _)
    _ = (4 * mass A c r) * area r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mass_mono_radius A c (show r ≤ 2 * r by omega)) (by norm_num))
      (area_pos r).le

theorem exists_dyadic_crossing (A : Set Site) (c : Site) {r0 N : ℕ}
    (h0 : 1 / 8 ≤ density A c r0) (hN : density A c (2 ^ N * r0) ≤ 7 / 8) :
    ∃ n ≤ N, 1 / 8 ≤ density A c (2 ^ n * r0) ∧ density A c (2 ^ n * r0) ≤ 7 / 8 := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simpa using h0, hN⟩
  | succ N ih =>
    by_cases h : density A c (2 ^ N * r0) ≤ 7 / 8
    · obtain ⟨n, hn, hlo, hhi⟩ := ih h
      exact ⟨n, hn.trans (Nat.le_succ _), hlo, hhi⟩
    · have hd := density_le_four_mul_double A c (2 ^ N * r0)
      rw [show 2 * (2 ^ N * r0) = 2 ^ (N + 1) * r0 by rw [pow_succ]; ring] at hd
      exact ⟨N + 1, le_rfl, by linarith, hN⟩

theorem exists_mixed_dyadic_le (A : Set Site) (c d : Site) {r0 N : ℕ}
    (hc : 1 / 8 ≤ density A c r0) (hd : density A d r0 ≤ 7 / 8)
    (hR : 4 * offset c d ≤ 2 ^ N * r0) :
    ∃ e n, (e = c ∨ e = d) ∧ n ≤ N ∧
      1 / 8 ≤ density A e (2 ^ n * r0) ∧ density A e (2 ^ n * r0) ≤ 7 / 8 := by
  by_cases h : density A c (2 ^ N * r0) ≤ 7 / 8
  · obtain ⟨n, hn, hlo, hhi⟩ := exists_dyadic_crossing A c hc h
    exact ⟨c, n, Or.inl rfl, hn, hlo, hhi⟩
  · have hcomp0 : 1 / 8 ≤ density Aᶜ d r0 := by rw [density_compl]; linarith
    have hcompN : density Aᶜ d (2 ^ N * r0) ≤ 7 / 8 := by
      rw [density_compl]
      linarith [(abs_le.mp (density_diff_le_half A c d hR)).2]
    obtain ⟨n, hn, hlo, hhi⟩ := exists_dyadic_crossing Aᶜ d hcomp0 hcompN
    rw [density_compl] at hlo hhi
    exact ⟨d, n, Or.inr rfl, hn, by linarith, by linarith⟩

private theorem dyadic_bracket {r0 : ℕ} (hr0 : 0 < r0) (H : ℕ) :
    ∃ N : ℕ, H ≤ 2 ^ N * r0 ∧ 2 ^ N * r0 ≤ max r0 (2 * H) := by
  have hex : ∃ N : ℕ, H ≤ 2 ^ N * r0 :=
    ⟨H, H.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hr0)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hN : Nat.find hex with
  | zero => simp
  | succ n =>
    have hp := Nat.find_min hex (show n < Nat.find hex by omega)
    change ¬ H ≤ 2 ^ n * r0 at hp
    rw [show 2 ^ (n + 1) * r0 = 2 * (2 ^ n * r0) by rw [pow_succ]; ring]
    omega

theorem exists_mixed_bounded (A : Set Site) (c d : Site) {r0 : ℕ} (hr0 : 0 < r0)
    (hc : 1 / 8 ≤ density A c r0) (hd : density A d r0 ≤ 7 / 8) :
    ∃ e n, (e = c ∨ e = d) ∧ 2 ^ n * r0 ≤ max r0 (8 * offset c d) ∧
      1 / 8 ≤ density A e (2 ^ n * r0) ∧ density A e (2 ^ n * r0) ≤ 7 / 8 := by
  obtain ⟨N, hR, hmax⟩ := dyadic_bracket hr0 (4 * offset c d)
  obtain ⟨e, n, he, hn, hlo, hhi⟩ := exists_mixed_dyadic_le A c d hc hd hR
  have hpow := Nat.mul_le_mul_right r0 (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  exact ⟨e, n, he, by omega, hlo, hhi⟩

theorem exists_mixed (A : Set Site) (c d : Site) {r0 : ℕ} (hr0 : 0 < r0)
    (hc : 9 / 10 ≤ density A c r0) (hd : density A d r0 ≤ 1 / 10) :
    ∃ e R, (e = c ∨ e = d) ∧ r0 ≤ R ∧ 1 / 8 ≤ density A e R ∧ density A e R ≤ 7 / 8 := by
  obtain ⟨e, n, he, _, hlo, hhi⟩ := exists_mixed_bounded A c d hr0 (by linarith) (by linarith)
  exact ⟨e, 2 ^ n * r0, he, Nat.le_mul_of_pos_left _ (by positivity), hlo, hhi⟩

/-! ## Removing the bad sites -/

def SparseAtRoots (B : Set Site) (c d : Site) (r0 : ℕ) (ε : ℝ) : Prop :=
  ∀ e, e = c ∨ e = d → ∀ R, r0 ≤ R → density B e R ≤ ε

theorem sparseAtRoots_iff_mass {B : Set Site} {c d : Site} {r0 : ℕ} {ε : ℝ} :
    SparseAtRoots B c d r0 ε ↔
      ∀ e, e = c ∨ e = d → ∀ R, r0 ≤ R → mass B e R ≤ ε * area R := by
  simp only [SparseAtRoots, density_le_iff]

theorem exists_good_counts_of_cover (T P M B : Set Site) (c d : Site) {r0 : ℕ} {ε : ℝ}
    (hr0 : 0 < r0) (hc : 9 / 10 ≤ density T c r0) (hd : density T d r0 ≤ 1 / 10)
    (hP : T ⊆ P ∪ B) (hM : Tᶜ ⊆ M ∪ B) (hbad : SparseAtRoots B c d r0 ε) :
    ∃ e R, (e = c ∨ e = d) ∧ r0 ≤ R ∧
      (1 / 8 - ε) * area R ≤ mass P e R ∧ (1 / 8 - ε) * area R ≤ mass M e R := by
  obtain ⟨e, R, he, hR, hlo, hhi⟩ := exists_mixed T c d hr0 hc hd
  have hb := hbad e he R hR
  have hp := density_le_add_of_subset_union hP e R
  have hm := density_le_add_of_subset_union hM e R
  rw [density_compl] at hm
  exact ⟨e, R, he, hR, le_density_iff.mp (by linarith), le_density_iff.mp (by linarith)⟩

theorem exists_good_sign_counts (P M B : Set Site) (c d : Site) {r0 : ℕ} (hr0 : 0 < r0)
    (hdis : Disjoint P M) (hcover : (P ∪ M)ᶜ ⊆ B)
    (hc : 9 / 10 * area r0 ≤ mass P c r0) (hd : 9 / 10 * area r0 ≤ mass M d r0)
    (hbad : ∀ e, e = c ∨ e = d → ∀ R, r0 ≤ R → mass B e R ≤ area R / 100) :
    ∃ e R, (e = c ∨ e = d) ∧ r0 ≤ R ∧ area R / 10 ≤ mass P e R ∧ area R / 10 ≤ mass M e R := by
  have hPd := density_mono (Set.subset_compl_iff_disjoint_right.mpr hdis) d r0
  rw [density_compl] at hPd
  have hM : Pᶜ ⊆ M ∪ B := by
    intro x hnotP
    by_cases hx : x ∈ M
    · exact Or.inl hx
    · exact Or.inr (hcover (show x ∈ (P ∪ M)ᶜ from fun h => h.elim hnotP hx))
  have hb : SparseAtRoots B c d r0 (1 / 100) := by
    apply sparseAtRoots_iff_mass.mpr
    intro e he R hR
    linarith [hbad e he R hR]
  obtain ⟨e, R, he, hR, hp, hm⟩ := exists_good_counts_of_cover P P M B c d hr0
    (le_density_iff.mpr hc) (by linarith [le_density_iff.mpr hd]) Set.subset_union_left hM hb
  exact ⟨e, R, he, hR, by linarith [area_pos R], by linarith [area_pos R]⟩

theorem exists_good_sign_counts_of_pure (P M B : Set Site) (c d : Site) {r0 : ℕ} (hr0 : 0 < r0)
    (hdis : Disjoint P M) (hcover : (P ∪ M)ᶜ ⊆ B)
    (hc : ∀ x ∈ box c r0, x ∉ B → x ∈ P) (hd : ∀ x ∈ box d r0, x ∉ B → x ∈ M)
    (hbad : ∀ e, e = c ∨ e = d → ∀ R, r0 ≤ R → mass B e R ≤ area R / 100) :
    ∃ e R, (e = c ∨ e = d) ∧ r0 ≤ R ∧ area R / 10 ≤ mass P e R ∧ area R / 10 ≤ mass M e R := by
  have pure {S : Set Site} {e : Site} (he : e = c ∨ e = d) (hs : ∀ x ∈ box e r0, x ∉ B → x ∈ S) :
      9 / 10 * area r0 ≤ mass S e r0 := by
    have hall : density (S ∪ B) e r0 = 1 := by
      apply density_eq_one_of_forall
      intro x hx
      by_cases hb : x ∈ B
      · exact Or.inr hb
      · exact Or.inl (hs x hx hb)
    have hadd := density_le_add_of_subset_union (Set.Subset.rfl (s := S ∪ B)) e r0
    have hb : density B e r0 ≤ 1 / 100 := density_le_iff.mpr (by linarith [hbad e he r0 le_rfl])
    exact le_density_iff.mp (by linarith : 9 / 10 ≤ density S e r0)
  exact exists_good_sign_counts P M B c d hr0 hdis hcover (pure (Or.inl rfl) hc)
    (pure (Or.inr rfl) hd) hbad

end
end Crit14
