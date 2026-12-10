import FormalConjecturesUtil

/-!
# An upper-shadow bound below a star profile

We order vertices so that the distinguished `s` vertices are the *largest* ones.
The sets meeting them form a terminal segment of colex. For the incidence count
we use only single-vertex extensions that preserve the largest vertex.
-/

namespace Erdos1020.Profile

open Finset
open scoped FinsetFamily

variable {m d : ℕ}

/-- The `j`-sets meeting the final interval starting at `q`. -/
private def star (q : Fin m) (j : ℕ) : Finset (Finset (Fin m)) :=
  univ.powersetCard j \ (Iio q).powersetCard j

private lemma mem_star {q : Fin m} {j : ℕ} {f : Finset (Fin m)} :
    f ∈ star q j ↔ f.card = j ∧ ∃ x ∈ f, q ≤ x := by
  simp only [star, mem_sdiff, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨hf, hn⟩
    obtain ⟨x, hx, hxq⟩ := not_subset.mp (fun h ↦ hn ⟨h, hf⟩)
    exact ⟨hf, x, hx, le_of_not_gt (fun h ↦ hxq (mem_Iio.mpr h))⟩
  · rintro ⟨hf, x, hx, hqx⟩
    exact ⟨hf, fun h ↦ hqx.not_gt (mem_Iio.mp (h.1 hx))⟩

private lemma card_star (q : Fin m) (j : ℕ) :
    (star q j).card = m.choose j - q.val.choose j := by
  rw [star, card_sdiff_of_subset (powersetCard_mono (subset_univ _))]
  simp [card_powersetCard, Fin.card_Iio]

/-- Extensions formed by adding a vertex strictly below some old vertex. -/
private def extensions (f : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  (fᶜ.filter (fun x ↦ ∃ y ∈ f, x < y)).image (fun x ↦ insert x f)

private lemma mem_extensions {f e : Finset (Fin m)} :
    e ∈ extensions f ↔ ∃ x ∉ f, (∃ y ∈ f, x < y) ∧ insert x f = e := by
  simp [extensions, and_assoc]

private lemma card_extensions (f : Finset (Fin m)) (hf : f.Nonempty) :
    (extensions f).card = (f.max' hf).val + 1 - f.card := by
  let c := f.max' hf
  have hc : c ∈ f := f.max'_mem hf
  let D := fᶜ.filter fun x ↦ ∃ y ∈ f, x < y
  have hD : D = Iic c \ f := by
    ext x
    simp only [D, mem_filter, mem_compl, mem_sdiff, mem_Iic]
    constructor
    · rintro ⟨hx, y, hy, hxy⟩
      exact ⟨(hxy.trans_le (f.le_max' y hy)).le, hx⟩
    · rintro ⟨hxc, hx⟩
      exact ⟨hx, c, hc, hxc.lt_of_ne (fun h ↦ hx (h ▸ hc))⟩
  have hi : Set.InjOn (fun x ↦ insert x f) (D : Set (Fin m)) :=
    (insert_inj_on' f).mono (fun _ hx ↦ (mem_filter.mp hx).1)
  change (D.image (fun x ↦ insert x f)).card = _
  rw [card_image_of_injOn hi, hD, card_sdiff_of_subset, Fin.card_Iic]
  exact fun x hx ↦ mem_Iic.mpr (f.le_max' x hx)

/-- In reverse, erase any vertex other than the maximum. -/
private def predecessors (e : Finset (Fin m)) (he : e.Nonempty) : Finset (Finset (Fin m)) :=
  (e.erase (e.max' he)).image e.erase

private lemma card_predecessors (e : Finset (Fin m)) (he : e.Nonempty) :
    (predecessors e he).card = e.card - 1 := by
  rw [predecessors, card_image_of_injOn, card_erase_of_mem (e.max'_mem he)]
  exact e.erase_injOn.mono (erase_subset _ _)

private lemma extensions_iff_predecessors {f e : Finset (Fin m)} (he : e.Nonempty) :
    e ∈ extensions f ↔ f ∈ predecessors e he := by
  rw [mem_extensions, predecessors, mem_image]
  constructor
  · rintro ⟨x, hx, ⟨y, hy, hxy⟩, rfl⟩
    have hle := (insert x f).le_max' y (mem_insert_of_mem hy)
    exact ⟨x, mem_erase.mpr ⟨(hxy.trans_le hle).ne, mem_insert_self _ _⟩, erase_insert hx⟩
  · rintro ⟨x, hx, rfl⟩
    have hlt := e.lt_max'_of_mem_erase_max' he hx
    exact ⟨x, notMem_erase _ _, ⟨e.max' he, mem_erase.mpr ⟨hlt.ne', e.max'_mem he⟩, hlt⟩,
      insert_erase (mem_of_mem_erase hx)⟩

/-- Count the same maximum-preserving incidences on the lower and upper side. -/
private lemma sum_extensions (A T : Finset (Finset (Fin m)))
    (hT : ∀ f ∈ A, extensions f ⊆ T) :
    ∑ f ∈ A, (extensions f).card = ∑ e ∈ T, (A.filter (fun f ↦ e ∈ extensions f)).card := by
  let R := fun f e : Finset (Fin m) ↦ e ∈ extensions f
  calc
    _ = ∑ f ∈ A, (T.bipartiteAbove R f).card := by
      apply sum_congr rfl
      intro f hf
      congr 1
      ext e
      exact ⟨fun he ↦ (mem_bipartiteAbove R).mpr ⟨hT f hf he, he⟩,
        fun he ↦ ((mem_bipartiteAbove R).mp he).2⟩
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R

/-- Each member of the upper shadow has at most `d` maximum-preserving predecessors. -/
private lemma sum_extensions_le {A : Finset (Finset (Fin m))}
    (hA : (A : Set (Finset (Fin m))).Sized d) :
    ∑ f ∈ A, (extensions f).card ≤ (∂⁺ A).card * d := by
  rw [sum_extensions A (∂⁺ A) (by
    intro f hf e he
    obtain ⟨x, hx, _, rfl⟩ := mem_extensions.mp he
    exact insert_mem_upShadow hf hx)]
  calc
    _ ≤ ∑ _e ∈ ∂⁺ A, d := by
      apply sum_le_sum
      intro e he
      have hcard := hA.upShadow he
      have hne : e.Nonempty := card_pos.mp (by omega)
      calc
        _ ≤ (predecessors e hne).card := card_le_card fun f hf ↦
          (extensions_iff_predecessors hne).mp (mem_filter.mp hf).2
        _ = d := by rw [card_predecessors, hcard]; omega
    _ = _ := by simp

/-- For the complete star we have equality: erasing a nonmaximum vertex preserves
membership in the star. -/
private lemma sum_extensions_star (q : Fin m) (d : ℕ) :
    ∑ f ∈ star q d, (extensions f).card = (star q (d + 1)).card * d := by
  rw [sum_extensions (star q d) (star q (d + 1)) (by
    intro f hf e he
    obtain ⟨hcard, y, hy, hqy⟩ := mem_star.mp hf
    obtain ⟨x, hx, _, rfl⟩ := mem_extensions.mp he
    exact mem_star.mpr ⟨by rw [card_insert_of_notMem hx, hcard], y, mem_insert_of_mem hy, hqy⟩)]
  calc
    _ = ∑ _e ∈ star q (d + 1), d := by
      apply sum_congr rfl
      intro e he
      obtain ⟨hcard, y, hy, hqy⟩ := mem_star.mp he
      have hne : e.Nonempty := ⟨y, hy⟩
      have hset : ((star q d).filter (fun f ↦ e ∈ extensions f)) = predecessors e hne := by
        ext f
        rw [mem_filter, extensions_iff_predecessors hne, and_iff_right_iff_imp]
        intro hf
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
        apply mem_star.mpr
        refine ⟨by rw [card_erase_of_mem (mem_of_mem_erase hx), hcard]; omega, e.max' hne,
          mem_erase.mpr ⟨(mem_erase.mp hx).1.symm, e.max'_mem hne⟩, hqy.trans (e.le_max' y hy)⟩
      rw [hset, card_predecessors, hcard]; omega
    _ = _ := by simp

/-- Take the `k` heaviest elements of a finite set (ties are immaterial). -/
private lemma exists_top_subset {α β : Type*} [LinearOrder β]
    (S : Finset α) (w : α → β) {k : ℕ} (hk : k ≤ S.card) :
    ∃ A ⊆ S, A.card = k ∧ ∀ a ∈ A, ∀ b ∈ S, b ∉ A → w b ≤ w a := by
  classical
  induction k with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    obtain ⟨A, hAS, hA, htop⟩ := ih (by omega)
    obtain ⟨c, hc, hmax⟩ := (S \ A).exists_max_image w (sdiff_nonempty_of_card_lt_card (by omega))
    obtain ⟨hcS, hcA⟩ := mem_sdiff.mp hc
    refine ⟨insert c A, insert_subset hcS hAS, by rw [card_insert_of_notMem hcA, hA], ?_⟩
    intro a ha b hb hbA
    have hnot : b ∉ A := fun h ↦ hbA (mem_insert_of_mem h)
    rcases mem_insert.mp ha with rfl | ha
    · exact hmax b (mem_sdiff.mpr ⟨hb, hnot⟩)
    · exact htop a ha b hb hnot

/-- A terminal part has at least the overall average if its weights are no smaller
than all omitted weights. This version uses no division. -/
private lemma sum_top_subset {α : Type*} {A S : Finset α} (hAS : A ⊆ S) (w : α → ℕ)
    (h : ∀ a ∈ A, ∀ b ∈ S, b ∉ A → w b ≤ w a) :
    A.card * (∑ b ∈ S, w b) ≤ S.card * (∑ a ∈ A, w a) := by
  classical
  have hh : A.card * (∑ b ∈ S \ A, w b) ≤ (S \ A).card * (∑ a ∈ A, w a) := by
    calc
      _ = ∑ _a ∈ A, ∑ b ∈ S \ A, w b := by simp
      _ ≤ ∑ a ∈ A, ∑ _b ∈ S \ A, w a :=
        sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ h a ha b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2
      _ = _ := by simp [mul_sum]
  rw [← sum_sdiff hAS, ← card_sdiff_add_card_eq_card hAS, Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_right hh _

private lemma compl_colex_lt {f g : Finset (Fin m)} (h : toColex f < toColex g) :
    toColex gᶜ < toColex fᶜ := by
  rw [Colex.toColex_lt_toColex_iff_exists_forall_lt] at h ⊢
  simp only [mem_compl, not_not]
  obtain ⟨x, hxg, hxf, hx⟩ := h
  exact ⟨x, hxf, hxg, fun b hbg hbf ↦ hx b hbf hbg⟩

private lemma star_closed_upwards {q : Fin m} {a b : Finset (Fin m)}
    (ha : a ∈ star q d) (hb : b.card = d) (h : toColex a ≤ toColex b) : b ∈ star q d := by
  obtain ⟨_, x, hx, hqx⟩ := mem_star.mp ha
  refine mem_star.mpr ⟨hb, ?_⟩
  by_contra! hnot
  exact hqx.not_gt (Colex.forall_lt_mono h hnot x hx)

/-- A terminal colex segment *in the star* is still terminal on the whole level;
complementation turns this into the initial segment needed by Kruskal–Katona. -/
private lemma isInitSeg_compls {q : Fin m} {A : Finset (Finset (Fin m))} (hdm : d ≤ m)
    (hAS : A ⊆ star q d)
    (htop : ∀ a ∈ A, ∀ b ∈ star q d, b ∉ A → toColex b ≤ toColex a) :
    Colex.IsInitSeg Aᶜˢ (m - d) := by
  have hsize : (A : Set (Finset (Fin m))).Sized d := fun _ ha ↦ (mem_star.mp (hAS ha)).1
  refine ⟨by simpa using hsize.compls, ?_⟩
  rintro a b ha ⟨hlt, hcard⟩
  have ha' := mem_compls.mp ha
  have hlt' := compl_colex_lt hlt
  have hb : (bᶜ : Finset (Fin m)).card = d := by rw [card_compl, Fintype.card_fin, hcard]; omega
  have hbS := star_closed_upwards (hAS ha') hb hlt'.le
  apply mem_compls.mpr
  by_contra hnot
  exact hlt'.not_ge (htop _ ha' _ hbS hnot)

private lemma extensions_card_mono {q : Fin m} {a b : Finset (Fin m)}
    (ha : a ∈ star q d) (hb : b ∈ star q d) (h : toColex b ≤ toColex a) :
    (extensions b).card ≤ (extensions a).card := by
  obtain ⟨hca, x, hx, _⟩ := mem_star.mp ha
  obtain ⟨hcb, y, hy, _⟩ := mem_star.mp hb
  have hm : b.max' ⟨y, hy⟩ ≤ a.max' ⟨x, hx⟩ :=
    b.max'_le _ _ (Colex.forall_le_mono h (fun z hz ↦ a.le_max' z hz))
  rw [card_extensions b ⟨y, hy⟩, card_extensions a ⟨x, hx⟩, hca, hcb]
  exact Nat.sub_le_sub_right (Nat.succ_le_succ hm) d

private lemma profile_of_terminal {q : Fin m} {A : Finset (Finset (Fin m))} (hd : 1 ≤ d)
    (hAS : A ⊆ star q d) (htop : ∀ a ∈ A, ∀ b ∈ star q d, b ∉ A → toColex b ≤ toColex a) :
    A.card * (star q (d + 1)).card ≤ (star q d).card * (∂⁺ A).card := by
  have h := sum_top_subset hAS (fun f ↦ (extensions f).card) (fun a ha b hb hnot ↦
    extensions_card_mono (hAS ha) hb (htop a ha b hb hnot))
  rw [sum_extensions_star] at h
  have hsize : (A : Set (Finset (Fin m))).Sized d := fun _ hf ↦ (mem_star.mp (hAS hf)).1
  apply Nat.le_of_mul_le_mul_right (c := d) _ hd
  simpa only [Nat.mul_assoc] using h.trans (Nat.mul_le_mul_left _ (sum_extensions_le hsize))

/-- Below the `s`-star size at level `d`, the upper shadow grows at least as fast
as the star. The statement uses natural-number products, so no division or
nonvanishing assumptions on binomial coefficients are needed. -/
theorem upperShadow_profile {m d s : ℕ} (F : Finset (Finset (Fin m)))
    (hd : 1 ≤ d) (hdm : d + 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    (hF : (F : Set (Finset (Fin m))).Sized d)
    (hcard : F.card ≤ m.choose d - (m - s).choose d) :
    F.card * (m.choose (d + 1) - (m - s).choose (d + 1)) ≤
      (∂⁺ F).card * (m.choose d - (m - s).choose d) := by
  let q : Fin m := ⟨m - s, by omega⟩
  have hbound : F.card ≤ (star q d).card := by simpa only [card_star] using hcard
  obtain ⟨A, hAS, hcA, htop⟩ := exists_top_subset (star q d) toColex hbound
  have hinit := isInitSeg_compls (by omega : d ≤ m) hAS htop
  have hcomp : (Fᶜˢ : Set (Finset (Fin m))).Sized (m - d) := by simpa using hF.compls
  have hshadow : (∂⁺ A).card ≤ (∂⁺ F).card := by
    have hKK := kruskal_katona hcomp (by simp [hcA] : Aᶜˢ.card ≤ Fᶜˢ.card) hinit
    simpa only [shadow_compls, card_compls] using hKK
  have h := (profile_of_terminal hd hAS htop).trans (Nat.mul_le_mul_left _ hshadow)
  rw [hcA, card_star, card_star, Nat.mul_comm _ (∂⁺ F).card] at h
  exact h

/-- On a uniform family the mathlib upper shadow is exactly the next-level
filter by containment used in the combinatorial formulation. -/
theorem upShadow_eq_filter (F : Finset (Finset (Fin m)))
    (hF : (F : Set (Finset (Fin m))).Sized d) :
    ∂⁺ F = (univ.powersetCard (d + 1)).filter (fun e ↦ ∃ f ∈ F, f ⊆ e) := by
  ext e
  rw [mem_filter, mem_powersetCard, mem_upShadow_iff_exists_mem_card_add_one]
  simp only [subset_univ, true_and]
  constructor
  · rintro ⟨f, hf, hfe, he⟩
    exact ⟨by rw [he, hF hf], f, hf, hfe⟩
  · rintro ⟨he, f, hf, hfe⟩
    exact ⟨f, hf, hfe, by rw [he, hF hf]⟩

end Erdos1020.Profile
