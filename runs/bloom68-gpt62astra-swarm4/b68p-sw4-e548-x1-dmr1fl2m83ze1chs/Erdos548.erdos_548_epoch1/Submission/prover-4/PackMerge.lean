import Submission.PackDefs

/-! Merging two compatible deletion laws by coupling their fibers over the common deletion. -/

open SimpleGraph
open scoped BigOperators

namespace Erdos548.Pack

variable {V W : Type*}

/-- The coordinates other than the two positions being coupled. -/
private abbrev Rest (a b : V) (W : Type*) := {i : V // i ≠ a ∧ i ≠ b} → W

private def restrict₂ (a b : V) (f : V → W) : Rest a b W := fun i => f i

variable [DecidableEq V] {a b : V}

private def fill₂ (g : Rest a b W) (x y : W) (i : V) : W :=
  if ha : i = a then x else if hb : i = b then y else g ⟨i, ha, hb⟩

@[simp] private theorem fill₂_left (g : Rest a b W) (x y : W) : fill₂ g x y a = x := by
  simp [fill₂]

@[simp] private theorem fill₂_right (hab : a ≠ b) (g : Rest a b W) (x y : W) :
    fill₂ g x y b = y := by
  simp [fill₂, hab.symm]

@[simp] private theorem restrict₂_fill₂ (g : Rest a b W) (x y : W) :
    restrict₂ a b (fill₂ g x y) = g := by
  funext i; simp [restrict₂, fill₂, i.property.1, i.property.2]

@[simp] private theorem fill₂_restrict₂ (f : V → W) :
    fill₂ (restrict₂ a b f) (f a) (f b) = f := by
  funext i
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [fill₂, restrict₂]

@[simp] private theorem update_fill₂_left (g : Rest a b W) (x y u : W) :
    Function.update (fill₂ g x y) a u = fill₂ g u y := by
  funext i; by_cases h : i = a <;> simp [fill₂, h]

@[simp] private theorem update_fill₂_right (hab : a ≠ b) (g : Rest a b W) (x y u : W) :
    Function.update (fill₂ g x y) b u = fill₂ g x u := by
  funext i; by_cases ha : i = a <;> by_cases hb : i = b <;>
    simp_all [fill₂]

@[simp] private theorem restrict₂_update_left (f : V → W) (x : W) :
    restrict₂ a b (Function.update f a x) = restrict₂ a b f := by
  funext i; exact Function.update_of_ne i.property.1 _ _

@[simp] private theorem restrict₂_update_right (f : V → W) (y : W) :
    restrict₂ a b (Function.update f b y) = restrict₂ a b f := by
  funext i; exact Function.update_of_ne i.property.2 _ _

private theorem fill₂_update_left (f : V → W) (x : W) :
    fill₂ (restrict₂ a b f) x (f b) = Function.update f a x := by
  rw [← update_fill₂_left (restrict₂ a b f) (f a), fill₂_restrict₂]

private theorem fill₂_update_right (hab : a ≠ b) (f : V → W) (y : W) :
    fill₂ (restrict₂ a b f) (f a) y = Function.update f b y := by
  rw [← update_fill₂_right hab (restrict₂ a b f) (f a) (f b), fill₂_restrict₂]

private def coords₂ (hab : a ≠ b) : (V → W) ≃ Rest a b W × W × W where
  toFun f := (restrict₂ a b f, f a, f b)
  invFun u := fill₂ u.1 u.2.1 u.2.2
  left_inv _ := fill₂_restrict₂ _
  right_inv := by rintro ⟨g, x, y⟩; simp [hab]

variable [Fintype V] [Fintype W]

private theorem total_fibers (hab : a ≠ b) (F : (V → W) → ℚ) :
    (∑ f, F f) = ∑ g : Rest a b W, ∑ x, ∑ y, F (fill₂ g x y) := by
  calc
    _ = ∑ u : Rest a b W × W × W, F (fill₂ u.1 u.2.1 u.2.2) :=
      ((coords₂ hab).symm.sum_comp F).symm
    _ = _ := by simp only [Fintype.sum_prod_type]

private theorem total_fibers_left (hab : a ≠ b) (F : (V → W) → ℚ) (z : W)
    (h : ∀ f, F f ≠ 0 → f a = z) :
    (∑ f, F f) = ∑ g : Rest a b W, ∑ y, F (fill₂ g z y) := by
  rw [total_fibers hab]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_eq_single_of_mem z (Finset.mem_univ _) ?_
  intro x _ hx
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra hn
  exact hx (by simpa only [fill₂_left] using h (fill₂ g x y) hn)

omit [Fintype V] in
private theorem drop_right (hab : a ≠ b) (F : (V → W) → ℚ) (z : W)
    (h : ∀ f, F f ≠ 0 → f b = z) (g : Rest a b W) (x : W) :
    (∑ y, F (fill₂ g x y)) = F (fill₂ g x z) := by
  refine Finset.sum_eq_single_of_mem z (Finset.mem_univ _) ?_
  intro y _ hy
  by_contra hn
  exact hy (by simpa only [fill₂_right hab] using h (fill₂ g x y) hn)

private theorem total_fibers_right (hab : a ≠ b) (F : (V → W) → ℚ) (z : W)
    (h : ∀ f, F f ≠ 0 → f b = z) :
    (∑ f, F f) = ∑ g : Rest a b W, ∑ x, F (fill₂ g x z) := by
  rw [total_fibers hab]; simp_rw [drop_right hab F z h]

private theorem total_fibers_both (hab : a ≠ b) (F : (V → W) → ℚ) (z : W)
    (ha : ∀ f, F f ≠ 0 → f a = z) (hb : ∀ f, F f ≠ 0 → f b = z) :
    (∑ f, F f) = ∑ g : Rest a b W, F (fill₂ g z z) := by
  rw [total_fibers_left hab F z ha]; simp_rw [drop_right hab F z hb]

omit [Fintype V] [Fintype W] in
private theorem fits_of_deletions (T : SimpleGraph V) (G : SimpleGraph W)
    {s : Finset V} {z : W} {f : V → W} (ha : a ∈ s) (hab : a ≠ b)
    (hn : ¬ T.Adj a b) (hd : f a ≠ f b)
    (hA : Fits T G (s.erase a) z (Function.update f a z))
    (hB : Fits T G (s.erase b) z (Function.update f b z)) : Fits T G s z f := by
  have keep {c i j : V} (H : Fits T G (s.erase c) z (Function.update f c z))
      (hi : i ∈ s) (hj : j ∈ s) (hic : i ≠ c) (hjc : j ≠ c) :
      (f i = f j → i = j) ∧ (T.Adj i j → G.Adj (f i) (f j)) := by
    have hi' : i ∈ s.erase c := Finset.mem_erase.mpr ⟨hic, hi⟩
    have hj' : j ∈ s.erase c := Finset.mem_erase.mpr ⟨hjc, hj⟩
    constructor
    · intro e; apply H.2.1 hi' hj'; simpa [hic, hjc] using e
    · simpa [hic, hjc] using H.2.2 i hi' j hj'
  have good {i j : V} (hi : i ∈ s) (hj : j ∈ s) :
      (f i = f j → i = j) ∧ (T.Adj i j → G.Adj (f i) (f j)) := by
    by_cases haa : i ≠ a ∧ j ≠ a
    · exact keep hA hi hj haa.1 haa.2
    by_cases hbb : i ≠ b ∧ j ≠ b
    · exact keep hB hi hj hbb.1 hbb.2
    have : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by grind
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun he => (hd he).elim, fun he => (hn he).elim⟩
    · exact ⟨fun he => (hd he.symm).elim, fun he => (hn he.symm).elim⟩
  refine ⟨?_, fun _ hi _ hj => (good hi hj).1, fun _ hi _ hj => (good hi hj).2⟩
  intro i hi
  have hia : i ≠ a := by rintro rfl; exact hi ha
  simpa [hia] using hA.1 i (fun h => hi (Finset.mem_of_mem_erase h))

omit [Fintype V] in
private theorem parent_nonzero {c : V} {z : W} {L P : (V → W) → ℚ}
    (hnn : ∀ f, 0 ≤ L f) (hcap : Cap z c L P) {f : V → W} (hf : L f ≠ 0) :
    P (Function.update f c z) ≠ 0 := by
  have h := hcap f (f c)
  rw [Function.update_eq_self] at h
  have hs : 0 ≤ ∑ x, L (Function.update f c x) := Finset.sum_nonneg fun _ _ => hnn _
  exact ((lt_of_le_of_ne (hnn f) hf.symm).trans_le ((le_add_of_nonneg_left hs).trans h)).ne'

private theorem merge_raw (T : SimpleGraph V) (G : SimpleGraph W) (z : W) (s : Finset V)
    (hmem : a ∈ s ∧ b ∈ s) (hab : a ≠ b) (hn : ¬ T.Adj a b) (hc : Coupling W)
    {La Lb Lu : (V → W) → ℚ} {ma mb mu : ℚ}
    (hLa : LawOn T G (s.erase a) z ma La) (hLb : LawOn T G (s.erase b) z mb Lb)
    (hLu : LawOn T G ((s.erase a).erase b) z mu Lu)
    (hca : Cap z b La Lu) (hcb : Cap z a Lb Lu) :
    ∃ R, LawOn T G s z (∑ f, R f) R ∧ Cap z a R La ∧ Cap z b R Lb ∧
      ma + mb - mu ≤ ∑ f, R f := by
  classical
  let p (g : Rest a b W) (x : W) := Lb (fill₂ g x z)
  let q (g : Rest a b W) (y : W) := La (fill₂ g z y)
  let u (g : Rest a b W) := Lu (fill₂ g z z)
  have pc (g : Rest a b W) (i : W) : (∑ x, p g x) + p g i ≤ u g := by
    simpa only [p, u, update_fill₂_left] using hcb (fill₂ g z z) i
  have qc (g : Rest a b W) (j : W) : (∑ y, q g y) + q g j ≤ u g := by
    simpa only [q, u, update_fill₂_right hab] using hca (fill₂ g z z) j
  choose J hJ using fun g : Rest a b W => hc (u g) (p g) (q g) (hLu.1 _)
    (fun _ => hLb.1 _) (fun _ => hLa.1 _) (pc g) (qc g)
  let R (f : V → W) := J (restrict₂ a b f) (f a) (f b)
  have nn (f : V → W) : 0 ≤ R f := (hJ _).1 _ _
  have ca : Cap z a R La := by
    intro f y
    simpa only [R, restrict₂_update_left, Function.update_self, Function.update_of_ne hab.symm,
      q, fill₂_update_left] using (hJ (restrict₂ a b f)).2.2.2.1 y (f b)
  have cb : Cap z b R Lb := by
    intro f y
    simpa only [R, restrict₂_update_right, Function.update_self, Function.update_of_ne hab,
      p, fill₂_update_right hab] using (hJ (restrict₂ a b f)).2.2.1 (f a) y
  refine ⟨R, ⟨nn, ?_, rfl⟩, ca, cb, ?_⟩
  · intro f hf
    have hd : f a ≠ f b := by
      intro he; apply hf; change J (restrict₂ a b f) (f a) (f b) = 0
      rw [he]; exact (hJ _).2.1 _
    exact fits_of_deletions T G hmem.1 hab hn hd
      (hLa.2.1 _ (parent_nonzero nn ca hf)) (hLb.2.1 _ (parent_nonzero nn cb hf))
  · have hq : (∑ g : Rest a b W, ∑ y, q g y) = ma :=
      (total_fibers_left hab La z (fun f hf => (hLa.2.1 f hf).1 a (by simp))).symm.trans hLa.2.2
    have hp : (∑ g : Rest a b W, ∑ x, p g x) = mb :=
      (total_fibers_right hab Lb z (fun f hf => (hLb.2.1 f hf).1 b (by simp))).symm.trans hLb.2.2
    have hu : (∑ g : Rest a b W, u g) = mu :=
      (total_fibers_both hab Lu z (fun f hf => (hLu.2.1 f hf).1 a (by simp))
        (fun f hf => (hLu.2.1 f hf).1 b (by simp))).symm.trans hLu.2.2
    calc
      _ = ∑ g : Rest a b W, ((∑ x, p g x) + (∑ y, q g y) - u g) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hq, hu, add_comm ma mb]
      _ ≤ ∑ g : Rest a b W, ∑ x, ∑ y, J g x y := Finset.sum_le_sum fun g _ => (hJ g).2.2.2.2
      _ = ∑ f, R f := by
        rw [total_fibers hab R]; simp only [R, restrict₂_fill₂, fill₂_left, fill₂_right hab]

/-- Couple the two extensions of the common deletion, then trim to the requested mass. -/
theorem merge {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) (z : W) (s : Finset V) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hn : ¬ T.Adj a b) (hc : Coupling W)
    {La Lb Lu : (V → W) → ℚ} {ma mb mu m : ℚ}
    (hLa : LawOn T G (s.erase a) z ma La) (hLb : LawOn T G (s.erase b) z mb Lb)
    (hLu : LawOn T G ((s.erase a).erase b) z mu Lu)
    (hca : Cap z b La Lu) (hcb : Cap z a Lb Lu) (hm0 : 0 ≤ m) (hm : m ≤ ma + mb - mu) :
    ∃ L, LawOn T G s z m L ∧ Cap z a L La ∧ Cap z b L Lb := by
  obtain ⟨R, hR, ca, cb, hs⟩ := merge_raw T G z s ⟨ha, hb⟩ hab hn hc hLa hLb hLu hca hcb
  have hm' := hm.trans hs
  obtain ⟨d, hd0, hd1, hd⟩ : ∃ d : ℚ, 0 ≤ d ∧ d ≤ 1 ∧ d * (∑ f, R f) = m := by
    by_cases ht : (∑ f, R f) = 0
    · have hmz : m = 0 := le_antisymm (ht ▸ hm') hm0
      exact ⟨0, le_rfl, zero_le_one, by simp [hmz]⟩
    · have htpos : 0 < ∑ f, R f := lt_of_le_of_ne (Finset.sum_nonneg fun f _ => hR.1 f) (Ne.symm ht)
      exact ⟨m / _, div_nonneg hm0 htpos.le, (div_le_one htpos).2 hm', div_mul_cancel₀ m ht⟩
  let L (f : V → W) := d * R f
  have hle (f : V → W) : L f ≤ R f := mul_le_of_le_one_left (hR.1 f) hd1
  have keep_cap {c : V} {P : (V → W) → ℚ} (H : Cap z c R P) : Cap z c L P :=
    fun f y => (add_le_add (Finset.sum_le_sum fun x _ => hle (Function.update f c x))
      (hle (Function.update f c y))).trans (H f y)
  refine ⟨L, ⟨fun f => mul_nonneg hd0 (hR.1 f), ?_, ?_⟩, keep_cap ca, keep_cap cb⟩
  · intro f hf; apply hR.2.1 f; intro h; exact hf (by simp [L, h])
  · simpa only [L, ← Finset.mul_sum] using hd

end Erdos548.Pack
