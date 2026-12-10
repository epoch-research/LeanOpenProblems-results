import Submission.RawMask

/-!
# Splitting the normalized roots of a raw mask

On an exact tag sum and an exact exponent sum the normalized roots form a
common-center pencil. The second prime distinguishes the tags in this pencil,
so the branch splitter can be used once for each of the three exponent sums.
-/

namespace Erdos66.RawMask

open Finset

private abbrev slope (q a : ℕ) {K : ℕ} (i : Fin K) : ZMod q := (a + i.val : ℕ)
private abbrev total (q a H : ℕ) : ZMod q := (2 * a + H : ℕ)

private theorem sum_slopes {q a K H : ℕ} {t : Fin K × Fin K} (ht : t ∈ pairs K H) :
    slope q a t.1 + slope q a t.2 = total q a H := by
  have h : t.1.val + t.2.val = H := (mem_filter.mp ht).2
  rw [slope, slope, ← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n : ZMod q)) (by omega)

private theorem slope_ne {q a K : ℕ} (ha : 0 < a) (hq : 2 * (a + K) < q) (i : Fin K) :
    slope q a i ≠ 0 := by
  have hi := i.isLt
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

private theorem total_ne {q a K H : ℕ} (ha : 0 < a) (hq : 2 * (a + K) < q)
    {t : Fin K × Fin K} (ht : t ∈ pairs K H) : total q a H ≠ 0 := by
  have h : t.1.val + t.2.val = H := (mem_filter.mp ht).2
  have hi := t.1.isLt
  have hj := t.2.isLt
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- On a fixed sum, the identity `(β² + k) u = k U` recovers the first tag from `β`.
The integer sum then recovers the second tag as well. -/
private theorem tag_injOn {q a K H : ℕ} [Fact q.Prime] (ha : 0 < a)
    (hq : 2 * (a + K) < q) {J : Finset (Fin K × Fin K)} (hJ : J ⊆ pairs K H)
    {k : ZMod q} (hk : k ≠ 0) {β : Fin K × Fin K → ZMod q}
    (hβ : ∀ t ∈ J, β t ^ 2 * slope q a t.1 = k * slope q a t.2) : Set.InjOn β ↑J := by
  have key (t) (ht : t ∈ J) : (β t ^ 2 + k) * slope q a t.1 = k * total q a H := by
    rw [add_mul, hβ t ht, ← sum_slopes (hJ ht), mul_add, add_comm]
  intro t ht s hs he
  have hn : β s ^ 2 + k ≠ 0 := by
    intro hz
    exact mul_ne_zero hk (total_ne ha hq (hJ hs))
      (by simpa only [hz, zero_mul] using (key s hs).symm)
  have hu : slope q a t.1 = slope q a s.1 := mul_left_cancel₀ hn <| by
    simpa only [he] using (key t ht).trans (key s hs).symm
  have hlt (i : Fin K) : a + i.val < q := by have := i.isLt; omega
  have hi := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hu).eq_of_lt_of_lt (hlt _) (hlt _)
  have htH : t.1.val + t.2.val = H := (mem_filter.mp (hJ ht)).2
  have hsH : s.1.val + s.2.val = H := (mem_filter.mp (hJ hs)).2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The square of the branch coordinate depends only on the two fixed sums, not on the tag. -/
private theorem normalized_sq {F : Type*} [Field F] {u v U x X Y b k : F}
    (hu : u ≠ 0) (hv : v ≠ 0) (hU : U ≠ 0) (hUV : u + v = U)
    (hb : b ≠ 0) (hk : k ≠ 0) (hβ : b ^ 2 * u = k * v)
    (hx : x ^ 2 / u + (X - x) ^ 2 / v = Y) :
    ((x / u - X / U) / b) ^ 2 = (U * Y - X ^ 2) / (k * U ^ 2) := by
  subst U
  field_simp [hu, hv] at hx
  field_simp [hu, hU, hb, hk]
  linear_combination k * (u + v) * hx - u * ((u + v) * Y - X ^ 2) * hβ

private theorem two_branches {F : Type*} [Field F] {z C b W : F} (hb : b ≠ 0)
    (hsq : ((z - C) / b) ^ 2 = W ^ 2) : z = C + b * W ∨ z = C - b * W := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · left; linear_combination (div_eq_iff hb).mp h
  · right; linear_combination (div_eq_iff hb).mp h

/-- A nonempty family of bad tags with the same scale `k` gives a single pencil
with a nonzero direction, on which every tag has colliding colors. -/
private theorem bad_pencil {p a K H L : ℕ} [Fact p.Prime] (ha : 0 < a)
    (hp : 2 * (a + K) < p) {J : Finset (Fin K × Fin K)} (hJ : J ⊆ pairs K H)
    (hn : J.Nonempty) {k : ZMod p} (hk : k ≠ 0) {β : Fin K × Fin K → ZMod p}
    (hβ : ∀ t ∈ J, β t ^ 2 * slope p a t.1 = k * slope p a t.2)
    {f : ZMod p → Fin L} {X Y : ZMod p}
    (hbad : ∀ t ∈ J, ¬ Set.InjOn (fun x => f (x / slope p a t.1)) ↑(roots a t.1 t.2 X Y)) :
    ∃ C W : ZMod p, W ≠ 0 ∧ ∀ t ∈ J, f (C + β t * W) = f (C - β t * W) := by
  classical
  let U := total p a H
  let C := X / U
  let A := (U * Y - X ^ 2) / (k * U ^ 2)
  let w (t : Fin K × Fin K) (x : ZMod p) := (x / slope p a t.1 - C) / β t
  have hb (t) (ht : t ∈ J) : β t ≠ 0 := by
    intro hz
    exact mul_ne_zero hk (slope_ne ha hp t.2) (by simpa [hz] using (hβ t ht).symm)
  have winj (t) (ht : t ∈ J) : Function.Injective (w t) := by
    intro x y hxy
    exact (div_left_inj' (slope_ne ha hp t.1)).mp
      (sub_left_inj.mp ((div_left_inj' (hb t ht)).mp hxy))
  have wsq (t) (ht : t ∈ J) (x) (hx : x ∈ roots a t.1 t.2 X Y) : w t x ^ 2 = A :=
    normalized_sq (slope_ne ha hp _) (slope_ne ha hp _) (total_ne ha hp (hJ ht))
      (sum_slopes (hJ ht)) (hb t ht) hk (hβ t ht) (mem_filter.mp hx).2
  obtain ⟨W, hW, hWA⟩ : ∃ W : ZMod p, W ≠ 0 ∧ W ^ 2 = A := by
    obtain ⟨t, ht⟩ := hn
    by_contra h
    have hz (x) (hx : x ∈ roots a t.1 t.2 X Y) : w t x = 0 := by
      by_contra hx0
      exact h ⟨_, hx0, wsq t ht x hx⟩
    apply hbad t ht
    intro x hx y hy _
    exact winj t ht ((hz x hx).trans (hz y hy).symm)
  refine ⟨C, W, hW, ?_⟩
  intro t ht
  have two (x) (hx : x ∈ roots a t.1 t.2 X Y) :
      x / slope p a t.1 = C + β t * W ∨ x / slope p a t.1 = C - β t * W :=
    two_branches (hb t ht) ((wsq t ht x hx).trans hWA.symm)
  by_contra hne
  apply hbad t ht
  intro x hx y hy hf
  apply (div_left_inj' (slope_ne ha hp t.1)).mp
  rcases two x hx with hx' | hx' <;> rcases two y hy with hy' | hy' <;> grind only

/-- A branch splitter at the two radii arrays supplies the `Seed.split` bound for the
color `fun i x => f (x / (a + i.val))`. Each exact exponent sum costs at most `2 * h`.
No extra oddness assumption is needed under the stated size bounds. -/
theorem split_from_branch {K a p r eta D L h : ℕ} [Fact p.Prime] [Fact r.Prime]
    (ha : 0 < a) (hp : 2 * (a + K) < p) (hr : 2 * (a + K) < r)
    (hηp : (eta : ZMod p) ≠ 0) (hηr : (eta : ZMod r) ≠ 0)
    (hDp : (D : ZMod p) ≠ 0) (hDr : (D : ZMod r) ≠ 0)
    (e : Fin K → ℕ) (he : ∀ i, e i ≤ 1)
    (βp : Fin K × Fin K → ZMod p) (βr : Fin K × Fin K → ZMod r)
    (hβp : ∀ i j : Fin K, βp (i, j) ^ 2 * ↑(a + i.val) =
      (D : ZMod p) ^ 2 * ↑(a + j.val) * (eta : ZMod p) ^ (e i + e j))
    (hβr : ∀ i j : Fin K, βr (i, j) ^ 2 * ↑(a + i.val) =
      (D : ZMod r) ^ 2 * ↑(a + j.val) * (eta : ZMod r) ^ (e i + e j))
    (f : ZMod p → Fin L)
    (hsplit : ∀ C W : ZMod p, W ≠ 0 → ∀ J : Finset (Fin K × Fin K), Set.InjOn βr ↑J →
      (J.filter (fun t => f (C + βp t * W) = f (C - βp t * W))).card ≤ 2 * h)
    (H : ℕ) (X Y : ZMod p) :
    ((pairs K H).filter (fun t => ¬ Set.InjOn (fun x => f (x / (a + t.1.val)))
      ↑(roots a t.1 t.2 X Y))).card ≤ 6 * h := by
  classical
  simp only [← Nat.cast_add]
  let bad := (pairs K H).filter fun t =>
    ¬ Set.InjOn (fun x => f (x / slope p a t.1)) ↑(roots a t.1 t.2 X Y)
  let deg (t : Fin K × Fin K) := e t.1 + e t.2
  have bound (d : ℕ) : (bad.filter (fun t => deg t = d)).card ≤ 2 * h := by
    let J := bad.filter fun t => deg t = d
    change J.card ≤ 2 * h
    obtain h0 | hn := J.eq_empty_or_nonempty
    · simp [h0]
    have hmem (t) (ht : t ∈ J) : t ∈ bad := (mem_filter.mp ht).1
    have hJ : J ⊆ pairs K H := fun t ht => (mem_filter.mp (hmem t ht)).1
    have factor {q : ℕ} (β : Fin K × Fin K → ZMod q)
        (hb : ∀ i j, β (i, j) ^ 2 * slope q a i =
          (D : ZMod q) ^ 2 * slope q a j * (eta : ZMod q) ^ (e i + e j)) (t) (ht : t ∈ J) :
        β t ^ 2 * slope q a t.1 = ((D : ZMod q) ^ 2 * (eta : ZMod q) ^ d) * slope q a t.2 := by
      have hd : e t.1 + e t.2 = d := (mem_filter.mp ht).2
      calc
        _ = _ := hb t.1 t.2
        _ = _ := by rw [hd, mul_right_comm]
    have hinj := tag_injOn ha hr hJ (mul_ne_zero (pow_ne_zero _ hDr) (pow_ne_zero _ hηr))
      (factor βr hβr)
    obtain ⟨C, W, hW, hcoll⟩ := bad_pencil ha hp hJ hn
      (mul_ne_zero (pow_ne_zero _ hDp) (pow_ne_zero _ hηp)) (factor βp hβp)
      (f := f) (X := X) (Y := Y) (fun t ht => (mem_filter.mp (hmem t ht)).2)
    simpa only [filter_eq_self.mpr hcoll] using hsplit C W hW J hinj
  have hdeg (t) (_ : t ∈ bad) : deg t ∈ range 3 := by
    have hi := he t.1
    have hj := he t.2
    apply mem_range.mpr
    dsimp [deg]
    omega
  calc
    bad.card ≤ (2 * h) * (range 3).card :=
      card_le_mul_card_image_of_maps_to hdeg _ (fun d _ => bound d)
    _ = 6 * h := by rw [card_range]; omega

end Erdos66.RawMask
