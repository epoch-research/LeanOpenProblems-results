import Submission.Certificate

/-! # Distance differences relative to one edge -/

open EuclideanGeometry
namespace Erdos213

private lemma area_product (a b p q : ℝ²) :
    4 * wedge a b p * wedge a b q =
    2 * dist a b ^ 2 * DistanceTable.g dist a p q -
    DistanceTable.g dist a b p * DistanceTable.g dist a b q := by
  simp only [wedge, DistanceTable.g, sqdist_coord]
  ring

private lemma area_fiber (a b p q : ℝ²) (k : ℝ)
    (hp : dist a p - dist b p = k) (hq : dist a q - dist b q = k) :
    4 * wedge a b p * wedge a b q =
    (dist a b ^ 2 - k ^ 2) * ((2 * dist a p - k) * (2 * dist a q - k) - dist a b ^ 2) -
    2 * dist a b ^ 2 * (dist p q ^ 2 - (dist a q - dist a p) ^ 2) := by
  rw [area_product]
  unfold DistanceTable.g
  rw [show dist b p = dist a p - k by linarith, show dist b q = dist a q - k by linarith]
  ring

private lemma area_bound {x y u v H D E : ℝ}
    (hu : 0 < u) (hv : u ≤ v) (hh : 0 < H) (hd : 0 ≤ D) (hle : D ≤ H)
    (hx : 4*x*x = D*(u*u-H)) (hy : 4*y*y = D*(v*v-H))
    (hxy : 4*x*y = D*(u*v-H) - 2*H*E)
    (hs : 0 ≤ x*y) (he : v-u < E) : u ≤ H := by
  by_contra! h
  have hv' : 0 < v := hu.trans_le hv
  have hs' : (v*x)^2 ≤ (u*y)^2 := by
    have hpos : 0 ≤ D*H*(v^2-u^2) :=
      mul_nonneg (mul_nonneg hd hh.le) (sub_nonneg.mpr (by nlinarith))
    linear_combination (v^2/4)*hx - (u^2/4)*hy + hpos/4
  have hcmp : 0 ≤ u*(4*x*y) - v*(4*x*x) := by
    by_cases h0 : x = 0
    · simp [h0]
    have es : 0 ≤ u*(x*y) := mul_nonneg hu.le hs
    have et : 0 < v*x^2 := mul_pos hv' (sq_pos_of_ne_zero h0)
    have ht := mul_le_mul_of_nonneg_right hs' (sq_nonneg x)
    have : (v*x^2)^2 ≤ (u*(x*y))^2 := by linear_combination ht
    nlinarith only [es, et, this]
  have hi : D*(v-u) < 2*u*E := by
    have hE : 0 < E := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hv),
      mul_lt_mul_of_pos_left he hh, mul_lt_mul_of_pos_right h hE]
  have hlt := mul_lt_mul_of_pos_left hi hh
  rw [hxy, hx] at hcmp
  linarith only [hcmp, hlt]

/-- With integral distances and no collinear triple, two points at equal
    distance difference from the endpoints of AB cannot both be far away
    and on the same side of AB. The bound uses only AB, not the diameter. -/
lemma fiber_bound (a b p q : ℝ²) (hab : a ≠ b) (hap : a ≠ p)
    (hnc : ¬ Collinear ℝ ({a,p,q} : Set ℝ²))
    (hip : dist a p ∈ Set.range Int.cast) (hiq : dist a q ∈ Set.range Int.cast)
    (hipq : dist p q ∈ Set.range Int.cast)
    (hord : dist a p ≤ dist a q)
    (hf : dist a p - dist b p = dist a q - dist b q)
    (hs : 0 ≤ wedge a b p * wedge a b q) :
    dist a p + dist b p ≤ dist a b ^ 2 := by
  let k := dist a p - dist b p
  have hq : dist a q - dist b q = k := hf.symm
  have hd : 0 ≤ dist a b ^ 2 - k ^ 2 := by
    have hu : k ≤ dist a b := by unfold k; linarith [dist_triangle a b p]
    have hl : -k ≤ dist a b := by unfold k; linarith [dist_triangle b a p, dist_comm a b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have hgt : dist a q - dist a p < dist p q := by
    have hle := dist_triangle a p q
    by_contra! he
    have hpq : dist p q = dist a q - dist a p := by linarith
    have hpos := DistanceTable.disc_pos_of_noncol hap hnc
    simp only [DistanceTable.disc, DistanceTable.g, dist_self, hpq] at hpos
    ring_nf at hpos
    exact lt_irrefl _ hpos
  have hg : dist a q - dist a p + 1 ≤ dist p q := by
    obtain ⟨r,hr⟩ := hip
    obtain ⟨s,hs'⟩ := hiq
    obtain ⟨t,ht⟩ := hipq
    rw [← hr, ← hs', ← ht] at hgt ⊢
    have h' : s - r < t := by exact_mod_cast hgt
    exact_mod_cast (show s - r + 1 ≤ t by omega)
  rw [show dist a p + dist b p = 2 * dist a p - k by unfold k; ring]
  apply area_bound (D := dist a b ^ 2 - k ^ 2) (v := 2 * dist a q - k)
    (E := dist p q ^ 2 - (dist a q - dist a p) ^ 2) (x := wedge a b p) (y := wedge a b q)
  · unfold k; linarith [dist_pos.mpr hap, dist_nonneg (x := b) (y := p)]
  · linarith
  · exact sq_pos_of_ne_zero (dist_ne_zero.mpr hab)
  · exact hd
  · exact sub_le_self _ (sq_nonneg _)
  · simpa using area_fiber a b p p k rfl rfl
  · simpa using area_fiber a b q q k hq hq
  · exact area_fiber a b p q k rfl hq
  · exact hs
  · nlinarith [sq_nonneg (dist p q - (dist a q - dist a p + 1)),
      mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ dist p q + (dist a q - dist a p + 1) by
        linarith [dist_nonneg (x := p) (y := q)])]

set_option linter.style.existsImplication false in
private lemma int_dist {S : Set ℝ²} (hint : S.Pairwise fun p q => dist p q ∈ Set.range Int.cast)
    {a : ℝ²} (ha : a ∈ S) (p : ℝ²) : ∃ r : ℤ, p ∈ S → (r : ℝ) = dist a p := by
  by_cases h : p ∈ S ∧ a ≠ p
  · obtain ⟨r,hr⟩ := hint ha h.1 h.2
    exact ⟨r,fun _ => hr⟩
  refine ⟨0, fun hp => ?_⟩
  have : a = p := by_contra fun hn => h ⟨hp,hn⟩
  simp [this]

/-- A diameter-independent bound from *any one* pair of points at distance C.
Near points are counted on concentric circles, and far points are distinguished
by an integer distance difference and the side of the line AB. -/
theorem card_le_of_edge {S : Set ℝ²} (hfin : S.Finite) (hl : NonTrilinear S)
    (hc : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (hint : S.Pairwise fun p q => dist p q ∈ Set.range Int.cast)
    {a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {C : ℕ} (he : dist a b = C) :
    S.ncard ≤ 3 * ((C^2 + C) / 2 + 1) + (2*C + 1) * 2 := by
  classical
  choose x hx using int_dist hint ha
  choose y hy using int_dist hint hb
  let N (p : ℝ²) := dist a p + dist b p ≤ dist a b ^ 2
  let T := hfin.toFinset
  have mem (p : ℝ²) : p ∈ T ↔ p ∈ S := hfin.mem_toFinset
  have hnear : (T.filter N).card ≤ 3 * ((C^2 + C) / 2 + 1) := by
    let I := Finset.Icc (0 : ℤ) (↑((C^2 + C) / 2 : ℕ) : ℤ)
    have hi : I.card = (C^2 + C) / 2 + 1 := by
      unfold I
      rw [Int.card_Icc, sub_zero]
      omega
    rw [← hi]
    apply Finset.card_le_mul_card_image_of_maps_to (f := x)
    · intro p hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_Icc.mpr
      have hp' := hx p ((mem p).mp hp)
      unfold N at hn
      rw [he] at hn
      have h₁ : (0 : ℝ) ≤ x p := by rw [hp']; exact dist_nonneg
      have haux : 2 * (x p : ℝ) ≤ (C : ℝ)^2 + C := by linarith [dist_triangle a b p]
      have hi' : 2 * x p ≤ ((C^2 + C : ℕ) : ℤ) := by push_cast; exact_mod_cast haux
      have h₂ : x p ≤ (↑((C^2 + C) / 2 : ℕ) : ℤ) := by omega
      exact ⟨by exact_mod_cast h₁, h₂⟩
    · intro z _
      by_contra! hlt
      obtain ⟨U,hu,hsize⟩ := Finset.exists_subset_card_eq (show 4 ≤ _ from hlt)
      have sub (p : ℝ²) (hp : p ∈ U) : p ∈ S :=
        (mem p).mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hu hp)).1).1
      apply hc (↑U) ⟨fun _ hp => sub _ hp, (Set.ncard_coe_finset U).trans hsize⟩
      refine ⟨a, (z : ℝ), fun p hp => ?_⟩
      rw [dist_comm, ← hx p (sub p hp), (Finset.mem_filter.mp (hu hp)).2]
  have hC : dist a b ≤ dist a b ^ 2 := by
    have hp := dist_pos.mpr hab
    rw [he] at hp ⊢
    have hh : 0 < C := by exact_mod_cast hp
    have hh' : 1 ≤ (C : ℝ) := by exact_mod_cast (show 1 ≤ C from hh)
    nlinarith
  let f (p : ℝ²) := (x p - y p, decide (0 ≤ wedge a b p))
  have uniq (p q : ℝ²) (hp : p ∈ S) (hq : q ∈ S) (hn : ¬ N p) (heq : f p = f q)
      (ho : dist a p ≤ dist a q) : p = q := by
    by_contra hpq
    have hap : a ≠ p := by
      rintro rfl
      exact hn (by simpa [N, dist_comm b a] using hC)
    have haq : a ≠ q := by
      rintro rfl
      exact (not_lt.mpr ho) (by simpa using dist_pos.mpr hap)
    obtain ⟨h1,h2⟩ := Prod.mk.inj heq
    have hf : dist a p - dist b p = dist a q - dist b q := by
      rw [← hx p hp, ← hy p hp, ← hx q hq, ← hy q hq]
      exact_mod_cast h1
    have hs : 0 ≤ wedge a b p * wedge a b q := by
      simp only [decide_eq_decide] at h2
      by_cases h : 0 ≤ wedge a b p
      · exact mul_nonneg h (h2.mp h)
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (le_of_not_ge (mt h2.mpr h))
    exact hn (fiber_bound a b p q hab hap (hl ha hp hq hap hpq haq)
      (hint ha hp hap) (hint ha hq haq) (hint hp hq hpq) ho hf hs)
  have hfar : (T.filter (fun p => ¬ N p)).card ≤ (2*C+1)*2 := by
    let I := (Finset.Icc (-(C : ℤ)) (C : ℤ)) ×ˢ (Finset.univ : Finset Bool)
    have hi : I.card = (2*C+1)*2 := by
      simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_bool, Int.card_Icc]
      congr 1; omega
    rw [← hi]
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      have hm := (mem p).mp (Finset.mem_filter.mp hp).1
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_univ _⟩
      have h1 : -(C : ℝ) ≤ (x p : ℝ) - y p := by
        rw [hx p hm, hy p hm]; linarith [dist_triangle b a p, dist_comm b a]
      have h2 : (x p : ℝ) - y p ≤ (C : ℝ) := by
        rw [hx p hm, hy p hm]; linarith [dist_triangle a b p]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · intro p hp q hq hf
      obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
      rcases le_total (dist a p) (dist a q) with h | h
      · exact uniq p q ((mem p).mp hp) ((mem q).mp hq) hp' hf h
      · exact (uniq q p ((mem q).mp hq) ((mem p).mp hp) hq' hf.symm h).symm
  rw [Set.ncard_eq_toFinset_card S hfin, ← Finset.card_filter_add_card_filter_not N]
  exact Nat.add_le_add hnear hfar

end Erdos213
