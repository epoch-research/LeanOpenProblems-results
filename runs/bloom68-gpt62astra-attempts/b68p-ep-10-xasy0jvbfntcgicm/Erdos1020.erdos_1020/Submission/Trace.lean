import Submission.Shift
import FormalConjecturesUtil

/-!
# From the perfect-packing last-link slope to the Erdős matching bound

`LastLinkSlope r k` is a hypothesis only on `r * k` vertices. The implication to a
bound on any larger ground set uses Kruskal–Katona *between* binomial endpoints:
within a partial colex layer one counts containments in the last-vertex remainders.
All comparisons of cardinalities, including the slope hypothesis, are division-free.
-/

namespace Erdos1020.Trace

open Finset Erdos1020.Shift
open scoped FinsetFamily

/-- The full `d`-th layer on `m` vertices. -/
def layer (m d : ℕ) : Family m := univ.powersetCard d

@[simp] theorem mem_layer {m d : ℕ} {e : Finset (Fin m)} : e ∈ layer m d ↔ e.card = d :=
  mem_powersetCard_univ

@[simp] theorem card_layer (m d : ℕ) : (layer m d).card = m.choose d := by simp [layer]

private lemma sub_layer {m d : ℕ} {A : Family m} (h : Uniform A d) : A ⊆ layer m d :=
  fun e he => mem_layer.mpr (h e he)

private lemma card_bound {m d : ℕ} {A : Family m} (h : Uniform A d) : A.card ≤ m.choose d := by
  simpa using card_le_card (sub_layer h)

/-- Number of `d`-sets meeting a fixed set of `s` vertices (`s ≤ n`). -/
def starCount (n s d : ℕ) : ℕ := n.choose d - (n-s).choose d

/-- Perfect-packing hypothesis, `H p ≤ u g`. Here `m+1 = r*k`, `p` is the last-link
size, `g` counts missing core edges, `H = (m-s).choose r`, `u = starCount m s (r-1)`,
and `s = k-1`. The product form also covers the clique endpoint `p = g = 0`. -/
def LastLinkSlope (r k : ℕ) : Prop :=
  ∀ {m : ℕ}, m+1 = r*k → ∀ D : Family (m+1), IsShifted D → Uniform D r → NoMatching D k →
    (m-(k-1)).choose r * (lastLink D).card ≤
      starCount m (k-1) (r-1) * (m.choose r - (deletion D).card)

/-- All `d`-sets contained in at least one member of `J`. -/
def shadowLayer {m : ℕ} (d : ℕ) (J : Family m) : Family m :=
  (layer m d).filter fun b => ∃ e ∈ J, b ⊆ e

@[simp] theorem mem_shadowLayer {m d : ℕ} {J : Family m} {b : Finset (Fin m)} :
    b ∈ shadowLayer d J ↔ b.card = d ∧ ∃ e ∈ J, b ⊆ e := by simp [shadowLayer]

private lemma uniform_shadowLayer {m d : ℕ} {J : Family m} : Uniform (shadowLayer d J) d :=
  fun _ h => (mem_shadowLayer.mp h).1

private lemma shadowLayer_iter {m d t : ℕ} {J : Family m} (hJ : Uniform J t) (hd : d ≤ t) :
    shadowLayer d J = ∂^[t-d] J := by
  ext b
  rw [mem_shadowLayer, mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨hb, e, he, hbe⟩
    exact ⟨e, he, hbe, by rw [hJ _ he, hb]; omega⟩
  · rintro ⟨e, he, hbe, hc⟩
    rw [hJ _ he] at hc
    exact ⟨by omega, e, he, hbe⟩

private lemma shadowLayer_full {m d t : ℕ} (hd : d ≤ t) (ht : t ≤ m) :
    shadowLayer d (layer m t) = layer m d := by
  ext b
  rw [mem_shadowLayer, mem_layer]
  refine ⟨And.left, fun hb => ⟨hb, ?_⟩⟩
  obtain ⟨e, hbe, _, he⟩ := exists_subsuperset_card_eq (subset_univ b) (hb ▸ hd)
    (by simpa using ht : t ≤ (univ : Finset (Fin m)).card)
  exact ⟨e, mem_layer.mpr he, hbe⟩

/-- Normalized shadow count on a *single* Boolean lattice, used in the partial layer. -/
private lemma normalized_shadow {m d t : ℕ} {J : Family m} (hJ : Uniform J t) (hd : d ≤ t) :
    J.card * m.choose d ≤ (shadowLayer d J).card * m.choose t := by
  classical
  have count : J.card * t.choose d ≤ (shadowLayer d J).card * (m-d).choose (t-d) := by
    apply card_mul_le_card_mul' (fun b e : Finset (Fin m) => b ⊆ e)
    · intro e he
      rw [← hJ e he, ← card_powersetCard]
      apply card_le_card
      intro b hb
      obtain ⟨hbe, hc⟩ := mem_powersetCard.mp hb
      exact mem_filter.mpr ⟨mem_shadowLayer.mpr ⟨hc, e, he, hbe⟩, hbe⟩
    · intro b hb
      have hc := (mem_shadowLayer.mp hb).1
      calc
        _ ≤ ((univ.powersetCard t).filter (b ⊆ ·)).card :=
          card_le_card (filter_subset_filter _ (sub_layer hJ))
        _ = _ := by rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (hc ▸ hd), hc]; simp
  apply Nat.le_of_mul_le_mul_right (c := t.choose d) _ (Nat.choose_pos hd)
  calc
    _ = (J.card * t.choose d) * m.choose d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ count
    _ = (shadowLayer d J).card * m.choose t * t.choose d := by
      rw [Nat.mul_assoc _ (m.choose t), Nat.choose_mul hd]; ring

private lemma thin_initial {m t b : ℕ} {C : Family m} (hi : Colex.IsInitSeg C t)
    (hb : b ≤ C.card) : ∃ B : Family m, Colex.IsInitSeg B t ∧ B.card = b := by
  obtain heq | hlt := hb.eq_or_lt
  · exact ⟨C, hi, heq.symm⟩
  obtain ⟨e, he, hmax⟩ := C.exists_max_image toColex (card_pos.mp (by omega))
  have hi' : Colex.IsInitSeg (C.erase e) t := by
    refine ⟨hi.1.mono (by exact_mod_cast erase_subset e C), ?_⟩
    intro f b hf hbf
    have hfC := mem_of_mem_erase hf
    refine mem_erase.mpr ⟨?_, hi.2 hfC hbf⟩
    rintro rfl
    exact hbf.1.not_ge (hmax f hfC)
  exact thin_initial hi' (by rw [card_erase_of_mem he]; omega)
termination_by C.card
decreasing_by exact card_erase_lt_of_mem he

private lemma equal_size_initial {m t : ℕ} {J : Family m} (hJ : Uniform J t) :
    ∃ C : Family m, Colex.IsInitSeg C t ∧ C.card = J.card := by
  apply thin_initial (C := layer m t) _ (card_le_card (sub_layer hJ))
  exact ⟨fun _ h => mem_layer.mp h, by intro s t hs h; exact mem_layer.mpr h.2⟩

private lemma deletion_full_of_link {m t : ℕ} {C : Family (m+1)} (hi : Colex.IsInitSeg C t)
    (hL : (lastLink C).Nonempty) : deletion C = layer m t := by
  obtain ⟨f, hf⟩ := hL
  apply Subset.antisymm (sub_layer (uniform_deletion (fun _ h => hi.1 h)))
  intro e he
  apply mem_deletion.mpr (hi.2 (mem_lastLink.mp hf) ⟨?_, by simpa using mem_layer.mp he⟩)
  apply lt_of_lt_of_le (b := toColex {Fin.last m}) (Colex.toColex_lt_singleton.mpr ?_)
    (Colex.toColex_le_toColex_of_subset (singleton_subset_iff.mpr (mem_insert_self ..)))
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact Fin.castSucc_lt_last i

private lemma down_del {m d : ℕ} {C : Family (m+1)} :
    shadowLayer d (deletion C) ⊆ deletion (shadowLayer d C) := by
  intro b hb
  obtain ⟨hc, e, he, hbe⟩ := mem_shadowLayer.mp hb
  exact mem_deletion.mpr (mem_shadowLayer.mpr ⟨by simpa using hc, _, mem_deletion.mp he,
    map_subset_map.mpr hbe⟩)

private lemma down_link {m d : ℕ} {C : Family (m+1)} :
    shadowLayer d (lastLink C) ⊆ lastLink (shadowLayer (d+1) C) := by
  intro b hb
  obtain ⟨hc, e, he, hbe⟩ := mem_shadowLayer.mp hb
  apply mem_lastLink.mpr (mem_shadowLayer.mpr ⟨?_, _, mem_lastLink.mp he, ?_⟩)
  · rw [card_insert_of_notMem (by simp [Fin.castSuccEmb_apply]), card_map, hc]
  · exact insert_subset_insert _ (map_subset_map.mpr hbe)

/- ### Discrete interpolation

We work over the rationals for affine combinations. The minorant lemma is the
piecewise linear interpolation step: any affine lower bound valid at *all* integer
binomial endpoints remains valid at intermediate cardinalities. The endpoints
lemma then says that the chord between the two extreme endpoints is such a minorant.
-/

private abbrev bin (n r : ℕ) : ℚ := n.choose r

private lemma bin_succ (n r : ℕ) : bin (n+1) (r+1) = bin n r + bin n (r+1) := by
  exact_mod_cast Nat.choose_succ_succ n r

private lemma bin_mono {i j : ℕ} (h : i ≤ j) (r : ℕ) : bin i r ≤ bin j r := by
  exact_mod_cast Nat.choose_le_choose r h

/-- Interpolation within a partial colex layer. `q*x+b ≤ w*y` may be any affine
minorant at the integer endpoints between `a` and `m`. -/
private lemma shadow_minorant {a m d t : ℕ} (hdt : d ≤ t) (hta : t+1 ≤ a) (ham : a ≤ m)
    (q b w : ℚ) (hw : 0 ≤ w) {J : Family m} (hJ : Uniform J (t+1))
    (hbase : a.choose (t+1) ≤ J.card)
    (hline : ∀ j, a ≤ j → j ≤ m → q * bin j (t+1) + b ≤ w * bin j (d+1)) :
    q * J.card + b ≤ w * (shadowLayer (d+1) J).card := by
  induction m, ham using Nat.le_induction with
  | base =>
    have hfull : J = layer a (t+1) := eq_of_subset_of_card_le (sub_layer hJ) (by simpa using hbase)
    subst J
    rw [shadowLayer_full (by omega) hta, card_layer, card_layer]
    exact hline a le_rfl le_rfl
  | succ m ham ih =>
    obtain ⟨C, hi, hc⟩ := equal_size_initial hJ
    have hC : Uniform C (t+1) := fun _ h => hi.1 h
    have hkk : (shadowLayer (d+1) C).card ≤ (shadowLayer (d+1) J).card := by
      rw [shadowLayer_iter hC (by omega), shadowLayer_iter hJ (by omega)]
      exact iterated_kk (fun _ h => hJ _ h) hc.le hi
    rw [← hc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkk) hw)
    have hsplit := card_deletion_add_card_lastLink C
    have hshadow := card_deletion_add_card_lastLink (shadowLayer (d+1) C)
    have hdel := card_le_card (down_del (C := C) (d := d+1))
    obtain hL | hL := (lastLink C).eq_empty_or_nonempty
    · rw [hL, card_empty, Nat.add_zero] at hsplit
      rw [← hsplit]
      apply le_trans (ih (uniform_deletion hC) (by omega) (fun j hj hj' => hline j hj (by omega)))
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hw
    · have hfull := deletion_full_of_link hi hL
      rw [hfull, card_layer] at hsplit
      rw [hfull, shadowLayer_full (by omega) (by omega), card_layer] at hdel
      have hLc : Uniform (lastLink C) t := by simpa using uniform_lastLink hC
      have hnorm := normalized_shadow hLc hdt
      have hcap := card_bound hLc
      have hpos : 0 < bin m t := by exact_mod_cast Nat.choose_pos (show t ≤ m by omega)
      let θ : ℚ := (lastLink C).card / bin m t
      have h0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg _) hpos.le
      have h1 : θ ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hcap)
      have hθ : θ * bin m t = (lastLink C).card := div_mul_cancel₀ _ hpos.ne'
      have hθd : θ * bin m d ≤ (shadowLayer d (lastLink C)).card := by
        apply le_of_mul_le_mul_right (a := bin m t) _ hpos
        rw [mul_right_comm, hθ]
        exact_mod_cast hnorm
      have L0 := hline m ham (by omega)
      have L1 := hline (m+1) (by omega) le_rfl
      rw [bin_succ, bin_succ] at L1
      have hsplit' : bin m (t+1) + θ * bin m t = C.card := by rw [hθ]; exact_mod_cast hsplit
      have hsize : bin m (d+1) + θ * bin m d ≤ (shadowLayer (d+1) C).card := by
        apply le_trans (add_le_add le_rfl hθd)
        exact_mod_cast (show m.choose (d+1) + (shadowLayer d (lastLink C)).card ≤ _ from
          (Nat.add_le_add hdel (card_le_card down_link)).trans hshadow.le)
      rw [← hsplit']
      apply le_trans _ (mul_le_mul_of_nonneg_left hsize hw)
      linarith only [mul_le_mul_of_nonneg_left L0 (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_left L1 h0]

/-- Successive slopes `C(i,d)/C(i,t)` decrease with the ground set size. -/
private lemma slope_order {i j d t : ℕ} (hij : i ≤ j) (hdt : d ≤ t) :
    bin j d * bin i t ≤ bin i d * bin j t := by
  suffices h : j.choose d * i.choose t ≤ i.choose d * j.choose t by exact_mod_cast h
  apply Nat.le_of_mul_le_mul_right (c := t.choose d) _ (Nat.choose_pos hdt)
  rw [Nat.mul_assoc, Nat.choose_mul hdt, Nat.mul_assoc _ (j.choose t), Nat.choose_mul hdt]
  calc
    _ = i.choose d * (j.choose d * (i-d).choose (t-d)) := by ring
    _ ≤ _ := by gcongr

/-- Add successive slope comparisons, first from `a` to `j`, then from `j` to `m`. -/
private lemma endpoint_chord {a j m d t : ℕ} (haj : a ≤ j) (hjm : j ≤ m) (hdt : d ≤ t) :
    (bin m (d+1) - bin j (d+1)) * (bin m (t+1) - bin a (t+1)) ≤
    (bin m (t+1) - bin j (t+1)) * (bin m (d+1) - bin a (d+1)) := by
  have step (i : ℕ) (hji : j ≤ i) :
      bin i d * (bin j (t+1) - bin a (t+1)) ≤ bin i t * (bin j (d+1) - bin a (d+1)) := by
    clear hjm
    induction j, haj using Nat.le_induction with
    | base => simp
    | succ j haj ih =>
      have h := ih (by omega)
      rw [bin_succ j t, bin_succ j d]
      linarith only [h, slope_order (i := j) (by omega : j ≤ i) hdt]
  suffices H : (bin m (d+1) - bin j (d+1)) * (bin j (t+1) - bin a (t+1)) ≤
      (bin m (t+1) - bin j (t+1)) * (bin j (d+1) - bin a (d+1)) by linarith only [H]
  induction m, hjm using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    rw [bin_succ m d, bin_succ m t]
    linarith only [ih, step m hjm]

/-- The integer endpoint of Kruskal–Katona in layer notation. -/
theorem shadow_endpoint {a m d t : ℕ} {J : Family m} (hd : d ≤ t) (ht : t ≤ a) (ha : a ≤ m)
    (hJ : Uniform J t) (hj : a.choose t ≤ J.card) : a.choose d ≤ (shadowLayer d J).card := by
  rw [shadowLayer_iter hJ hd]
  simpa only [Nat.sub_sub_self hd] using kruskal_katona_lovasz_form (i := t-d) (by omega) ht ha
    (show (J : Set (Finset (Fin m))).Sized t from fun _ h => hJ _ h) hj

/-- **Discrete shadow interpolation.** Above the `a.choose t` endpoint the fraction
of the interval missing in layer `d` is at most that missing in layer `t`. This is
not an application of the integer-endpoint bound rounded down. -/
theorem discrete_shadow_interpolation {a m d t : ℕ} {J : Family m} (hd : d ≤ t) (ht : t ≤ a)
    (ha : a ≤ m) (hJ : Uniform J t) (hj : a.choose t ≤ J.card) :
    (m.choose d - (shadowLayer d J).card) * (m.choose t - a.choose t) ≤
      (m.choose t - J.card) * (m.choose d - a.choose d) := by
  cases d with
  | zero =>
    have h := shadow_endpoint hd ht ha hJ hj
    simp only [Nat.choose_zero_right] at h ⊢
    rw [Nat.sub_eq_zero_of_le h]; simp
  | succ d =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    let q := bin m (d+1) - bin a (d+1)
    let w := bin m (t+1) - bin a (t+1)
    have h := shadow_minorant (by omega : d ≤ t) ht ha q (w * bin m (d+1) - q * bin m (t+1)) w
      (sub_nonneg.mpr (bin_mono ha _)) hJ hj (by
        intro j haj hjm
        dsimp only [w, q]
        linarith only [endpoint_chord haj hjm (by omega : d ≤ t)])
    dsimp only [w, q] at h
    apply (Nat.cast_le (α := ℚ)).mp
    simp only [Nat.cast_mul, Nat.cast_sub (card_bound uniform_shadowLayer), Nat.cast_sub (card_bound hJ),
      Nat.cast_sub (Nat.choose_le_choose _ ha)]
    linarith only [h]

private lemma add_le_layer {m d : ℕ} {A B : Family m} (hA : Uniform A d) (hB : Uniform B d)
    (h : Disjoint A B) : A.card + B.card ≤ m.choose d := by
  rw [← card_union_of_disjoint h, ← card_layer]
  exact card_le_card (union_subset (sub_layer hA) (sub_layer hB))

/-- Missing `r`-sets in the core cannot have last links in their shadow. -/
theorem disjoint_missing_shadow {m t : ℕ} {D : Family (m+1)} (hs : IsShifted D) :
    Disjoint (lastLink D) (shadowLayer t (layer m (t+1) \ deletion D)) := by
  apply disjoint_left.mpr
  intro b hb hdown
  obtain ⟨hc, e, he, hbe⟩ := mem_shadowLayer.mp hdown
  obtain ⟨hec, hmiss⟩ := mem_sdiff.mp he
  obtain ⟨x, hx, rfl⟩ := exists_eq_insert_iff.mpr ⟨hbe, by rw [hc, mem_layer.mp hec]⟩
  apply hmiss
  rw [mem_deletion, map_insert]
  exact complete_lastLink hs hb (fun h => hx ((mem_map' Fin.castSuccEmb).mp h))

/-- If the core deficit exceeds the star deficit, the ordinary KK endpoint
caps the link at the star link, regardless of the slope hypothesis. -/
theorem lastLink_cap_of_deficit {m t a : ℕ} {D : Family (m+1)} (hs : IsShifted D)
    (hu : Uniform D (t+1)) (hta : t+1 ≤ a) (ham : a ≤ m)
    (hg : a.choose (t+1) ≤ m.choose (t+1) - (deletion D).card) :
    (lastLink D).card ≤ m.choose t - a.choose t := by
  let G := layer m (t+1) \ deletion D
  have hG : Uniform G (t+1) := fun _ h => mem_layer.mp (mem_sdiff.mp h).1
  have hcard : G.card = m.choose (t+1) - (deletion D).card := by
    rw [card_sdiff_of_subset (sub_layer (uniform_deletion hu)), card_layer]
  have hk := shadow_endpoint (d := t) (by omega) hta ham hG (hcard ▸ hg)
  have hsize := add_le_layer (by simpa using uniform_lastLink hu : Uniform (lastLink D) t)
    uniform_shadowLayer (disjoint_missing_shadow (t := t) hs)
  change (lastLink D).card + (shadowLayer t G).card ≤ m.choose t at hsize
  omega

private lemma choose_strict {t a m : ℕ} (ht : 0 < t) (ha : t ≤ a) (ham : a < m) :
    a.choose t < m.choose t := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  apply lt_of_lt_of_le _ (Nat.choose_le_choose (t+1) ham)
  rw [Nat.choose_succ_succ]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

/-- A single interpolation parameter controls both the link and the core deficit.
We can take `z = p/u`: the cap follows either by the slope or by the KK endpoint. -/
private lemma link_parameter {m t a : ℕ} {D : Family (m+1)} (hs : IsShifted D)
    (hu : Uniform D (t+1)) (ht : 0 < t) (hta : t+1 ≤ a) (ham : a < m)
    (hslope : a.choose (t+1) * (lastLink D).card ≤
      (m.choose t - a.choose t) * (m.choose (t+1) - (deletion D).card)) :
    ∃ z : ℚ, 0 ≤ z ∧ z ≤ 1 ∧ z * bin a (t+1) ≤ bin m (t+1) - (deletion D).card ∧
      (lastLink D).card = z * (bin m t - bin a t) := by
  have hH : 0 < a.choose (t+1) := Nat.choose_pos hta
  have huPos := choose_strict ht (by omega : t ≤ a) ham
  have cap : (lastLink D).card ≤ m.choose t - a.choose t := by
    by_cases hg : a.choose (t+1) ≤ m.choose (t+1) - (deletion D).card
    · exact lastLink_cap_of_deficit hs hu hta ham.le hg
    · exact Nat.le_of_mul_le_mul_right (by
        rw [mul_comm (lastLink D).card]
        exact hslope.trans (Nat.mul_le_mul_left _ (le_of_not_ge hg))) hH
  have hpos : 0 < bin m t - bin a t := sub_pos.mpr (by exact_mod_cast huPos)
  let z : ℚ := (lastLink D).card / (bin m t - bin a t)
  have hz : z * (bin m t - bin a t) = (lastLink D).card := div_mul_cancel₀ _ hpos.ne'
  refine ⟨z, div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_, ?_, hz.symm⟩
  · rw [← Nat.cast_sub huPos.le]; exact_mod_cast cap
  · have H := (Nat.cast_le (α := ℚ)).mpr hslope
    simp only [Nat.cast_mul, Nat.cast_sub huPos.le, Nat.cast_sub (card_bound (uniform_deletion hu))] at H
    apply le_of_mul_le_mul_right (a := bin m t - bin a t) _ hpos
    rw [mul_right_comm, hz]
    linarith only [H]

/- ### Restriction and traces on the initial `m` vertices -/

/-- Induced subfamily on the initial `m` vertices (unlike a trace, keep only whole edges). -/
def restrictTo {m n : ℕ} (h : m ≤ n) (F : Family n) : Family m :=
  univ.filter fun e => e.map (Fin.castLEEmb h) ∈ F

@[simp] theorem mem_restrictTo {m n : ℕ} {h : m ≤ n} {F : Family n} {e : Finset (Fin m)} :
    e ∈ restrictTo h F ↔ e.map (Fin.castLEEmb h) ∈ F := by simp [restrictTo]

private lemma uniform_restrict {m n r : ℕ} {h : m ≤ n} {F : Family n} (hu : Uniform F r) :
    Uniform (restrictTo h F) r := fun _ he => by simpa using hu _ (mem_restrictTo.mp he)

private lemma shifted_restrict {m n : ℕ} {h : m ≤ n} {F : Family n} (hs : IsShifted F) :
    IsShifted (restrictTo h F) := by
  intro e he i j hij hj hi
  rw [mem_restrictTo, map_insert, map_erase]
  exact hs (mem_restrictTo.mp he) (show Fin.castLE h i < Fin.castLE h j from hij)
    (mem_map_of_mem _ hj) (fun hx => hi ((mem_map' _).mp hx))

private lemma noMatching_restrict {m n k : ℕ} {h : m ≤ n} {F : Family n} (hm : NoMatching F k) :
    NoMatching (restrictTo h F) k := by
  rintro ⟨M, hM, hc, hd⟩
  let f := Fin.castLEEmb h
  apply hm ⟨M.image (map f), ?_, (card_image_of_injective _ (map_injective f)).trans hc, ?_⟩
  · intro e he
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    exact mem_restrictTo.mp (hM hb)
  · intro e he b hb heb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact (disjoint_map f).mpr (hd hx hy fun eq => heb (congrArg (map f) eq))

/-- The trace of an edge on the first `m` vertices, relabeled on `Fin m`. -/
def traceOn {m n : ℕ} (h : m ≤ n) (e : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun i => Fin.castLE h i ∈ e

@[simp] theorem mem_traceOn {m n : ℕ} {h : m ≤ n} {e : Finset (Fin n)} {i : Fin m} :
    i ∈ traceOn h e ↔ Fin.castLE h i ∈ e := by simp [traceOn]

/-- Distinct traces of cardinality `d` (not counted with multiplicity). -/
def traces {m n : ℕ} (h : m ≤ n) (d : ℕ) (F : Family n) : Family m :=
  (F.image (traceOn h)).filter fun b => b.card = d

@[simp] theorem mem_traces {m n d : ℕ} {h : m ≤ n} {F : Family n} {b : Finset (Fin m)} :
    b ∈ traces h d F ↔ b.card = d ∧ ∃ e ∈ F, traceOn h e = b := by
  simp [traces, and_comm]

private lemma trace_map_subset {m n : ℕ} (h : m ≤ n) (e : Finset (Fin n)) :
    (traceOn h e).map (Fin.castLEEmb h) ⊆ e := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  exact mem_traceOn.mp hi

private lemma trace_of_map {m n : ℕ} (h : m ≤ n) (b : Finset (Fin m)) :
    traceOn h (b.map (Fin.castLEEmb h)) = b := by
  ext i; exact mem_traceOn.trans (mem_map' _)

private lemma map_core {m n : ℕ} (h : m+1 ≤ n) (b : Finset (Fin m)) :
    (b.map Fin.castSuccEmb).map (Fin.castLEEmb h) = b.map (Fin.castLEEmb (by omega : m ≤ n)) := by
  rw [map_map]; rfl

private lemma mem_core {m n : ℕ} (h : m+1 ≤ n) {F : Family n} {b : Finset (Fin m)} :
    b ∈ deletion (restrictTo h F) ↔ b.map (Fin.castLEEmb (by omega : m ≤ n)) ∈ F := by
  rw [mem_deletion, mem_restrictTo, map_core]

private lemma mem_link {m n : ℕ} (h : m+1 ≤ n) {F : Family n} {b : Finset (Fin m)} :
    b ∈ lastLink (restrictTo h F) ↔
      insert (⟨m, h⟩ : Fin n) (b.map (Fin.castLEEmb (by omega : m ≤ n))) ∈ F := by
  rw [mem_lastLink, mem_restrictTo, map_insert, map_core]; rfl

/-- Replacing several outside vertices by earlier vertices. The number of vertices
of the original edge outside the target strictly decreases at each elementary move. -/
private lemma move_to {n : ℕ} {F : Family n} (hs : IsShifted F) {e b : Finset (Fin n)}
    (he : e ∈ F) (hc : b.card = e.card) (hleft : ∀ i ∈ b, ∀ j ∈ e, j ∉ b → i < j) : b ∈ F := by
  by_cases hsub : e ⊆ b
  · rwa [← eq_of_subset_of_card_le hsub hc.le]
  obtain ⟨j, hje, hjb⟩ := not_subset.mp hsub
  have hnot : ¬ b ⊆ e := fun h => hjb (eq_of_subset_of_card_le h hc.ge ▸ hje)
  obtain ⟨i, hib, hie⟩ := not_subset.mp hnot
  have hnew := hs he (hleft i hib j hje hjb) hje hie
  have hdist : insert i (e.erase j) \ b = (e \ b).erase j := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_erase]
    grind
  apply move_to hs hnew
  · rw [card_insert_of_notMem (fun h => hie (mem_of_mem_erase h)), card_erase_add_one hje, hc]
  · intro u hu v hv hvb
    have hvi : v ≠ i := fun eq => hvb (eq ▸ hib)
    exact hleft u hu v (mem_of_mem_erase (mem_of_mem_insert_of_ne hv hvi)) hvb
termination_by (e \ b).card
decreasing_by rw [hdist]; exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hje, hjb⟩)

private lemma boundary_notMem {m n : ℕ} (h : m+1 ≤ n) (b : Finset (Fin m)) :
    (⟨m, h⟩ : Fin n) ∉ b.map (Fin.castLEEmb (by omega : m ≤ n)) := by
  rintro hx
  obtain ⟨i, _, eq⟩ := mem_map.mp hx
  exact i.isLt.ne (congrArg Fin.val eq)

/-- Every core `t`-superset of the trace of an edge of rank `t+1` belongs to the
last link of the restriction to the first `m+1` vertices. -/
theorem complete_trace {m n t : ℕ} {F : Family n} (h : m+1 ≤ n) (hs : IsShifted F)
    (hu : Uniform F (t+1)) {e : Finset (Fin n)} (he : e ∈ F) {b : Finset (Fin m)}
    (hb : b.card = t) (hsub : traceOn (by omega : m ≤ n) e ⊆ b) :
    b ∈ lastLink (restrictTo h F) := by
  apply (mem_link h).mpr (move_to hs he ?_ ?_)
  · rw [card_insert_of_notMem (boundary_notMem h b), card_map, hb, hu _ he]
  · intro i hi j hj hjb
    have hil : i.val ≤ m := by
      obtain rfl | hi := mem_insert.mp hi
      · exact le_rfl
      obtain ⟨v, _, rfl⟩ := mem_map.mp hi
      exact v.isLt.le
    have hjl : m < j.val := by
      by_contra! hle
      obtain hlt | heq := hle.lt_or_eq
      · let x : Fin m := ⟨j.val, hlt⟩
        have hx : x ∈ traceOn (by omega : m ≤ n) e := mem_traceOn.mpr hj
        exact hjb (mem_insert_of_mem (mem_map_of_mem _ (hsub hx)))
      · exact hjb (mem_insert.mpr (Or.inl (Fin.ext heq)))
    exact hil.trans_lt hjl

/-- The top trace layer is exactly the core. -/
theorem traces_top {m n r : ℕ} {F : Family n} (h : m+1 ≤ n) (hu : Uniform F r) :
    traces (by omega : m ≤ n) r F = deletion (restrictTo h F) := by
  have hmn : m ≤ n := by omega
  ext b
  rw [mem_traces, mem_core]
  constructor
  · rintro ⟨hc, e, he, rfl⟩
    have eq := eq_of_subset_of_card_le (trace_map_subset hmn e) (by rw [card_map, hc, hu _ he])
    rwa [eq]
  · intro hb
    exact ⟨by simpa using hu _ hb, _, hb, trace_of_map hmn b⟩

/-- The next trace layer is exactly the last link (even if `n` exceeds `m+1`). -/
theorem traces_link {m n t : ℕ} {F : Family n} (h : m+1 ≤ n) (hs : IsShifted F)
    (hu : Uniform F (t+1)) : traces (by omega : m ≤ n) t F = lastLink (restrictTo h F) := by
  have hmn : m ≤ n := by omega
  ext b
  constructor
  · intro hb
    obtain ⟨hc, e, he, rfl⟩ := mem_traces.mp hb
    exact complete_trace h hs hu he hc (Subset.rfl)
  · intro hb
    have hc := uniform_lastLink (uniform_restrict hu) b hb
    apply mem_traces.mpr ⟨by simpa using hc, _, (mem_link h).mp hb, ?_⟩
    ext i
    rw [mem_traceOn, mem_insert, or_iff_right (by exact fun eq => i.isLt.ne (congrArg Fin.val eq))]
    exact mem_map' (Fin.castLEEmb hmn)

/-- All smaller traces avoid the corresponding shadow of the missing link layer. -/
theorem disjoint_trace_shadow {m n d t : ℕ} {F : Family n} (h : m+1 ≤ n) (hs : IsShifted F)
    (hu : Uniform F (t+1)) : Disjoint (traces (by omega : m ≤ n) d F)
      (shadowLayer d (layer m t \ lastLink (restrictTo h F))) := by
  apply disjoint_left.mpr
  intro b hb hdown
  obtain ⟨_, e, he, rfl⟩ := mem_traces.mp hb
  obtain ⟨_, B, hB, hsub⟩ := mem_shadowLayer.mp hdown
  obtain ⟨hc, hmiss⟩ := mem_sdiff.mp hB
  exact hmiss (complete_trace h hs hu he (mem_layer.mp hc) hsub)

/-- Normalized traces are controlled by the *same* link, not by separate
matching hypotheses at each smaller rank. Includes the empty-trace layer `d=0`. -/
theorem trace_comparison {m n a d t : ℕ} {F : Family n} (h : m+1 ≤ n) (hs : IsShifted F)
    (hu : Uniform F (t+1)) (hd : d ≤ t) (hta : t ≤ a) (ham : a ≤ m)
    (hcap : (lastLink (restrictTo h F)).card ≤ m.choose t - a.choose t) :
    (traces (by omega : m ≤ n) d F).card * (m.choose t - a.choose t) ≤
      (lastLink (restrictTo h F)).card * (m.choose d - a.choose d) := by
  let L := lastLink (restrictTo h F)
  let J := layer m t \ L
  have hL : Uniform L t := by simpa [L] using uniform_lastLink (uniform_restrict (h := h) hu)
  have hJ : Uniform J t := fun _ hb => mem_layer.mp (mem_sdiff.mp hb).1
  have hcard : J.card = m.choose t - L.card := by rw [card_sdiff_of_subset (sub_layer hL), card_layer]
  have htcap : L.card ≤ m.choose t := card_bound hL
  change L.card ≤ _ at hcap
  have hj : a.choose t ≤ J.card := by rw [hcard]; have := Nat.choose_le_choose t ham; omega
  have hi := discrete_shadow_interpolation hd hta ham hJ hj
  rw [hcard, Nat.sub_sub_self htcap] at hi
  apply le_trans _ hi
  apply Nat.mul_le_mul_right
  have hdis := disjoint_trace_shadow (d := d) h hs hu
  have H := add_le_layer (fun _ hb => (mem_traces.mp hb).1) uniform_shadowLayer hdis
  change (traces _ d F).card + (shadowLayer d J).card ≤ _ at H
  omega

/- ### Counting extensions and the star convolution -/

private def tailVertices {m n : ℕ} (h : m ≤ n) : Finset (Fin n) :=
  (univ.map (Fin.castLEEmb h))ᶜ

private lemma card_tail {m n : ℕ} (h : m ≤ n) : (tailVertices h).card = n-m := by
  simp [tailVertices, card_compl]

private lemma edge_split {m n : ℕ} (h : m ≤ n) (e : Finset (Fin n)) :
    (traceOn h e).map (Fin.castLEEmb h) ∪ (e ∩ tailVertices h) = e := by
  ext x
  by_cases hx : x ∈ univ.map (Fin.castLEEmb h)
  · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    simp [tailVertices, Fin.castLEEmb_apply]
  · have hnot : x ∉ (traceOn h e).map (Fin.castLEEmb h) := fun h' =>
      hx (map_subset_map.mpr (subset_univ _) h')
    simp [tailVertices, hx, hnot]

private lemma edge_parts_card {m n : ℕ} (h : m ≤ n) (e : Finset (Fin n)) :
    (traceOn h e).card + (e ∩ tailVertices h).card = e.card := by
  have hd : Disjoint ((traceOn h e).map (Fin.castLEEmb h)) (e ∩ tailVertices h) :=
    disjoint_compl_right.mono (map_subset_map.mpr (subset_univ _)) inter_subset_right
  simpa only [card_union_of_disjoint hd, card_map] using congrArg card (edge_split h e)

/-- Count by distinct traces and bound the number of extensions of each trace
by a binomial coefficient in the outside vertices. No shifting assumption. -/
theorem card_le_trace_sum {m n r : ℕ} {F : Family n} (h : m ≤ n) (hu : Uniform F r) :
    F.card ≤ ∑ d ∈ range (r+1), (traces h d F).card * (n-m).choose (r-d) := by
  let size (e : Finset (Fin n)) := (traceOn h e).card
  have decomp := card_eq_sum_card_fiberwise (f := size) (s := F) (t := range (r+1)) (by
    intro e he
    have := edge_parts_card h e
    rw [hu _ he] at this
    exact mem_range.mpr (by dsimp [size]; omega))
  rw [decomp]
  apply sum_le_sum
  intro d _
  calc
    _ ≤ ((traces h d F) ×ˢ (tailVertices h).powersetCard (r-d)).card := by
      apply card_le_card_of_injOn (fun e : Finset (Fin n) => (traceOn h e, e ∩ tailVertices h))
      · intro e he
        obtain ⟨he, hc⟩ := mem_filter.mp he
        apply mem_product.mpr ⟨mem_traces.mpr ⟨hc, e, he, rfl⟩, mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩⟩
        have H := edge_parts_card h e
        change (traceOn h e).card = d at hc
        rw [hu _ he, hc] at H
        change (e ∩ tailVertices h).card = r-d
        omega
      · intro e _ b _ eq
        rw [← edge_split h e, ← edge_split h b, Prod.mk.inj eq |>.1, Prod.mk.inj eq |>.2]
    _ = _ := by rw [card_product, card_powersetCard, card_tail]

/-- Vandermonde for the family meeting `[s]`, with the all-core term separated. -/
theorem star_vandermonde {s m n : ℕ} (hs : s ≤ m) (hm : m ≤ n) (r : ℕ) :
    (∑ d ∈ range r, starCount m s d * (n-m).choose (r-d)) + starCount m s r = starCount n s r := by
  have conv (a : ℕ) : (a+(n-m)).choose r = ∑ d ∈ range (r+1), a.choose d * (n-m).choose (r-d) := by
    rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hfull := conv m
  have hsmall := conv (m-s)
  rw [show m+(n-m) = n by omega] at hfull
  rw [show m-s+(n-m) = n-s by omega] at hsmall
  have sum : (∑ d ∈ range (r+1), starCount m s d * (n-m).choose (r-d)) + (n-s).choose r = n.choose r := by
    rw [hfull, hsmall, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [← Nat.add_mul, starCount, Nat.sub_add_cancel (Nat.choose_le_choose d (Nat.sub_le ..))]
  rw [sum_range_succ] at sum
  simp only [Nat.sub_self, Nat.choose_zero_right, mul_one] at sum
  unfold starCount at sum ⊢
  omega

/-- The complete linear tradeoff, using one parameter for the core and *all*
smaller traces. The smaller layers measure a fraction of the corresponding star layers. -/
def TraceTradeoff {m n : ℕ} (h : m ≤ n) (r s : ℕ) (F : Family n) : Prop :=
  ∃ z : ℚ, 0 ≤ z ∧ z ≤ 1 ∧
    (traces h r F).card + z * ((m-s).choose r : ℚ) ≤ (m.choose r : ℚ) ∧
    ∀ d < r, ((traces h d F).card : ℚ) ≤ z * (starCount m s d : ℚ)

/-- From the one-link slope of the *one restriction of this family*, obtain the
complete trace tradeoff. No matching-number inputs at lower ranks are needed. -/
theorem traceTradeoff_of_slope {m n t s : ℕ} {F : Family n} (h : m+1 ≤ n) (hs : IsShifted F)
    (hu : Uniform F (t+1)) (ht : 0 < t) (hroom : t+1 ≤ m-s) (hcut : m-s < m)
    (hslope : (m-s).choose (t+1) * (lastLink (restrictTo h F)).card ≤
      starCount m s t * (m.choose (t+1) - (deletion (restrictTo h F)).card)) :
    TraceTradeoff (by omega : m ≤ n) (t+1) s F := by
  let D := restrictTo h F
  obtain ⟨z, hz0, hz1, hzcore, hzlink⟩ := link_parameter (D := D) (shifted_restrict hs)
    (uniform_restrict hu) ht hroom hcut hslope
  have hU : 0 < starCount m s t := Nat.sub_pos_of_lt (choose_strict ht (by omega) hcut)
  have hp : ((lastLink D).card : ℚ) = z * (starCount m s t : ℚ) := by
    simpa only [starCount, Nat.cast_sub (Nat.choose_le_choose t hcut.le)] using hzlink
  refine ⟨z, hz0, hz1, ?_, ?_⟩
  · rw [traces_top h hu]; change ((deletion D).card : ℚ) + _ ≤ _
    linarith only [hzcore]
  · intro d hd
    have hcap : (lastLink D).card ≤ starCount m s t := by
      apply (Nat.cast_le (α := ℚ)).mp
      rw [hp]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) hz1
    have hcomp := trace_comparison h hs hu (by omega : d ≤ t) (by omega : t ≤ m-s) hcut.le hcap
    change (traces _ d F).card * starCount m s t ≤ (lastLink D).card * starCount m s d at hcomp
    have H := (Nat.cast_le (α := ℚ)).mpr hcomp
    rw [Nat.cast_mul, Nat.cast_mul, hp] at H
    apply le_of_mul_le_mul_right (a := (starCount m s t : ℚ)) _ (by exact_mod_cast hU)
    linarith only [H]

/-- For positive rank the zero layer in the tradeoff forbids an empty trace. -/
theorem traces_zero_of_tradeoff {m n r s : ℕ} {F : Family n} {h : m ≤ n} (hr : 0 < r)
    (htrade : TraceTradeoff h r s F) : traces h 0 F = ∅ := by
  obtain ⟨z, _, _, _, htr⟩ := htrade
  have hc := htr 0 hr
  simpa [starCount] using hc

/-- The trace extension count and Vandermonde give an affine bound with the very
same coefficient `z` as in the core and lower-layer inequalities. -/
theorem card_le_affine_of_traces {m n r s : ℕ} {F : Family n} (h : m ≤ n) (hu : Uniform F r)
    (hs : s ≤ m) (z : ℚ)
    (hcore : (traces h r F).card + z * ((m-s).choose r : ℚ) ≤ (m.choose r : ℚ))
    (htr : ∀ d < r, ((traces h d F).card : ℚ) ≤ z * (starCount m s d : ℚ)) :
    (F.card : ℚ) ≤ (1-z) * (m.choose r : ℚ) + z * (starCount n s r : ℚ) := by
  have hc := card_le_trace_sum h hu
  rw [sum_range_succ] at hc
  simp only [Nat.sub_self, Nat.choose_zero_right, mul_one] at hc
  have H := (Nat.cast_le (α := ℚ)).mpr hc
  push_cast at H
  have hsum : (∑ d ∈ range r, ((traces h d F).card : ℚ) * ((n-m).choose (r-d) : ℚ)) ≤
      z * ∑ d ∈ range r, (starCount m s d : ℚ) * ((n-m).choose (r-d) : ℚ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (htr _ (mem_range.mp hd)) (Nat.cast_nonneg _)
  have hV := congrArg (Nat.cast (R := ℚ)) (star_vandermonde hs h r)
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hV
  have hstar : (starCount m s r : ℚ) = bin m r - bin (m-s) r :=
    Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le ..))
  rw [hstar] at hV
  linarith only [H, hsum, hcore, congrArg (z * ·) hV]

/-- A complete trace tradeoff suffices: a convex combination of the clique and
star counts is bounded by their maximum. -/
theorem card_le_of_traceTradeoff {m n r s : ℕ} {F : Family n} (h : m ≤ n) (hu : Uniform F r)
    (hs : s ≤ m) (htrade : TraceTradeoff h r s F) :
    F.card ≤ max (m.choose r) (starCount n s r) := by
  obtain ⟨z, hz0, hz1, hcore, htr⟩ := htrade
  have hconv := card_le_affine_of_traces h hu hs z hcore htr
  apply (Nat.cast_le (α := ℚ)).mp
  let B : ℚ := (max (m.choose r) (starCount n s r) : ℕ)
  have hK : bin m r ≤ B := Nat.cast_le.mpr (le_max_left _ _)
  have hS : (starCount n s r : ℚ) ≤ B := Nat.cast_le.mpr (le_max_right _ _)
  change _ ≤ B
  linarith only [hconv, mul_le_mul_of_nonneg_left hK (sub_nonneg.mpr hz1), mul_le_mul_of_nonneg_left hS hz0]

private lemma perfect_cut {m r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hm : m+1 = r*k) :
    r ≤ m-(k-1) ∧ m-(k-1) < m ∧ k-1 ≤ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_mul] at hm
  have := Nat.mul_le_mul_left t hk
  omega

/-- In the nontrivial ranks the hypothesis need only be checked away from the
clique endpoint and *below* the star deficit. In the other cases it is automatic. -/
theorem lastLinkSlope_iff_small_deficit {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    LastLinkSlope r k ↔ ∀ {m : ℕ}, m+1 = r*k → ∀ D : Family (m+1),
      IsShifted D → Uniform D r → NoMatching D k → 0 < (lastLink D).card →
      m.choose r - (deletion D).card < (m-(k-1)).choose r →
      (m-(k-1)).choose r * (lastLink D).card ≤
        starCount m (k-1) (r-1) * (m.choose r - (deletion D).card) := by
  refine ⟨fun H _ hm D hs hu hM _ _ => H hm D hs hu hM, ?_⟩
  intro H m hm D hs hu hM
  by_cases hp : (lastLink D).card = 0
  · simp [hp]
  by_cases hg : m.choose r - (deletion D).card < (m-(k-1)).choose r
  · exact H hm D hs hu hM (Nat.pos_of_ne_zero hp) hg
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hcap := lastLink_cap_of_deficit hs hu (perfect_cut hr hk hm).1 (Nat.sub_le ..) (le_of_not_gt hg)
  simpa only [starCount, Nat.succ_sub_one, mul_comm (m.choose (t+1) - (deletion D).card)] using
    Nat.mul_le_mul (le_of_not_gt hg) hcap

/-- The nondegenerate last-link reduction. Only the slope at the given `r,k`, on
exactly `r*k` vertices, is used. -/
theorem upperBound_of_lastLinkSlope_nontrivial {r k n : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hn : r*k ≤ n) (hyp : LastLinkSlope r k) :
    UpperBound n r k (max ((r*k-1).choose r) (starCount n (k-1) r)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let m := (t+1)*k-1
  have hm : m+1 = (t+1)*k := by dsimp [m]; rw [Nat.add_mul]; omega
  have hmn : m+1 ≤ n := hm ▸ hn
  obtain ⟨hroom, hcut, hs⟩ := perfect_cut hr hk hm
  apply upperBound_iff_shifted.mpr
  intro F hshift hu hfree
  have hslope := hyp hm (restrictTo hmn F) (shifted_restrict hshift) (uniform_restrict hu)
    (noMatching_restrict hfree)
  exact card_le_of_traceTradeoff (m := m) (by omega) hu hs
    (traceTradeoff_of_slope hmn hshift hu (by omega) hroom hcut (by simpa using hslope))

private lemma singleton_rank_bound {n k : ℕ} {F : Family n} (hu : Uniform F 1) (hm : NoMatching F k) :
    F.card < k := by
  by_contra! h
  obtain ⟨M, hM, hc⟩ := exists_subset_card_eq h
  apply hm ⟨M, hM, hc, ?_⟩
  intro a ha b hb hab
  obtain ⟨x, rfl⟩ := card_eq_one.mp (hu a (hM ha))
  obtain ⟨y, rfl⟩ := card_eq_one.mp (hu b (hM hb))
  exact disjoint_singleton.mpr (fun eq => hab (congrArg singleton eq))

/-- **Conditional EMC upper bound.** Assuming just the last-link slope for the
pair `r,k`, every `r`-uniform family on `n ≥ r*k` with no `k`-matching has at most
the larger of the clique and star sizes. The small ranks and matching parameters
do not require any slope information. -/
theorem upperBound_of_lastLinkSlope {r k n : ℕ} (hn : r*k ≤ n) (hyp : LastLinkSlope r k) :
    UpperBound n r k (max ((r*k-1).choose r) (n.choose r - (n-(k-1)).choose r)) := by
  obtain hk | hk := lt_or_ge k 2
  · interval_cases k
    · intro F _ hm
      exact (hm ⟨∅, empty_subset _, rfl, by simp⟩).elim
    · intro F _ hm
      suffices F = ∅ by simp [this]
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hm ⟨{e}, singleton_subset_iff.mpr he, card_singleton _, by simp⟩
  obtain hr | hr := lt_or_ge r 2
  · interval_cases r
    · intro F hu _
      exact (card_bound hu).trans (by simp)
    · intro F hu hm
      apply le_trans _ (le_max_left _ _)
      have := singleton_rank_bound hu hm
      simp only [Nat.one_mul, Nat.choose_one_right]
      omega
  exact upperBound_of_lastLinkSlope_nontrivial hr hk hn hyp

/-- Edge-set version, using the matching and cardinality predicates for sets. -/
theorem setUpperBound_of_lastLinkSlope {r k n : ℕ} (hn : r*k ≤ n) (hyp : LastLinkSlope r k) :
    SetUpperBound n r k (max ((r*k-1).choose r) (n.choose r - (n-(k-1)).choose r)) :=
  upperBound_iff_set.mp (upperBound_of_lastLinkSlope hn hyp)

end Erdos1020.Trace
