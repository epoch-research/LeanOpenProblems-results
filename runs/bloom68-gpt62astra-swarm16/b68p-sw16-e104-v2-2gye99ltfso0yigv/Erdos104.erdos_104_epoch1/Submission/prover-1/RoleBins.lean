import FormalConjecturesUtil

/-!
# Homogeneous rank bins for tagged triples

An element of `T` is a *center label*, not a triple of site labels. Different
centers may carry the same triple. We only assume a codegree bound on pairs of
sites. Rank bins, on the other hand, are ordinary finsets of sites of `P`.
-/

namespace Erdos104.RoleBins

open Finset

variable {X Y : Type*}

/-- Zero-based rank by strict abscissa among the sites of `P`. -/
noncomputable def rank (P : Finset X) (x : X → ℝ) (p : X) : ℕ :=
  (P.filter fun q => x q < x p).card

/-- A whole width-`h` rank bin; sites need not occur in a retained triple. -/
noncomputable def rankBin (P : Finset X) (x : X → ℝ) (h u : ℕ) : Finset X :=
  P.filter fun p => rank P x p / h = u

@[simp] theorem mem_rankBin {P : Finset X} {x : X → ℝ} {h u : ℕ} {p : X} :
    p ∈ rankBin P x h u ↔ p ∈ P ∧ rank P x p / h = u := mem_filter

theorem rank_lt_card {P : Finset X} {x : X → ℝ} {p : X} (hp : p ∈ P) :
    rank P x p < P.card := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset _ _)).2 ⟨p, hp, by simp⟩

theorem rank_le_of_le {P : Finset X} {x : X → ℝ} {p q : X} (hpq : x p ≤ x q) :
    rank P x p ≤ rank P x q := by
  apply card_le_card
  intro z hz
  obtain ⟨hzP, hzlt⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hzP, hzlt.trans_le hpq⟩

theorem rank_lt_of_lt {P : Finset X} {x : X → ℝ} {p q : X} (hp : p ∈ P) (hpq : x p < x q) :
    rank P x p < rank P x q := by
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).2 ⟨p, mem_filter.mpr ⟨hp, hpq⟩, by simp⟩
  intro z hz
  obtain ⟨hzP, hzlt⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hzP, hzlt.trans hpq⟩

theorem rank_injOn {P : Finset X} {x : X → ℝ} (hx : Set.InjOn x ↑P) :
    Set.InjOn (rank P x) ↑P := by
  intro p hp q hq heq
  apply hx hp hq
  rcases lt_trichotomy (x p) (x q) with h | h | h
  · exact ((rank_lt_of_lt hp h).ne heq).elim
  · exact h
  · exact ((rank_lt_of_lt hq h).ne heq.symm).elim

/-- The remainder of the rank is an injective coordinate within a single bin. -/
theorem card_rankBin_le {P : Finset X} {x : X → ℝ} (hx : Set.InjOn x ↑P)
    {h : ℕ} (hh : 0 < h) (u : ℕ) : (rankBin P x h u).card ≤ h := by
  let f (p : X) := rank P x p % h
  have hf : Set.MapsTo f ↑(rankBin P x h u) ↑(range h) := fun _ _ =>
    mem_range.mpr (Nat.mod_lt _ hh)
  have hi : Set.InjOn f ↑(rankBin P x h u) := by
    intro p hp q hq he
    have hp' := mem_filter.mp (show p ∈ rankBin P x h u from hp)
    have hq' := mem_filter.mp (show q ∈ rankBin P x h u from hq)
    apply rank_injOn hx hp'.1 hq'.1
    have hd := hp'.2.trans hq'.2.symm
    change rank P x p % h = rank P x q % h at he
    calc
      _ = rank P x p % h + h * (rank P x p / h) := (Nat.mod_add_div ..).symm
      _ = rank P x q % h + h * (rank P x q / h) := by rw [he, hd]
      _ = _ := Nat.mod_add_div ..
  simpa using card_le_card_of_injOn f hf hi

theorem rankBin_subset (P : Finset X) (x : X → ℝ) (h u : ℕ) : rankBin P x h u ⊆ P :=
  filter_subset _ _

theorem disjoint_rankBin (P : Finset X) (x : X → ℝ) (h : ℕ) {u v : ℕ} (hne : u ≠ v) :
    Disjoint (rankBin P x h u) (rankBin P x h v) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact hne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

theorem lt_of_mem_rankBins {P : Finset X} {x : X → ℝ} {h u v : ℕ} (huv : u < v)
    {a b : X} (ha : a ∈ rankBin P x h u) (hb : b ∈ rankBin P x h v) : x a < x b := by
  by_contra! hba
  apply huv.not_ge
  rw [← (mem_filter.mp ha).2, ← (mem_filter.mp hb).2]
  exact Nat.div_le_div_right (rank_le_of_le hba)

/-- All original center labels whose tags contain both specified sites. -/
noncomputable def pairCenters (T : Finset Y) (w : Y → Fin 3 → X) (p q : X) : Finset Y := by
  classical
  exact T.filter fun e => (∃ i, w e i = p) ∧ ∃ j, w e j = q

@[simp] theorem mem_pairCenters {T : Finset Y} {w : Y → Fin 3 → X} {p q : X} {e : Y} :
    e ∈ pairCenters T w p q ↔ e ∈ T ∧ (∃ i, w e i = p) ∧ ∃ j, w e j = q := by
  classical exact mem_filter

/-- Bad centers for a site coloring `b`: at least two slots have the same color. -/
noncomputable def collided (T : Finset Y) (w : Y → Fin 3 → X) (b : X → ℕ) : Finset Y := by
  classical
  exact T.filter fun e => ¬ Function.Injective (fun i => b (w e i))

/-- If every color contains at most `h` sites, at most `2 n h` centers collide.
Charge a center to *any* ordered pair of distinct same-color sites that it uses;
we only need a cover, not a single-valued charging rule. -/
theorem card_collided_le {P : Finset X} {T : Finset Y} {w : Y → Fin 3 → X} {b : X → ℕ}
    {h : ℕ} (hinj : ∀ e ∈ T, Function.Injective (w e)) (hsites : ∀ e ∈ T, ∀ i, w e i ∈ P)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (pairCenters T w p q).card ≤ 2)
    (hload : ∀ u, (P.filter fun p => b p = u).card ≤ h) :
    (collided T w b).card ≤ P.card * (h * 2) := by
  classical
  let near (p : X) := (P.filter fun q => b q = b p).erase p
  let charges (p : X) := (near p).biUnion fun q => pairCenters T w p q
  have cover : collided T w b ⊆ P.biUnion charges := by
    intro e he
    obtain ⟨heT, hbad⟩ := mem_filter.mp he
    unfold Function.Injective at hbad
    push Not at hbad
    obtain ⟨i, j, hij, hne⟩ := hbad
    have hdiff : w e j ≠ w e i := fun h => hne (hinj e heT h.symm)
    apply mem_biUnion.mpr
    refine ⟨w e i, hsites e heT i, mem_biUnion.mpr ⟨w e j, ?_, ?_⟩⟩
    · exact mem_erase.mpr ⟨hdiff, mem_filter.mpr ⟨hsites e heT j, hij.symm⟩⟩
    · exact mem_filter.mpr ⟨heT, ⟨i, rfl⟩, j, rfl⟩
  have hnear (p : X) : (near p).card ≤ h :=
    (card_le_card (erase_subset _ _)).trans (hload (b p))
  have hcharges (p : X) (hp : p ∈ P) : (charges p).card ≤ h * 2 := by
    calc
      _ ≤ ∑ q ∈ near p, (pairCenters T w p q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ near p, 2 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hne, hq'⟩ := mem_erase.mp hq
        exact hpair p hp q (mem_filter.mp hq').1 hne.symm
      _ ≤ _ := by simpa using Nat.mul_le_mul_right 2 (hnear p)
  calc
    _ ≤ (P.biUnion charges).card := card_le_card cover
    _ ≤ ∑ p ∈ P, (charges p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ P, h * 2 := sum_le_sum hcharges
    _ = _ := by simp

/-- Width of a rank bin for the density parameter `K`. -/
def width (n K : ℕ) : ℕ := max 1 (n / (24 * K))

/-- The final density coefficient, independent of the number of sites. -/
def coeff (K : ℕ) : ℕ := 2 * K * (96 * K) ^ 3

theorem width_bounds {n K : ℕ} (hK : 1 ≤ K) (hn : 24 * K ≤ n) :
    0 < width n K ∧ width n K * (24 * K) ≤ n ∧ n < 48 * K * width n K := by
  have hk : 0 < 24 * K := by omega
  have hh := Nat.div_pos hn hk
  rw [width, max_eq_right hh]
  refine ⟨hh, Nat.div_mul_le_self .., ?_⟩
  calc
    n < n / (24 * K) * (24 * K) + 24 * K := Nat.lt_div_mul_add hk
    _ = (n / (24 * K) + 1) * (24 * K) := by ring
    _ ≤ (2 * (n / (24 * K))) * (24 * K) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem good_density {n K g d t h : ℕ} (hdense : n ^ 2 ≤ K * t)
    (hcard : g + d = t) (hbad : d ≤ n * (h * 2)) (hh : h * (24 * K) ≤ n) :
    n ^ 2 ≤ 2 * K * g := by
  have hsm : h * (4 * K) ≤ n := (Nat.mul_le_mul_left h (show 4 * K ≤ 24 * K by omega)).trans hh
  have hcost : 2 * (K * d) ≤ n ^ 2 := calc
    _ ≤ 2 * (K * (n * (h * 2))) := by gcongr
    _ = n * (h * (4 * K)) := by ring
    _ ≤ n * n := Nat.mul_le_mul_left _ hsm
    _ = _ := (sq n).symm
  rw [← hcard, Nat.mul_add] at hdense
  rw [Nat.mul_assoc]
  omega

/-- Use a largest *realized* tag, avoiding rounding losses when the average
class size is less than one. -/
private theorem large_fiber {Z : Type*} [DecidableEq Z] {G : Finset Y} {tags : Finset Z}
    (key : Y → Z) (hG : G.Nonempty) (hkey : ∀ e ∈ G, key e ∈ tags) :
    ∃ e ∈ G, G.card ≤ tags.card * (G.filter fun u => key u = key e).card := by
  let load (v : Z) := (G.filter fun u => key u = v).card
  obtain ⟨e, he, hm⟩ := G.exists_max_image (fun e => load (key e)) hG
  refine ⟨e, he, ?_⟩
  calc
    G.card = ∑ v ∈ G.image key, load v := card_eq_sum_card_image ..
    _ ≤ ∑ _v ∈ G.image key, load (key e) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      exact hm u hu
    _ = (G.image key).card * load (key e) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (image_subset_iff.mpr hkey))

/-- Before reordering the slots, retain one class of the ordered three bin/sign
pairs. The original centers and the original order of their slots are preserved. -/
theorem exists_dense_tag (P : Finset X) (T : Finset Y) (w : Y → Fin 3 → X)
    (x : X → ℝ) (s : Y → Fin 3 → Bool) (K : ℕ) (hK : 1 ≤ K) (hn : 24 * K ≤ P.card)
    (hdense : P.card ^ 2 ≤ K * T.card) (hinj : ∀ e ∈ T, Function.Injective (w e))
    (hsites : ∀ e ∈ T, ∀ i, w e i ∈ P)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (pairCenters T w p q).card ≤ 2)
    (hx : Set.InjOn x ↑P) :
    ∃ (H : Finset Y) (u : Fin 3 → ℕ) (σ : Fin 3 → Bool), H ⊆ T ∧ H.Nonempty ∧ Function.Injective u ∧
      (∀ i, u i < 48 * K) ∧
      (∀ e ∈ H, ∀ i, w e i ∈ rankBin P x (width P.card K) (u i) ∧ s e i = σ i) ∧
      P.card ^ 2 ≤ coeff K * H.card := by
  classical
  let h := width P.card K
  let b (p : X) := rank P x p / h
  let G := T.filter fun e => Function.Injective (fun i => b (w e i))
  obtain ⟨hpos, hsmall, hcover⟩ := width_bounds hK hn
  have hbad : (collided T w b).card ≤ P.card * (h * 2) :=
    card_collided_le hinj hsites hpair (card_rankBin_le hx hpos)
  have hpart : G.card + (collided T w b).card = T.card := card_filter_add_card_filter_not _
  have hdG := good_density hdense hpart hbad hsmall
  have hG : G.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hzero := Nat.eq_zero_of_le_zero hz
    rw [hzero, Nat.mul_zero] at hdG
    have : 0 < P.card := by omega
    exact (pow_pos this 2).not_ge hdG
  let tags := Fintype.piFinset fun _ : Fin 3 => range (48 * K) ×ˢ (univ : Finset Bool)
  let key (e : Y) (i : Fin 3) := (b (w e i), s e i)
  have hbound (e : Y) (he : e ∈ T) (i : Fin 3) : b (w e i) < 48 * K :=
    (Nat.div_lt_iff_lt_mul hpos).mpr ((rank_lt_card (x := x) (hsites e he i)).trans hcover)
  have hkey (e : Y) (he : e ∈ G) : key e ∈ tags :=
    Fintype.mem_piFinset.mpr fun i =>
      mem_product.mpr ⟨mem_range.mpr (hbound e (mem_filter.mp he).1 i), mem_univ _⟩
  have hcount : tags.card = (96 * K) ^ 3 := by
    simp [tags]
    ring
  obtain ⟨e₀, he₀, hmax⟩ := large_fiber key hG hkey
  let H := G.filter fun e => key e = key e₀
  have sub : H ⊆ T := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨H, fun i => b (w e₀ i), s e₀, sub, ⟨e₀, mem_filter.mpr ⟨he₀, rfl⟩⟩, (mem_filter.mp he₀).2,
    hbound e₀ (mem_filter.mp he₀).1, ?_, ?_⟩
  · intro e he i
    have heq := congrFun (mem_filter.mp he).2 i
    exact ⟨mem_filter.mpr ⟨hsites e (sub he) i, congrArg Prod.fst heq⟩, congrArg Prod.snd heq⟩
  · calc
      _ ≤ 2 * K * G.card := hdG
      _ ≤ 2 * K * (tags.card * H.card) := Nat.mul_le_mul_left _ hmax
      _ = coeff K * H.card := by simp only [hcount, coeff, Nat.mul_assoc]

/-- Three Boolean signs have an equal pair. Orient that pair by its bin
indices, in the increasing direction for `true` and decreasing for `false`. -/
theorem exists_ordered_roles (u : Fin 3 → ℕ) (σ : Fin 3 → Bool) (hu : Function.Injective u) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ σ i = σ j ∧
      (σ i = true → u i < u j) ∧ (σ i = false → u j < u i) := by
  obtain ⟨a, b, c, hab, hac, hbc, hs⟩ :
      ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ σ a = σ b := by
    by_cases h₁ : σ 0 = σ 1
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h₁⟩
    by_cases h₂ : σ 0 = σ 2
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h₂⟩
    refine ⟨1, 2, 0, by decide, by decide, by decide, ?_⟩
    cases h₀ : σ 0 <;> cases h₁' : σ 1 <;> cases h₂' : σ 2 <;> simp_all
  obtain ⟨i, j, k, hij, hik, hjk, hσ, hlt⟩ :
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ σ i = σ j ∧ u i < u j := by
    rcases lt_or_gt_of_ne (hu.ne hab) with h | h
    · exact ⟨a, b, c, hab, hac, hbc, hs, h⟩
    · exact ⟨b, a, c, hab.symm, hbc, hac, hs.symm, h⟩
  cases h : σ i with
  | false => exact ⟨j, i, k, hij.symm, hjk, hik, hσ.symm, by simp [← hσ, h], fun _ => hlt⟩
  | true => exact ⟨i, j, k, hij, hik, hjk, hσ, fun _ => hlt, by simp [h]⟩

/-- A homogeneous selection from the *original* tagged centers. `bin` and
`sign` are indexed by original slot; `i,j,k` give the fixed ordered roles.
The ordinary site finsets `A,B,C` and the two signs `common,third` are defined
below as projections of this data. -/
structure Selection (P : Finset X) (T : Finset Y) (w : Y → Fin 3 → X)
    (x : X → ℝ) (s : Y → Fin 3 → Bool) (K : ℕ) where
  T' : Finset Y
  T'_subset : T' ⊆ T
  nonempty : T'.Nonempty
  bin : Fin 3 → ℕ
  sign : Fin 3 → Bool
  bin_injective : Function.Injective bin
  bin_lt : ∀ ℓ, bin ℓ < 48 * K
  fixed : ∀ e ∈ T', ∀ ℓ, w e ℓ ∈ rankBin P x (width P.card K) (bin ℓ) ∧ s e ℓ = sign ℓ
  density : P.card ^ 2 ≤ coeff K * T'.card
  i : Fin 3
  j : Fin 3
  k : Fin 3
  i_ne_j : i ≠ j
  i_ne_k : i ≠ k
  j_ne_k : j ≠ k
  sign_eq : sign i = sign j
  increasing : sign i = true → bin i < bin j
  decreasing : sign i = false → bin j < bin i

namespace Selection

variable {P : Finset X} {T : Finset Y} {w : Y → Fin 3 → X} {x : X → ℝ}
    {s : Y → Fin 3 → Bool} {K : ℕ} (r : Selection P T w x s K)

noncomputable def A : Finset X := rankBin P x (width P.card K) (r.bin r.i)
noncomputable def B : Finset X := rankBin P x (width P.card K) (r.bin r.j)
noncomputable def C : Finset X := rankBin P x (width P.card K) (r.bin r.k)
def common : Bool := r.sign r.i
def third : Bool := r.sign r.k

theorem A_subset : r.A ⊆ P := rankBin_subset ..
theorem B_subset : r.B ⊆ P := rankBin_subset ..
theorem C_subset : r.C ⊆ P := rankBin_subset ..

theorem disjoint_AB : Disjoint r.A r.B := disjoint_rankBin _ _ _ (r.bin_injective.ne r.i_ne_j)
theorem disjoint_AC : Disjoint r.A r.C := disjoint_rankBin _ _ _ (r.bin_injective.ne r.i_ne_k)
theorem disjoint_BC : Disjoint r.B r.C := disjoint_rankBin _ _ _ (r.bin_injective.ne r.j_ne_k)

/-- The three specified sites and signs of every retained center, in role order. -/
theorem tagged {e : Y} (he : e ∈ r.T') :
    w e r.i ∈ r.A ∧ w e r.j ∈ r.B ∧ w e r.k ∈ r.C ∧
      s e r.i = r.common ∧ s e r.j = r.common ∧ s e r.k = r.third :=
  ⟨(r.fixed e he r.i).1, (r.fixed e he r.j).1, (r.fixed e he r.k).1,
   (r.fixed e he r.i).2, (r.fixed e he r.j).2.trans r.sign_eq.symm, (r.fixed e he r.k).2⟩

/-- Ordering holds across the entire bins, not only on marked triples. -/
theorem order_true (hs : r.common = true) {a b : X} (ha : a ∈ r.A) (hb : b ∈ r.B) :
    x a < x b := lt_of_mem_rankBins (r.increasing hs) ha hb

theorem order_false (hs : r.common = false) {a b : X} (ha : a ∈ r.A) (hb : b ∈ r.B) :
    x b < x a := lt_of_mem_rankBins (r.decreasing hs) hb ha

end Selection

/-- Main thinning theorem. It needs no order, finiteness or decidable-equality
instance on either ambient label type. In particular, `T'` counts centers, not
distinct triples nor new centers created during extraction. -/
theorem exists_selection (P : Finset X) (T : Finset Y) (w : Y → Fin 3 → X)
    (x : X → ℝ) (s : Y → Fin 3 → Bool) (K : ℕ) (hK : 1 ≤ K) (hn : 24 * K ≤ P.card)
    (hdense : P.card ^ 2 ≤ K * T.card) (hinj : ∀ e ∈ T, Function.Injective (w e))
    (hsites : ∀ e ∈ T, ∀ i, w e i ∈ P)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (pairCenters T w p q).card ≤ 2)
    (hx : Set.InjOn x ↑P) : Nonempty (Selection P T w x s K) := by
  obtain ⟨H, u, σ, hsub, hne, hu, hbound, hfixed, hd⟩ :=
    exists_dense_tag P T w x s K hK hn hdense hinj hsites hpair hx
  obtain ⟨i, j, k, hij, hik, hjk, hσ, hlt, hgt⟩ := exists_ordered_roles u σ hu
  exact ⟨⟨H, hsub, hne, u, σ, hu, hbound, hfixed, hd, i, j, k, hij, hik, hjk, hσ, hlt, hgt⟩⟩

/-- With a real density parameter, round up once. The returned coefficient is
`coeff ⌈K⌉₊`, still independent of `P.card`. -/
theorem exists_selection_real (P : Finset X) (T : Finset Y) (w : Y → Fin 3 → X)
    (x : X → ℝ) (s : Y → Fin 3 → Bool) (K : ℝ) (hK : 1 ≤ K) (hn : 48 * K ≤ P.card)
    (hdense : (P.card : ℝ) ^ 2 ≤ K * T.card) (hinj : ∀ e ∈ T, Function.Injective (w e))
    (hsites : ∀ e ∈ T, ∀ i, w e i ∈ P)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (pairCenters T w p q).card ≤ 2)
    (hx : Set.InjOn x ↑P) : Nonempty (Selection P T w x s ⌈K⌉₊) := by
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ K by linarith)
  have hn' : 24 * (⌈K⌉₊ : ℝ) ≤ P.card := by linarith
  have hd' : (P.card : ℝ) ^ 2 ≤ (⌈K⌉₊ : ℝ) * T.card :=
    hdense.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Nat.cast_nonneg _))
  exact exists_selection P T w x s _ (Nat.one_le_ceil_iff.mpr (by linarith))
    (by exact_mod_cast hn') (by exact_mod_cast hd') hinj hsites hpair hx

end Erdos104.RoleBins
