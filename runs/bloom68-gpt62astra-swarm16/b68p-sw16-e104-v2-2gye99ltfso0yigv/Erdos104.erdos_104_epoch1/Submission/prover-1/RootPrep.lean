import Submission.GridMax
import Submission.ExpandTile
import Submission.DominatedBins

/-!
# Many prepared roots in the finite rank grid

The arclength thinning has already been performed: `H` is the family in which
bin loads are tested, and `ex` is an arbitrary small exception. At a fixed top
tile width we choose a **single** family of decompositions before testing any
roots. Neither the site cap nor the maximal error test loses a factor for the
number of scales. Widths are positive integers; no dyadic rounding is needed.
-/

noncomputable section

namespace Erdos104.RootPrep

open Finset GridMax ExpandTile
open scoped Classical

variable {E V : Type*}

/-- The entire closed natural-grid box stays in the root's own quotient tile.
This includes any grid points outside the sampled square. -/
def Margin (Q R : ℕ) (p : Grid) : Prop :=
  ∀ q ∈ box p R, tileId Q q = tileId Q p

private lemma quotient_eq_of_safe {p q Q R : ℕ} (hQ : 0 < Q)
    (lo : R ≤ p % Q) (hi : p % Q + R < Q) (h : Nat.dist p q ≤ R) : q / Q = p / Q := by
  have he := Nat.div_add_mod p Q
  rw [Nat.mul_comm Q] at he
  apply (Nat.div_eq_iff hQ).mpr
  unfold Nat.dist at h
  omega

lemma margin_of_remainders {Q R : ℕ} {p : Grid} (hQ : 0 < Q)
    (hx : R ≤ p.1 % Q ∧ p.1 % Q + R < Q) (hy : R ≤ p.2 % Q ∧ p.2 % Q + R < Q) :
    Margin Q R p := by
  intro q hq
  obtain ⟨hx', hy'⟩ := max_le_iff.mp (mem_box.mp hq)
  exact Prod.ext (quotient_eq_of_safe hQ hx.1 hx.2 hx') (quotient_eq_of_safe hQ hy.1 hy.2 hy')

private def band (n Q R : ℕ) :=
  (range (n+1)).filter fun x => ¬(R ≤ x % Q ∧ x % Q + R < Q)

private lemma card_band (n Q R : ℕ) (hQ : 0 < Q) :
    (band n Q R).card ≤ (n/Q+1)*(2*R) := by
  let S := range R ∪ Ico (Q-R) Q
  have hs : S.card ≤ 2*R := (card_union_le ..).trans (by simp only [card_range,Nat.card_Ico]; omega)
  have henc : (band n Q R).card ≤ (range (n/Q+1) ×ˢ S).card := by
    apply card_le_card_of_injOn (fun x => (x/Q, x%Q))
    · intro x hx
      obtain ⟨hx, hn⟩ := mem_filter.mp hx
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hx)))), ?_⟩
      by_cases hlo : x%Q < R
      · exact mem_union_left _ (mem_range.mpr hlo)
      · exact mem_union_right _ (mem_Ico.mpr ⟨by change Q-R ≤ x%Q; omega, Nat.mod_lt _ hQ⟩)
    · intro x _ y _ h
      have ⟨h₁,h₂⟩ := Prod.mk.inj h
      simpa only [← h₁, ← h₂, Nat.div_add_mod] using (Nat.div_add_mod y Q)
  rw [card_product,card_range] at henc
  exact henc.trans (Nat.mul_le_mul_left _ hs)

private lemma tile_extent {k n : ℕ} (h : k ≤ n) : (n/k+1)*k ≤ 2*n := by
  rw [Nat.add_mul, Nat.one_mul]
  have := Nat.div_mul_le_self n k
  omega

/-- Boundary-band bill on mark roots, including both end tiles on the two
inclusive axes. Only injectivity on the supplied family is used. -/
theorem margin_bad_bound (H : Finset E) (loc : E → Grid) {n B Q R : ℕ}
    (bound : ∀ e ∈ H, (loc e).1 ≤ n ∧ (loc e).2 ≤ n) (inj : Set.InjOn loc H)
    (hB : 0 < B) (hR : 0 < R) (hQ : Q = B*R) (hQn : Q ≤ n) :
    ((H.filter fun e => ¬Margin Q R (loc e)).card : ℝ) ≤ 16 / (B:ℝ) * n^2 := by
  have hQ' : 0 < Q := hQ ▸ Nat.mul_pos hB hR
  have hn : n+1 ≤ 2*n := by omega
  let S := band n Q R
  let I := range (n+1)
  let X := H.filter fun e => ¬Margin Q R (loc e)
  have enc : X.card ≤ ((S ×ˢ I) ∪ (I ×ˢ S)).card := by
    apply card_le_card_of_injOn loc _ (inj.mono (coe_subset.mpr (filter_subset ..)))
    intro e he
    obtain ⟨he, hm⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := bound e he
    have hxI : (loc e).1 ∈ I := mem_range.mpr (Nat.lt_succ_of_le hx)
    have hyI : (loc e).2 ∈ I := mem_range.mpr (Nat.lt_succ_of_le hy)
    by_cases hx' : R ≤ (loc e).1 % Q ∧ (loc e).1 % Q + R < Q
    · exact mem_union_right _ (mem_product.mpr ⟨hxI,mem_filter.mpr
        ⟨hyI,fun hy' => hm (margin_of_remainders hQ' hx' hy')⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hxI,hx'⟩,hyI⟩)
  have hc : X.card ≤ 2 * S.card * (n+1) := (enc.trans (card_union_le ..)).trans_eq (by
    simp only [card_product,I,card_range]; ring)
  have hfinal : X.card * B ≤ 16*n^2 := calc
    _ ≤ (2*((n/Q+1)*(2*R))*(n+1))*B := Nat.mul_le_mul_right _ (hc.trans (by gcongr; exact card_band n Q R hQ'))
    _ = 4*((n/Q+1)*Q)*(n+1) := by rw [hQ]; ring
    _ ≤ 4*(2*n)*(2*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (tile_extent hQn)) hn
    _ = _ := by ring
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  calc
    (X.card : ℝ) ≤ (16*(n:ℝ)^2)/B := (le_div_iff₀ hB').mpr (by exact_mod_cast hfinal)
    _ = _ := by ring

private lemma dist_of_div_eq {p q k : ℕ} (hk : 0 < k) (h : p/k = q/k) : Nat.dist p q ≤ k := by
  have h₁ := (Nat.div_eq_iff hk).mp h
  have h₂ := (Nat.div_eq_iff hk).mp (rfl : q/k = q/k)
  unfold Nat.dist
  omega

/-- A full quotient fiber is in the box of width-radius `k` about ANY point of
its tile. The center need not itself be a mark. -/
lemma fiber_subset_read (H : Finset E) (loc : E → Grid) {k : ℕ} (hk : 0 < k) (p : Grid) :
    fiber H loc k (tileId k p) ⊆ read H loc p k := by
  intro e he
  obtain ⟨he,eq⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,mem_box.mpr (max_le
    (dist_of_div_eq hk (congrArg Prod.fst eq.symm))
    (dist_of_div_eq hk (congrArg Prod.snd eq.symm)))⟩

/-- Density in the *original* `H`-family at the bottom radius. -/
def BottomDense (H : Finset E) (loc : E → Grid) (k : ℕ) (β : ℝ) (p : Grid) : Prop :=
  β * k^2 ≤ ((read H loc p k).card : ℝ)

/-- Low-density roots are covered by sparse quotient fibers. This estimate
does not need injectivity, and does not charge sparse boxes by their area. -/
theorem sparse_bottom_bound (H : Finset E) (loc : E → Grid) {n k : ℕ} {β : ℝ}
    (bound : ∀ e ∈ H, (loc e).1 ≤ n ∧ (loc e).2 ≤ n) (hk : 0 < k) (hkn : k ≤ n) (hβ : 0 ≤ β) :
    ((H.filter fun e => ¬BottomDense H loc k β (loc e)).card : ℝ) ≤ 4*β*n^2 := by
  let F := fiber H loc k
  let I := (rankTiles n k).filter fun i => ((F i).card : ℝ) < β*k^2
  let X := H.filter fun e => ¬BottomDense H loc k β (loc e)
  have sub : X ⊆ I.biUnion F := by
    intro e he
    obtain ⟨he, h⟩ := mem_filter.mp he
    refine mem_biUnion.mpr ⟨tileId k (loc e),mem_filter.mpr ⟨tileId_mem k (bound e he).1 (bound e he).2,?_⟩,
      mem_filter.mpr ⟨he,rfl⟩⟩
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (fiber_subset_read H loc hk (loc e)))) (lt_of_not_ge h)
  have ext' : ((n/k+1 : ℕ):ℝ)*k ≤ 2*n := by exact_mod_cast tile_extent hkn
  calc
    (X.card : ℝ) ≤ ∑ i ∈ I, ((F i).card : ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ I.card * (β*k^2) := by
      simpa only [nsmul_eq_mul] using I.sum_le_card_nsmul (fun i => ((F i).card:ℝ)) (β*k^2)
        (fun i hi => (mem_filter.mp hi).2.le)
    _ ≤ (rankTiles n k).card * (β*k^2) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (show I ⊆ rankTiles n k from filter_subset ..))) (by positivity)
    _ = β * (((n/k+1 : ℕ):ℝ)*k)^2 := by rw [card_rankTiles,Nat.cast_pow]; ring
    _ ≤ β * (2*n)^2 := by gcongr
    _ = _ := by ring

/-- Input at one finite index, after thinning. `genuine` is needed only on
actual incidences. The hereditary cap may e.g. come from `cap_of_pairs`. -/
structure Chart (E V : Type*) (n C : ℕ) (K : ℝ) where
  H : Finset E
  sites : Finset V
  loc : E → Grid
  supp : E → Finset V
  path : V → ℕ → Grid
  bounded : ∀ e ∈ H, (loc e).1 ≤ n ∧ (loc e).2 ≤ n
  inj : Set.InjOn loc H
  card_sites : sites.card ≤ n
  lip : ∀ v ∈ sites, ∀ t u, sep (path v t) (path v u) ≤ Nat.dist t u
  genuine : ∀ e ∈ H, ∀ v ∈ supp e, v ∈ sites ∧ ∃ t ≤ C*n, path v t = loc e
  cap : Cap H supp sites K

variable {n C : ℕ} {K : ℝ}

/-- The all-positive-radii error test, with no upper cutoff. -/
def Light (S : Finset E) (loc : E → Grid) (θ : ℝ) (p : Grid) : Prop :=
  ∀ r, 0 < r → ((read S loc p r).card : ℝ) ≤ θ * r^2

/-- The maximal error estimate on *mark* roots. Source marks may have arbitrary
multiplicity; root locations are injective only on `H`. -/
theorem light_bad_bound (H S : Finset E) (loc : E → Grid) (inj : Set.InjOn loc H) {θ : ℝ} (hθ : 0 < θ) :
    ((H.filter fun e => ¬Light S loc θ (loc e)).card : ℝ) ≤ 25*S.card/θ := by
  let A := H.filter fun e => ¬Light S loc θ (loc e)
  let X := A.image loc
  have hx : ∀ p ∈ X, ∃ r : ℕ, 0 < r ∧ θ*(r:ℝ)^2 ≤ ((read S loc p r).card : ℝ) := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have h := (mem_filter.mp he).2
    unfold Light at h
    push Not at h
    obtain ⟨r,hr,hh⟩ := h
    exact ⟨r,hr,hh.le⟩
  choose R hr hR using fun p : {p // p ∈ X} => hx p p.property
  let rad (p : Grid) := if hp : p ∈ X then R ⟨p,hp⟩ else 1
  have bill := weak X S loc rad hθ.le (fun p hp => by simpa only [rad,dif_pos hp] using hr ⟨p,hp⟩)
    (fun p hp => by simpa only [rad,dif_pos hp] using hR ⟨p,hp⟩)
  have eq : X.card = A.card := card_image_of_injOn (inj.mono (coe_subset.mpr (filter_subset ..)))
  rw [eq,mul_comm θ] at bill
  exact (le_div_iff₀ hθ).mpr bill

namespace Chart

variable (D : Chart E V n C K)

/-- Unlike a cap only on participating sites, this counts all genuine-time
path touches, simultaneously at every radius up to `n`. -/
def ArcCap (L : ℝ) (p : Grid) : Prop :=
  ∀ r, 0 < r → r ≤ n → ((touches D.sites D.path (C*n) p r).card : ℝ) ≤ L*r

theorem arc_bad_bound {L : ℝ} (hL : 0 < L) (hn : 0 < n) :
    ((D.H.filter fun e => ¬D.ArcCap L (D.loc e)).card : ℝ) ≤ 100*((C:ℝ)+2)/L*n^2 := by
  let A := D.H.filter fun e => ¬D.ArcCap L (D.loc e)
  let X := A.image D.loc
  have hx : ∀ p ∈ X, ∃ r, 0 < r ∧ r ≤ n ∧ L*(r:ℝ) ≤ (touches D.sites D.path (C*n) p r).card := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have h := (mem_filter.mp he).2
    unfold ArcCap at h
    push Not at h
    obtain ⟨r,hr,hr',hh⟩ := h
    exact ⟨r,hr,hr',hh.le⟩
  have bill := bad_touch D.sites D.path (C*n) n D.lip X hL.le hx
  have eq : X.card = A.card := card_image_of_injOn (D.inj.mono (coe_subset.mpr (filter_subset ..)))
  rw [eq,mul_comm L] at bill
  have hc : D.sites.card*(C*n+n+1) ≤ (C+2)*n^2 := calc
    _ ≤ n*((C+2)*n) := Nat.mul_le_mul D.card_sites (by rw [Nat.add_mul]; omega)
    _ = _ := by ring
  have realc : ((D.sites.card*(C*n+n+1) : ℕ):ℝ) ≤ ((C:ℝ)+2)*n^2 := by exact_mod_cast hc
  calc
    (A.card : ℝ) ≤ (100*(((C:ℝ)+2)*n^2))/L := (le_div_iff₀ hL).mpr (bill.trans (by gcongr))
    _ = _ := by ring

/-- Actual marks and participating labels of one top quotient tile. -/
abbrev tile (Q : ℕ) (i : Grid) := fiber D.H D.loc Q i

def participants (Q : ℕ) (i : Grid) := (D.tile Q i).biUnion D.supp

def valid (Q : ℕ) (L : ℝ) :=
  (rankTiles n Q).filter fun i => ((D.participants Q i).card : ℝ) ≤ L*Q

abbrev topLoss (Q : ℕ) (L : ℝ) (P : Grid → Finset (Finset V)) :=
  topBad (D.valid Q L) (D.tile Q) D.supp P

def errors (ex : Finset E) (Q : ℕ) (L : ℝ) (P : Grid → Finset (Finset V)) := ex ∪ D.topLoss Q L P

/-- Marks read in this box after removing both exceptional families. -/
def cleanRead (ex : Finset E) (Q : ℕ) (L : ℝ) (P : Grid → Finset (Finset V)) (p : Grid) (r : ℕ) :=
  read (D.H \ D.errors ex Q L P) D.loc p r

lemma mem_cleanRead {ex : Finset E} {Q r : ℕ} {L : ℝ} {P : Grid → Finset (Finset V)} {p : Grid} {e : E} :
    e ∈ D.cleanRead ex Q L P p r ↔ e ∈ D.H ∧ e ∉ ex ∧ e ∉ D.topLoss Q L P ∧ D.loc e ∈ box p r := by
  simp only [cleanRead,GridMax.read,mem_filter,mem_sdiff,errors,mem_union,not_or,and_assoc]

lemma within_tile {Q : ℕ} {i : Grid} {e : E} (he : e ∈ D.tile Q i) : D.supp e ⊆ D.participants Q i :=
  fun _ hv => mem_biUnion.mpr ⟨e,he,hv⟩

lemma tile_cap (Q : ℕ) (i : Grid) : Cap (D.tile Q i) D.supp (D.participants Q i) K := by
  apply D.cap.mono (filter_subset ..)
  exact biUnion_subset_iff_forall_subset.mpr fun e he v hv => (D.genuine e (mem_filter.mp he).1 v hv).1

lemma read_sites_touch (p : Grid) (r : ℕ) :
    (read D.H D.loc p r).biUnion D.supp ⊆ touches D.sites D.path (C*n) p r := by
  intro v hv
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
  obtain ⟨hH,hbox⟩ := mem_filter.mp he
  obtain ⟨hv',t,ht,hit⟩ := D.genuine e hH v hv
  exact mem_filter.mpr ⟨hv',t,ht,hit ▸ hbox⟩

lemma valid_of_arcCap {Q : ℕ} {L : ℝ} {x : E} (hx : x ∈ D.H) (ha : D.ArcCap L (D.loc x))
    (hQ : 0 < Q) (hQn : Q ≤ n) : tileId Q (D.loc x) ∈ D.valid Q L := by
  refine mem_filter.mpr ⟨tileId_mem Q (D.bounded x hx).1 (D.bounded x hx).2,?_⟩
  apply le_trans _ (ha Q hQ hQn)
  apply Nat.cast_le.mpr
  apply card_le_card
  apply Subset.trans _ (D.read_sites_touch (D.loc x) Q)
  exact biUnion_subset_biUnion_of_subset_left _ (fiber_subset_read D.H D.loc hQ (D.loc x))

/-- Shared decomposition certificate. The loss total deliberately excludes
invalid tiles; every prepared root will separately certify its own validity. -/
structure Decomposition (Q : ℕ) (L α γ : ℝ) (P : Grid → Finset (Finset V)) : Prop where
  blocks : ∀ i ∈ D.valid Q L, Blocks (D.tile Q i) D.supp (D.participants Q i) α (γ*Q) (P i)
  bill : ∀ i ∈ D.valid Q L, ((lost (D.tile Q i) D.supp (P i)).card : ℝ) ≤
    α/2*(D.participants Q i).card^2 + K*(γ*Q)*(D.participants Q i).card
  total : ((D.topLoss Q L P).card : ℝ) ≤ (α*L^2/2 + K*γ*L)*((n:ℝ)+Q)^2

theorem decompose {Q : ℕ} {L α γ : ℝ} (hQ : 0 < Q) (hL : 0 ≤ L) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hK : 0 ≤ K) :
    ∃ P, D.Decomposition Q L α γ P := by
  obtain ⟨P,hP,total⟩ := decompose_rankTiles D.H D.supp D.loc (D.valid Q L) (D.participants Q)
    hα (mul_nonneg hγ (Nat.cast_nonneg Q)) hK hL hQ (filter_subset ..) (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ he => D.within_tile he) (fun i _ => D.tile_cap Q i)
  have hne : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  refine ⟨P,fun i hi => (hP i hi).1,fun i hi => (hP i hi).2,?_⟩
  simpa only [show K*(γ*(Q:ℝ))/Q = K*γ from by field_simp] using total

end Chart

/-- A certificate for a mark root, with the actual shared top partition `P`.
The derived lemmas below give the load of its tile, containment, kept mass and
a single block populated by distinct labels on clean bottom marks. -/
structure RootGood (D : Chart E V n C K) (ex : Finset E) (k R Q : ℕ)
    (L α γ β θ : ℝ) (P : Grid → Finset (Finset V)) (x : E) : Prop where
  mem : x ∈ D.H
  scales : 0 < k ∧ k ≤ R ∧ R ≤ Q ∧ Q ≤ n
  arc_cap : D.ArcCap L (D.loc x)
  margin : Margin Q R (D.loc x)
  dense : BottomDense D.H D.loc k β (D.loc x)
  light : Light (D.errors ex Q L P) D.loc θ (D.loc x)
  valid : tileId Q (D.loc x) ∈ D.valid Q L
  blocks : Blocks (D.tile Q (tileId Q (D.loc x))) D.supp (D.participants Q (tileId Q (D.loc x)))
    α (γ*Q) (P (tileId Q (D.loc x)))

namespace RootGood

variable {D : Chart E V n C K} {ex : Finset E} {k R Q : ℕ} {L α γ β θ : ℝ}
    {P : Grid → Finset (Finset V)} {x : E} (g : RootGood D ex k R Q L α γ β θ P x)
include g

lemma load : ((D.participants Q (tileId Q (D.loc x))).card : ℝ) ≤ L*Q := (mem_filter.mp g.valid).2

lemma participant_cap {r : ℕ} (hr : 0 < r) (hrn : r ≤ n) :
    (((read D.H D.loc (D.loc x) r).biUnion D.supp).card : ℝ) ≤ L*r :=
  (Nat.cast_le.mpr (card_le_card (D.read_sites_touch _ _))).trans (g.arc_cap r hr hrn)

/-- In particular, a sufficiently light root is itself outside both losses. -/
lemma not_error (hθ : θ < 1) : x ∉ D.errors ex Q L P := by
  intro hx
  have hex : (read (D.errors ex Q L P) D.loc (D.loc x) 1).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,mem_box.mpr (by simp)⟩⟩
  have h := g.light 1 (by decide)
  simp only [Nat.cast_one,one_pow,mul_one] at h
  have hc : (1:ℝ) ≤ (read (D.errors ex Q L P) D.loc (D.loc x) 1).card := by exact_mod_cast card_pos.mpr hex
  linarith

lemma read_sub_tile {r : ℕ} (hr : r ≤ R) :
    read D.H D.loc (D.loc x) r ⊆ D.tile Q (tileId Q (D.loc x)) := by
  intro e he
  obtain ⟨he,hb⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,g.margin _ (mem_box.mpr ((mem_box.mp hb).trans hr))⟩

lemma clean_sub_tile {r : ℕ} (hr : r ≤ R) :
    D.cleanRead ex Q L P (D.loc x) r ⊆ D.tile Q (tileId Q (D.loc x)) := by
  intro e he
  obtain ⟨hH,_,_,hb⟩ := D.mem_cleanRead.mp he
  exact g.read_sub_tile hr (mem_filter.mpr ⟨hH,hb⟩)

/-- A non-lost mark in this tile has a block in this very `P`, regardless of
which other roots were selected. -/
lemma home {e : E} (he : e ∈ D.tile Q (tileId Q (D.loc x))) (hn : e ∉ D.topLoss Q L P) :
    ∃ U ∈ P (tileId Q (D.loc x)), D.supp e ⊆ U := by
  by_contra no
  exact hn (mem_biUnion.mpr ⟨_,g.valid,mem_lost.mpr ⟨he,no⟩⟩)

/-- If a clean mark touches the old block at even one site, it stays there. -/
lemma stays {r : ℕ} (hr : r ≤ R) {e : E} (he : e ∈ D.cleanRead ex Q L P (D.loc x) r)
    {U : Finset V} (hU : U ∈ P (tileId Q (D.loc x))) {v : V} (hv : v ∈ U) (hve : v ∈ D.supp e) :
    D.supp e ⊆ U :=
  stays_of_not_topBad g.valid g.blocks hU (g.clean_sub_tile hr he) (D.mem_cleanRead.mp he).2.2.1 hv hve

lemma clean_kept {r : ℕ} (hr : r ≤ R) :
    kept (D.cleanRead ex Q L P (D.loc x) r) D.supp (P (tileId Q (D.loc x))) = D.cleanRead ex Q L P (D.loc x) r := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨_,_,h⟩ := mem_biUnion.mp he
    exact (mem_internal.mp h).1
  · intro e he
    obtain ⟨U,hU,hs⟩ := g.home (g.clean_sub_tile hr he) (D.mem_cleanRead.mp he).2.2.1
    exact mem_biUnion.mpr ⟨U,hU,mem_internal.mpr ⟨he,hs⟩⟩

/-- Bottom mass after BOTH losses. No deduction by a global bad fraction in a
particular bottom box is made: `light` is used at this very root and radius. -/
lemma bottom_mass : (β-θ)*k^2 ≤ ((D.cleanRead ex Q L P (D.loc x) k).card : ℝ) := by
  let p := D.loc x
  let S := D.errors ex Q L P
  have sub : read D.H D.loc p k ⊆ D.cleanRead ex Q L P p k ∪ read S D.loc p k := by
    intro e he
    obtain ⟨he,hb⟩ := mem_filter.mp he
    by_cases hS : e ∈ S
    · exact mem_union_right _ (mem_filter.mpr ⟨hS,hb⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hS⟩,hb⟩)
  have hc : ((read D.H D.loc p k).card : ℝ) ≤ (D.cleanRead ex Q L P p k).card + (read S D.loc p k).card :=
    by exact_mod_cast (card_le_card sub).trans (card_union_le ..)
  have hd : β*k^2 ≤ ((read D.H D.loc p k).card : ℝ) := g.dense
  have hl : ((read S D.loc p k).card : ℝ) ≤ θ*k^2 := g.light k g.scales.1
  change (β-θ)*k^2 ≤ ((D.cleanRead ex Q L P p k).card : ℝ)
  linarith only [hc,hd,hl]

/-- One expanding block of the root's top tile contains this many **actual
participating bottom labels** from error-free bottom marks. -/
theorem bottom_piece [DecidableEq V] (hβθ : θ < β) (hγ : 0 ≤ γ) (hL : 0 < L) (hK : 0 < K) :
    ∃ U ∈ P (tileId Q (D.loc x)),
      (β-θ)*k^2*γ/L ≤ (internal (D.cleanRead ex Q L P (D.loc x) k) D.supp U).card ∧
      Real.sqrt ((β-θ)*γ/(K*L)) * k ≤ ((internal (D.cleanRead ex Q L P (D.loc x) k) D.supp U).biUnion D.supp).card := by
  have hk : (0:ℝ) < k := by exact_mod_cast g.scales.1
  have hQ : (0:ℝ) < Q := by exact_mod_cast (g.scales.1.trans_le (g.scales.2.1.trans g.scales.2.2.1))
  obtain ⟨U,hU,hm,hs⟩ := g.blocks.bottom_piece _ (g.clean_sub_tile g.scales.2.1) (D.tile_cap Q _) g.load
    hQ hγ hL hK (mul_pos (sub_pos.mpr hβθ) (sq_pos_of_pos hk)) (by rw [g.clean_kept g.scales.2.1]; exact g.bottom_mass)
  refine ⟨U,hU,hm,?_⟩
  rwa [show (β-θ)*(k:ℝ)^2*γ/(K*L) = ((β-θ)*γ/(K*L))*(k:ℝ)^2 by ring,
    Real.sqrt_mul (div_nonneg (mul_nonneg (sub_nonneg.mpr hβθ.le) hγ) (mul_pos hK hL).le),Real.sqrt_sq hk.le] at hs

end RootGood

/-- Optional bin adapter: keep measuring loads in the original thinned `H`,
not in the bottom patch or after deleting the exceptions. -/
lemma bin_load_of_not_exception (slots : E → Finset (V × ℕ)) {H ex : Finset E} {c : ℝ} {lo hi : ℕ}
    (flag : DominatedBins.badMarks slots H c lo hi ⊆ ex) {e : E} (he : e ∈ H) (hx : e ∉ ex)
    {j : ℕ} (hj : j ∈ Icc lo hi) {b : V × ℕ} (hb : b ∈ DominatedBins.labels slots j e) :
    c * 2^j ≤ ((DominatedBins.hits slots H j b).card : ℝ) :=
  le_of_not_gt fun bad => hx (flag (mem_filter.mpr ⟨he,j,hj,b,hb,bad⟩))

/-- Worst-case fraction of roots charged. `4` inside the error bill is from
`(n+Q)² ≤ 4n²`; the other `4` is from the inclusive bottom quotient grid. -/
def rootCost (C B : ℕ) (K L α γ β θ η : ℝ) : ℝ :=
  100*((C:ℝ)+2)/L + 16/(B:ℝ) + 4*β + 25*(η+4*(α*L^2/2+K*γ*L))/θ

lemma Chart.Decomposition.error_bound {D : Chart E V n C K} {Q : ℕ} {L α γ : ℝ} {P : Grid → Finset (Finset V)}
    (d : D.Decomposition Q L α γ P) (ex : Finset E) {η : ℝ} (hex : (ex.card : ℝ) ≤ η*n^2)
    (hQn : Q ≤ n) (hL : 0 ≤ L) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hK : 0 ≤ K) :
    ((D.errors ex Q L P).card : ℝ) ≤ (η+4*(α*L^2/2+K*γ*L))*n^2 := by
  have hQn' : (Q:ℝ) ≤ n := by exact_mod_cast hQn
  have harea : ((n:ℝ)+Q)^2 ≤ (2*n)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc
    ((D.errors ex Q L P).card : ℝ) ≤ (ex.card : ℝ) + (D.topLoss Q L P).card := by exact_mod_cast card_union_le ex _
    _ ≤ η*n^2 + (α*L^2/2+K*γ*L)*((n:ℝ)+Q)^2 := add_le_add hex d.total
    _ ≤ η*n^2 + (α*L^2/2+K*γ*L)*(2*n)^2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left harea (by positivity : 0 ≤ α*L^2/2+K*γ*L)) _
    _ = _ := by ring

/-- Preparation with an explicit loss bill, even without a density premise.
The partition is fixed on ALL valid tiles before the joint error maximal test.
No relation between `ex` and `H` is needed beyond the stated size bound. -/
theorem prepare (D : Chart E V n C K) (ex : Finset E) {k R Q B : ℕ} {L α γ β θ η : ℝ}
    (hk : 0 < k) (hkR : k ≤ R) (hB : 0 < B) (hQ : Q = B*R) (hQn : Q ≤ n)
    (hL : 0 < L) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hβ : 0 ≤ β) (hθ : 0 < θ)
    (hex : (ex.card : ℝ) ≤ η*n^2) :
    ∃ (P : Grid → Finset (Finset V)) (G : Finset E), D.Decomposition Q L α γ P ∧ G ⊆ D.H ∧
      ((D.H \ G).card : ℝ) ≤ rootCost C B K L α γ β θ η*n^2 ∧ ∀ x ∈ G, RootGood D ex k R Q L α γ β θ P x := by
  have hR := hk.trans_le hkR
  have hRQ : R ≤ Q := hQ ▸ Nat.le_mul_of_pos_left _ hB
  have hQ' := hR.trans_le hRQ
  obtain ⟨P,d⟩ := D.decompose hQ' hL.le hα hγ hK
  let A := D.H.filter fun e => ¬D.ArcCap L (D.loc e)
  let M := D.H.filter fun e => ¬Margin Q R (D.loc e)
  let S := D.H.filter fun e => ¬BottomDense D.H D.loc k β (D.loc e)
  let Z := D.H.filter fun e => ¬Light (D.errors ex Q L P) D.loc θ (D.loc e)
  let F := (A ∪ M) ∪ (S ∪ Z)
  let G := D.H \ F
  have misses : D.H \ G ⊆ F := by
    intro e he
    obtain ⟨he,h⟩ := mem_sdiff.mp he
    by_contra hf
    exact h (mem_sdiff.mpr ⟨he,hf⟩)
  have loss : (D.H \ G).card ≤ (A.card+M.card)+(S.card+Z.card) :=
    (card_le_card misses).trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  have ha := D.arc_bad_bound hL (hQ'.trans_le hQn)
  have hm := margin_bad_bound D.H D.loc D.bounded D.inj hB hR hQ hQn
  have hs := sparse_bottom_bound D.H D.loc D.bounded hk (hkR.trans (hRQ.trans hQn)) hβ
  have hz : (Z.card : ℝ) ≤ 25*(η+4*(α*L^2/2+K*γ*L))/θ*n^2 := calc
    _ ≤ 25*(D.errors ex Q L P).card/θ := light_bad_bound D.H _ D.loc D.inj hθ
    _ ≤ 25*((η+4*(α*L^2/2+K*γ*L))*n^2)/θ := by
      gcongr; exact d.error_bound ex hex hQn hL.le hα hγ hK
    _ = _ := by ring
  refine ⟨P,G,d,sdiff_subset,?_,?_⟩
  · calc
      ((D.H \ G).card : ℝ) ≤ ((A.card:ℝ)+M.card)+(S.card+Z.card) := by exact_mod_cast loss
      _ ≤ _ := (add_le_add (add_le_add ha hm) (add_le_add hs hz)).trans_eq (by unfold rootCost; ring)
  · intro x hx
    obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
    simp only [F,A,M,S,Z,mem_union,mem_filter,hx,true_and,not_or,not_not] at hout
    have hv := D.valid_of_arcCap hx hout.1.1 hQ' hQn
    exact ⟨hx,⟨hk,hkR,hRQ,hQn⟩,hout.1.1,hout.1.2,hout.2.1,hout.2.2,hv,d.blocks _ hv⟩

/-- At least `δ n² / 2` prepared **mark roots**. Take `k = 2^jStart`,
`R = 2^J`, `Q = B*R`; the budget and the requirement `Q ≤ n` are external.
`RootGood.bottom_piece` gives the single-block conclusion when `θ < β` and
`K > 0`. Nothing in the budget charges the number of dyadic levels. -/
theorem exists_many (D : Chart E V n C K) (ex : Finset E) {k R Q B : ℕ} {L α γ β θ η δ : ℝ}
    (hk : 0 < k) (hkR : k ≤ R) (hB : 0 < B) (hQ : Q = B*R) (hQn : Q ≤ n)
    (hL : 0 < L) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hβ : 0 ≤ β) (hθ : 0 < θ)
    (hex : (ex.card : ℝ) ≤ η*n^2) (density : δ*n^2 ≤ (D.H.card : ℝ))
    (budget : rootCost C B K L α γ β θ η ≤ δ/2) :
    ∃ (P : Grid → Finset (Finset V)) (G : Finset E), D.Decomposition Q L α γ P ∧ G ⊆ D.H ∧
      δ/2*n^2 ≤ (G.card : ℝ) ∧ ∀ x ∈ G, RootGood D ex k R Q L α γ β θ P x := by
  obtain ⟨P,G,d,sub,loss,good⟩ := prepare D ex hk hkR hB hQ hQn hL hα hγ hK hβ hθ hex
  refine ⟨P,G,d,sub,?_,good⟩
  have b := loss.trans (mul_le_mul_of_nonneg_right budget (sq_nonneg (n:ℝ)))
  rw [cast_card_sdiff sub] at b
  linarith only [density,b]

end Erdos104.RootPrep
