import Submission.PacketDefs
import Submission.RowEnergy23

/-! # Sign discrepancy for the two-packet gain

The two slots carrying the fixed color are ranked together, as *tagged* labels,
so equal geometry scores can be broken arbitrarily without mixing up the slots.
The two sign branches use the size of a single partner slot in their respective
children when converting edge degrees to rates.
-/

namespace Erdos101.Packet
open Finset CompGeo Prune1

variable {A E C : Type*}

/-- Sort a finite type by its real score, breaking ties by a finite enumeration. -/
private theorem finite_ranks (U : Type*) [Fintype U] (s : U → ℝ) :
    ∃ r : U → ℕ, Function.Injective r ∧ (∀ t, r t ≤ Fintype.card U) ∧
      ∀ a b, s a < s b → r a < r b := by
  classical
  let e := Fintype.equivFin U
  let key (u : U) : ℝ ×ₗ Fin (Fintype.card U) := toLex (s u, e u)
  have hinj : Function.Injective key := fun _ _ h =>
    e.injective (congrArg (fun p : ℝ ×ₗ Fin (Fintype.card U) => (ofLex p).2) h)
  let : LinearOrder U := LinearOrder.lift' key hinj
  let iso := (Fintype.orderIsoFinOfCardEq U rfl).symm
  refine ⟨fun u => (iso u).val, Fin.val_injective.comp iso.injective, fun u => (iso u).isLt.le, ?_⟩
  intro a b hab
  exact iso.strictMono (show key a < key b from Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab))

private theorem ranked_slots (X Y : Finset A) (sx sy : A → ℝ) :
    ∃ f g : A → ℕ, Set.InjOn g (Y : Set A) ∧
      (∀ x ∈ X, f x ≤ X.card + Y.card) ∧ (∀ y ∈ Y, g y ≤ X.card + Y.card) ∧
      ∀ x ∈ X, ∀ y ∈ Y,
        (sx x < sy y → f x < g y) ∧ (sy y < sx x → g y < f x) := by
  classical
  let s : ↥X ⊕ ↥Y → ℝ := Sum.elim (fun x => sx x) (fun y => sy y)
  obtain ⟨r, hr, hb, hs⟩ := finite_ranks _ s
  let f (x : A) := if hx : x ∈ X then r (Sum.inl ⟨x, hx⟩) else 0
  let g (y : A) := if hy : y ∈ Y then r (Sum.inr ⟨y, hy⟩) else 0
  have hb' (t) : r t ≤ X.card + Y.card := by simpa using hb t
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy he
    have he' : r (Sum.inr ⟨x, hx⟩) = r (Sum.inr ⟨y, hy⟩) := by
      simpa only [g, dif_pos (show x ∈ Y from hx), dif_pos (show y ∈ Y from hy)] using he
    exact congrArg Subtype.val (Sum.inr.inj (hr he'))
  · intro x hx; simpa only [f, dif_pos hx] using hb' (.inl ⟨x, hx⟩)
  · intro y hy; simpa only [g, dif_pos hy] using hb' (.inr ⟨y, hy⟩)
  · intro x hx y hy
    simp only [f, g, dif_pos hx, dif_pos hy]
    exact ⟨hs (.inl ⟨x, hx⟩) (.inr ⟨y, hy⟩), hs (.inr ⟨y, hy⟩) (.inl ⟨x, hx⟩)⟩

/-- `k` is the splitting packet, so the order in the global color pair depends on `k`. -/
private def branch (k : Bool) (I J : C) : C × C := cond k (I, J) (J, I)

private theorem branch_same (k : Bool) (I J : C) : which (branch k I J) k = J := by cases k <;> rfl
private theorem branch_opp (k : Bool) (I J : C) : which (branch k I J) (!k) = I := by cases k <;> rfl

private theorem anchor_color (v : E → Fin 4 → A) (c : Fin 4 → A → C) (e : E) (k : Bool) :
    c (slot k false) (v e (slot k false)) = which (colorPair v c e) k := by cases k <;> rfl

private theorem part_fixed [DecidableEq C] (S : Fin 4 → Finset A) (c : Fin 4 → A → C)
    (k j : Bool) (I J : C) : subpart S c (branch k I J) (slot (!k) j) = cell S c (slot (!k) j) I := by
  simp only [subpart, packetOf_slot, branch_opp]

private theorem part_split [DecidableEq C] (S : Fin 4 → Finset A) (c : Fin 4 → A → C)
    (k j : Bool) (I J : C) : subpart S c (branch k I J) (slot k j) = cell S c (slot k j) J := by
  simp only [subpart, packetOf_slot, branch_same]

private def edgePair (v : E → Fin 4 → A) (r : Bool) (e : E) : A × A :=
  (v e (slot r false), v e (slot r true))

private def coord (j : Bool) : A × A → A := cond j Prod.snd Prod.fst

private theorem coord_comp (v : E → Fin 4 → A) (r j : Bool) :
    coord j ∘ edgePair v r = fun e => v e (slot r j) := by cases j <;> rfl

/-- Filtering a projected edge set computes the original fiber cardinality, not
just a lower bound, because the projection is injective on the subedges. -/
private theorem image_rate {U V W : Type*} [DecidableEq V] [DecidableEq W]
    (T : Finset U) (p : U → V) (q : V → W) (hp : Set.InjOn p (T : Set U)) (z : ℝ) :
    RowEnergy23.rate (T.image p) q z = RowEnergy23.rate T (q ∘ p) z := by
  funext x
  simp only [RowEnergy23.rate, RowEnergy23.fib, filter_image]
  rw [card_image_of_injOn (hp.mono (coe_subset.mpr (filter_subset _ _)))]
  rfl

private theorem term_project [DecidableEq A] [DecidableEq C] (v : E → Fin 4 → A)
    (S : Fin 4 → Finset A) (T : Finset E) (c : Fin 4 → A → C) (hp : Simple v T)
    (d : C × C) (r j : Bool) (l : Fin 4) :
    term v S T c d (slot r j) l =
      (subpart S c d l).card * RowEnergy23.err (subpart S c d (slot r j))
        (RowEnergy23.rate ((subedges v T c d).image (edgePair v r)) (coord j) (subpart S c d l).card)
        (rate v S T (slot r j) l) := by
  have hij : slot r false ≠ slot r true := by cases r <;> decide
  have inj : Set.InjOn (edgePair v r) (subedges v T c d : Set E) :=
    (hp _ _ hij).mono (coe_subset.mpr (filter_subset _ _))
  rw [image_rate _ _ _ inj, coord_comp v r j]
  rfl

private theorem pair_le_all {U : Type*} [Fintype U] (F : U → ℝ) {a b : U}
    (hab : a ≠ b) (hF : ∀ u, 0 ≤ F u) : F a + F b ≤ ∑ u, F u := by
  classical
  simpa [hab] using sum_le_sum_of_subset_of_nonneg (f := F) (subset_univ ({a, b} : Finset U))
    (fun u _ _ => hF u)

/-- For each of two distinct children, select both directed row slots and the
first partner slot. All other summands of the global gain are nonnegative. -/
private theorem four_terms_le [DecidableEq A] [DecidableEq C] [Fintype C] (v : E → Fin 4 → A)
    (S : Fin 4 → Finset A) (T : Finset E) (c : Fin 4 → A → C) (dp dn : C × C)
    (hd : dp ≠ dn) (r : Bool) :
    (term v S T c dp (slot r false) (slot (!r) false) + term v S T c dp (slot r true) (slot (!r) false)) +
    (term v S T c dn (slot r false) (slot (!r) false) + term v S T c dn (slot r true) (slot (!r) false)) ≤
      totalGain v S T c := by
  let F d u j h := term v S T c d (slot u j) (slot (!u) h)
  have F0 d u j h : 0 ≤ F d u j h :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  let H d u j := ∑ h, F d u j h
  have H0 d u j : 0 ≤ H d u j := sum_nonneg fun h _ => F0 d u j h
  let J d u := ∑ j, H d u j
  have J0 d u : 0 ≤ J d u := sum_nonneg fun j _ => H0 d u j
  let D d := ∑ u, J d u
  have D0 d : 0 ≤ D d := sum_nonneg fun u _ => J0 d u
  have bound d : F d r false false + F d r true false ≤ D d := calc
    _ ≤ H d r false + H d r true := add_le_add
      (single_le_sum (fun h _ => F0 d r false h) (mem_univ false))
      (single_le_sum (fun h _ => F0 d r true h) (mem_univ false))
    _ ≤ J d r := pair_le_all _ Bool.false_ne_true (H0 d r)
    _ ≤ D d := single_le_sum (fun u _ => J0 d u) (mem_univ r)
  exact (add_le_add (bound dp) (bound dn)).trans (pair_le_all D hd D0)

private theorem scaled_min {N K t : ℕ} (hk : 0 < K) (h : N ≤ K * t) :
    1 / (K : ℝ) * N ≤ t := by
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (Nat.cast_pos.mpr hk), mul_comm]
  exact_mod_cast h

private theorem weight_errors {b n z w p q s t : ℝ} (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hz : b*n ≤ z) (hw : b*n ≤ w) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : b^12 * n ≤ 1024 * (p + q + s + t)) :
    b^13 / 1024 * n^2 ≤ (z*p + z*s) + (w*q + w*t) := calc
  _ = (b*n/1024) * (b^12*n) := by ring
  _ ≤ (b*n/1024) * (1024*(p+q+s+t)) := mul_le_mul_of_nonneg_left h (by positivity)
  _ = (b*n*p + b*n*s) + (b*n*q + b*n*t) := by ring
  _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hz hp) (mul_le_mul_of_nonneg_right hz hs))
    (add_le_add (mul_le_mul_of_nonneg_right hw hq) (mul_le_mul_of_nonneg_right hw ht))

/-- A two-packet component sign split forces a positive raw row-energy gain. -/
theorem signed_gain [DecidableEq A] [DecidableEq C] [Fintype C] (v : E → Fin 4 → A)
    (S : Fin 4 → Finset A) (T : Finset E) (c : Fin 4 → A → C) (N K : ℕ)
    (hs : Supported v T S) (hp : Simple v T) (sp : Split S T v N K c)
    (hN : 0 < N) (hK : 0 < K) (hmax : ∀ i, (S i).card ≤ N)
    (hdeg : ∀ i, ∀ a ∈ S i, N ≤ K * degree v T i a) :
    gainFloor K * (N : ℝ)^2 ≤ totalGain v S T c := by
  obtain ⟨k, I, Jp, Jn, s, hitI, hitP, hitN, hdiff, signs⟩ := sp.extremes
  let i (j : Bool) := slot (!k) j
  let l := slot k false
  let X (j : Bool) := cell S c (i j) I
  let d (J : C) := branch k I J
  let U (J : C) := subedges v T c (d J)
  let G (J : C) := (U J).image (edgePair v (!k))
  let z (J : C) : ℝ := (subpart S c (d J) l).card
  let b : ℝ := 1 / K
  let parent (j : Bool) := rate v S T (i j) l
  let err (J : C) (j : Bool) := RowEnergy23.err (X j) (RowEnergy23.rate (G J) (coord j) (z J)) (parent j)
  have hx (J : C) (e : E) (he : e ∈ U J) (j : Bool) : v e (i j) ∈ X j := by
    simpa only [d, i, X, part_fixed] using sub_support hs sp (d J) e he (i j)
  have hG (J : C) : G J ⊆ X false ×ˢ X true := by
    intro p hm
    obtain ⟨e, he, rfl⟩ := mem_image.mp hm
    exact mem_product.mpr ⟨hx J e he false, hx J e he true⟩
  obtain ⟨f, g, hginj, hfb, hgb, hr⟩ := ranked_slots (X false) (X true) (s (i false)) (s (i true))
  have hsides (J : C) (e : E) (he : e ∈ U J) :
      c (i false) (v e (i false)) = I ∧ c l (v e l) = J := by
    have h := (mem_filter.mp he).2
    change colorPair v c e = branch k I J at h
    simp only [i, l, anchor_color, h, branch_same, branch_opp, and_self]
  have ep : ∀ p ∈ G Jp, f p.1 < g p.2 := by
    intro p hm
    obtain ⟨e, he, rfl⟩ := mem_image.mp hm
    obtain ⟨hI, hJ⟩ := hsides Jp e he
    exact (hr _ (hx Jp e he false) _ (hx Jp e he true)).1
      ((signs e (mem_filter.mp he).1 hI).1 hJ)
  have en : ∀ p ∈ G Jn, g p.2 ≤ f p.1 := by
    intro p hm
    obtain ⟨e, he, rfl⟩ := mem_image.mp hm
    obtain ⟨hI, hJ⟩ := hsides Jn e he
    exact ((hr _ (hx Jn e he false) _ (hx Jn e he true)).2
      ((signs e (mem_filter.mp he).1 hI).2 hJ)).le
  have hnr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hkr : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hb : 0 < b := one_div_pos.mpr hkr
  have hb1 : b ≤ 1 := (div_le_one hkr).mpr (by exact_mod_cast Nat.succ_le_of_lt hK)
  have hz (J : C) : z J = (cell S c l J).card := by simp only [z, d, l, part_split]
  have zmin (J : C) (hJ : (cell S c l J).Nonempty) : b*N ≤ z J := by
    rw [hz]; exact scaled_min hK (sp.large k false J hJ false)
  have hxmax (j : Bool) : (X j).card ≤ N := (card_filter_le _ _).trans (hmax (i j))
  have hpool : (X false).card + (X true).card ≤ 2*N := by
    have := hxmax false; have := hxmax true; omega
  have hzN : z Jp ≤ N := by
    rw [hz]; exact_mod_cast (card_filter_le _ _).trans (hmax l)
  have hpos : 0 < ((S l).card : ℝ) :=
    Nat.cast_pos.mpr ((hitP false).mono (show cell S c l Jp ⊆ S l from filter_subset _ _)).card_pos
  have dm : ∀ x ∈ X false, b ≤ parent false x := by
    intro x h
    apply (le_div_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left (show ((S l).card : ℝ) ≤ N by exact_mod_cast hmax l) hb.le).trans
      (scaled_min hK (hdeg (i false) x (mem_filter.mp h).1))
  have inc : b^12 * N ≤ 1024 * (err Jp false + err Jn false + err Jp true + err Jn true) :=
    RowEnergy23.sign_split_gain (X false) (X true) (G Jp) (G Jn) (hG Jp) (hG Jn)
      f g hginj ep en N (z Jp) (z Jn) b hnr hb hb1 hzN (Nat.cast_nonneg _)
      (zmin Jp (hitP false)) (scaled_min hK (sp.large (!k) false I (hitI false) false))
      (by exact_mod_cast hxmax false) (by exact_mod_cast hxmax true)
      (fun x hx => by exact_mod_cast (hfb x hx).trans hpool)
      (fun y hy => by exact_mod_cast (hgb y hy).trans hpool) (parent false) (parent true) dm
  have herr (J : C) (j : Bool) : 0 ≤ err J j := RowEnergy23.err_nonneg _ _ _
  have hterm (J : C) (j : Bool) : z J * err J j = term v S T c (d J) (i j) l := by
    rw [term_project v S T c hp (d J) (!k) j l, part_fixed]
  have hd : d Jp ≠ d Jn := fun h => hdiff <| by
    simpa only [d, branch_same] using congrArg (fun d => which d k) h
  calc
    _ ≤ (z Jp * err Jp false + z Jp * err Jp true) + (z Jn * err Jn false + z Jn * err Jn true) :=
      weight_errors hb.le hnr.le (zmin Jp (hitP false)) (zmin Jn (hitN false))
        (herr Jp false) (herr Jn false) (herr Jp true) (herr Jn true) inc
    _ ≤ totalGain v S T c := by
      simp only [hterm]
      simpa only [Bool.not_not, i, l] using four_terms_le v S T c (d Jp) (d Jn) hd (!k)



end Erdos101.Packet
