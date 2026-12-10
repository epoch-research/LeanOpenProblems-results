import Submission.Proof.PoleLayerInverse
import Submission.Proof.PoleLayerPrune

/-!
# From a dense follow bill to distinct edges on size-bounded layers

Finite, doubled-length version of the tail and extraction in `104quantgenus/Layers.md`.
For a followed pole of order `d`, the bill is exactly `d` ticks (ordinary length `d/2`).
The hereditary input is `OnePlace` on arbitrary physical pin restrictions at *one*
place. The height inputs bound sums over places of actual poles and pair contacts.
Neither input is a bound on the large-block bill or an assumption of many good edges.
-/

universe uP uE uV uK

namespace Audit104.PoleLayer.Model
open Finset
open scoped Classical
noncomputable section

variable {P E V K : Type*} {T : Table P E} (D : Model T V K)

def totalLength (e : E) := ∑ v ∈ D.follow e, D.pole v (T.p e)
def bill [Fintype E] := ∑ e, D.totalLength e

variable [Fintype V]
/-- Small **paying** layers of one site. Both its endpoint-class size and the
size of the layer's polar hub list are strictly below `L`. -/
def smallLayers (L : ℕ) (e : E) := D.layers.filter fun l ↦
  D.Pays l e ∧ max (D.c l (D.key l e)) (D.u l) < L
def smallLength (L : ℕ) (e : E) := (D.smallLayers L e).card

/-- The half-tick convention neither duplicates a place nor loses the `d=1` case. -/
theorem paidTicks_card (e : E) : (D.layers.filter (fun l ↦ D.Pays l e)).card = D.totalLength e := by
  rw [D.count_ticks]
  calc
    _ = ∑ v, if v ∈ D.follow e then D.pole v (T.p e) else 0 := by
      apply sum_congr rfl
      intro v _
      let d := D.pole v (T.p e)
      have ht : d ≤ D.top := D.pole_le_top v (T.p_mem e)
      by_cases hv : v ∈ D.follow e
      · have hi : ((range (2 * D.top)).filter fun k ↦ D.Pays (v,k) e) = Ico d (2*d) := by
          ext k
          simp only [mem_filter, mem_range, Pays, hv, true_and, mem_Ico]
          change (k < 2 * D.top ∧ d ≤ k ∧ k < 2*d) ↔ d ≤ k ∧ k < 2*d
          omega
        rw [hi, Nat.card_Ico, if_pos hv]
        change 2*d - d = d
        omega
      · simp [Pays, hv]
    _ = _ := by simp only [sum_ite_mem, univ_inter, totalLength]

theorem smallLength_le_poles (L : ℕ) (e : E) : D.smallLength L e ≤ ∑ v, D.pole v (T.p e) := calc
  _ ≤ (D.layers.filter fun l ↦ D.Pays l e).card := card_le_card
    (monotone_filter_right D.layers (fun _ _ he ↦ he.1))
  _ = D.totalLength e := D.paidTicks_card e
  _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

variable [Fintype E]
theorem bill_eq_layers : D.bill = ∑ l ∈ D.layers, (D.paying l).card := by
  unfold bill paying
  rw [sum_card_filter_swap D.layers univ D.Pays]
  exact sum_congr rfl fun e _ ↦ (D.paidTicks_card e).symm

/-- This identity changes from layer/class multiplicity to the lengths of
individual sites. A site is in exactly one class on every tick where it pays. -/
theorem bill_split (L : ℕ) : D.bill = D.largeMass L + ∑ e, D.smallLength L e := by
  rw [D.bill_eq_layers]
  have hlarge (l : V × ℕ) : (∑ b ∈ D.largeKeys L l, D.m l b) =
      ((D.paying l).filter fun e ↦ L ≤ max (D.c l (D.key l e)) (D.u l)).card := by
    unfold m block
    rw [sum_card_fiberwise_eq_card_filter (D.paying l) (D.largeKeys L l) (D.key l)]
    congr 1
    ext e
    have hk : D.key l e ∈ D.keys l := mem_image_of_mem _ (T.q_end e)
    simp only [largeKeys, mem_filter, hk, true_and]
  calc
    _ = ∑ l ∈ D.layers, ((∑ b ∈ D.largeKeys L l, D.m l b) +
        (univ.filter fun e ↦ D.Pays l e ∧ max (D.c l (D.key l e)) (D.u l) < L).card) := by
      apply sum_congr rfl
      intro l _
      rw [hlarge]
      convert (card_filter_add_card_filter_not (s := D.paying l)
        (fun e ↦ L ≤ max (D.c l (D.key l e)) (D.u l))).symm using 2
      congr 1
      ext e
      simp [paying]
    _ = _ := by
      rw [sum_add_distrib, sum_card_filter_swap D.layers univ
        (fun l e ↦ D.Pays l e ∧ max (D.c l (D.key l e)) (D.u l) < L)]
      rfl

/-- Per-pin and per-ordered-distinct-pair height inputs. For instance the
product formula `∑ contact(i,j) = H(y_i)+H(y_j)` with heights ≤ `H` supplies `pair`. -/
structure HeightCaps (H : ℝ) : Prop where
  hub : ∀ p ∈ T.hubs, (∑ v, D.pole v p : ℕ) ≤ H
  pair : ∀ ij ∈ T.ends.offDiag, (∑ v, D.contact v ij.1 ij.2 : ℕ) ≤ 2 * H

private theorem cast_sum_bound {A : Type*} (s : Finset A) (w : A → ℕ) {H : ℝ}
    (h : ∀ a ∈ s, (w a : ℝ) ≤ H) : ((∑ a ∈ s, w a : ℕ) : ℝ) ≤ s.card * H := by
  rw [Nat.cast_sum]
  simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul (fun a ↦ (w a : ℝ)) H h

omit [Fintype E] in
theorem budget_le {n : ℕ} (hn : T.pins.card ≤ n) {H : ℝ} (hH : 0 ≤ H) (hcap : D.HeightCaps H) :
    (D.budget : ℝ) ≤ 10 * (n : ℝ)^2 * H := by
  have he : T.ends.card ≤ n := (card_le_card (subset_union_right (s₁ := T.hubs))).trans hn
  have hh : T.hubs.card ≤ n := (card_le_card (subset_union_left (s₂ := T.ends))).trans hn
  have hpair : T.ends.offDiag.card ≤ n^2 := by
    rw [offDiag_card, ← sq]
    exact (Nat.sub_le ..).trans (Nat.pow_le_pow_left he 2)
  have h₁ : (D.hubTotal : ℝ) ≤ n * H :=
    (cast_sum_bound _ _ hcap.hub).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) hH)
  have h₂ : (D.pairTotal : ℝ) ≤ (n : ℝ)^2 * (2*H) := by
    apply (cast_sum_bound _ _ hcap.pair).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpair) (by positivity)
  calc
    (D.budget : ℝ) = 4 * D.pairTotal + 2 * (T.ends.card : ℝ) * D.hubTotal := by
      unfold budget; push_cast; rfl
    _ ≤ 4 * ((n : ℝ)^2 * (2*H)) + 2 * (n : ℝ) * (n * H) := by
      gcongr
    _ = _ := by ring

/-- Long sites and their *actual* opposite edges; orientation is unambiguous
because the left and right physical roles are disjoint. -/
def longSites (L : ℕ) (t : ℝ) : Finset E := univ.filter fun e ↦ t ≤ (D.smallLength L e : ℝ)
def longEdges (L : ℕ) (t : ℝ) := (D.longSites L t).image T.edge

theorem mem_longEdges {L : ℕ} {t : ℝ} {ij : P × P} : ij ∈ D.longEdges L t ↔
    ∃ e, T.edge e = ij ∧ t ≤ (D.smallLength L e : ℝ) := by
  simp only [longEdges, longSites, mem_image, mem_filter, mem_univ, true_and, and_comm]

private theorem threshold_bound (L : ℕ) {t H : ℝ} (ht : 0 ≤ t)
    (hhub : ∀ p ∈ T.hubs, (∑ v, D.pole v p : ℕ) ≤ H) :
    ((∑ e, D.smallLength L e : ℕ) : ℝ) ≤ Fintype.card E * t + (D.longEdges L t).card * H := by
  have h (e : E) : (D.smallLength L e : ℝ) ≤ t + (if t ≤ (D.smallLength L e : ℝ) then H else 0) := by
    split_ifs with h
    · have hh := (Nat.cast_le.mpr (D.smallLength_le_poles L e) :
          (D.smallLength L e : ℝ) ≤ (∑ v, D.pole v (T.p e) : ℕ))
      linarith [hhub _ (T.p_mem e)]
    · simpa only [add_zero] using (le_of_not_ge h)
  rw [Nat.cast_sum]
  apply (sum_le_sum (s := univ) fun e _ ↦ h e).trans_eq
  rw [sum_add_distrib, ← sum_filter]
  have hinj : Function.Injective T.edge := T.qr_inj
  rw [longEdges, card_image_of_injective _ hinj]
  simp only [sum_const, card_univ, nsmul_eq_mul, longSites]

/-- A dense bill retains at least half its density floor on small paying blocks. -/
theorem smallMass_of_dense_bill {F : ℕ → ℝ} (hop : D.OnePlace F) {L n : ℕ} (hn : T.pins.card ≤ n)
    {a C J δ : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J) (hδ : 0 ≤ δ)
    (hsmall : 20 * δ * C ≤ a) (hF : ∀ N ≥ L, F N ≤ δ^2 * (N : ℝ)^2)
    (hcap : D.HeightCaps (C*J)) (hdense : a * (n : ℝ)^2 * J ≤ D.bill) :
    a/2 * (n : ℝ)^2 * J ≤ (∑ e, D.smallLength L e : ℕ) := by
  have hbudget := D.budget_le hn (mul_nonneg hC hJ) hcap
  have htail := (D.largeMass_le hop hδ hF).trans (mul_le_mul_of_nonneg_left hbudget hδ)
  have htail' : (D.largeMass L : ℝ) ≤ a/2 * (n : ℝ)^2 * J := by
    apply htail.trans
    nlinarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (n : ℝ)^2 * J by positivity)]
  have hsplit := congrArg (fun k : ℕ ↦ (k : ℝ)) (D.bill_split L)
  simp only [Nat.cast_add] at hsplit
  linarith only [hdense, hsplit, htail']

/-- Once small-block mass is known, extracting many long edges needs only the
per-hub cap (no one-place estimate and no contact sum). -/
theorem longEdges_of_smallMass {L n : ℕ} (hn : T.pins.card ≤ n) {a C J : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hJ : 0 < J)
    (hhub : ∀ p ∈ T.hubs, (∑ v, D.pole v p : ℕ) ≤ C*J)
    (hsmall : a/2 * (n : ℝ)^2 * J ≤ (∑ e, D.smallLength L e : ℕ)) :
    a / (4*C) * (n : ℝ)^2 ≤ (D.longEdges L (a/4*J)).card := by
  have hth := D.threshold_bound L (t := a/4*J) (by positivity) hhub
  have he : T.ends.card ≤ n := (card_le_card (subset_union_right (s₁ := T.hubs))).trans hn
  have hnum : (Fintype.card E : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast T.sites_le.trans (Nat.pow_le_pow_left he 2)
  have hcount := mul_le_mul_of_nonneg_right hnum (show 0 ≤ a/4*J by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right (a := J) _ hJ
  linarith only [hsmall, hth, hcount]

/-- Quantitative dense-bill extraction in doubled units. Every edge counted on
the right has at least `(a/4) J` ticks paying with **both** sizes `< L`. -/
theorem dense_bill_longEdges {F : ℕ → ℝ} (hop : D.OnePlace F) {L n : ℕ} (hn : T.pins.card ≤ n)
    {a C J δ : ℝ} (ha : 0 < a) (hC : 0 < C) (hJ : 0 < J) (hδ : 0 ≤ δ)
    (hsmall : 20 * δ * C ≤ a) (hF : ∀ N ≥ L, F N ≤ δ^2 * (N : ℝ)^2)
    (hcap : D.HeightCaps (C*J)) (hdense : a * (n : ℝ)^2 * J ≤ D.bill) :
    a / (4*C) * (n : ℝ)^2 ≤ (D.longEdges L (a/4*J)).card :=
  D.longEdges_of_smallMass hn ha hC hJ hcap.hub
    (D.smallMass_of_dense_bill hop hn hC.le hJ.le hδ hsmall hF hcap hdense)

/-- From a qualitative ordinary envelope, choose one cutoff *before* the table,
place and site types, and budgets. No rate of decay of the envelope is needed. -/
theorem exists_cutoff {F : ℕ → ℝ} (hF : ∀ δ : ℝ, 0 < δ → ∃ L : ℕ, ∀ N ≥ L, F N ≤ δ^2 * (N : ℝ)^2)
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∃ L : ℕ, ∀ {P : Type uP} {E : Type uE} {V : Type uV} {K : Type uK} [Fintype E] [Fintype V]
      (T : Table P E) (D : Model T V K), D.OnePlace F → ∀ n : ℕ, T.pins.card ≤ n →
      ∀ J : ℝ, 0 < J → D.HeightCaps (C*J) → a * (n : ℝ)^2 * J ≤ D.bill →
      a / (4*C) * (n : ℝ)^2 ≤ (D.longEdges L (a/4*J)).card := by
  let δ := a / (20*C)
  have hp : 0 < δ := div_pos ha (by positivity)
  obtain ⟨L, hL⟩ := hF δ hp
  refine ⟨L, ?_⟩
  intro P E V K _ _ T D hop n hn J hJ hcap hd
  apply D.dense_bill_longEdges hop hn ha hC hJ hp.le _ hL hcap hd
  dsimp only [δ]
  field_simp
  linarith

/-- Without the hereditary hypothesis there is still an inverse alternative at
*any* cutoff. In the second outcome all the witness's sites are mixed at one
place, `N > θ L` physical pins are used, and `m > θ² N²`, with `θ = a/(20C)`. -/
theorem dense_bill_alternative (L : ℕ) {n : ℕ} (hn : T.pins.card ≤ n) {a C J : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hJ : 0 < J) (hcap : D.HeightCaps (C*J))
    (hdense : a * (n : ℝ)^2 * J ≤ D.bill) :
    a / (4*C) * (n : ℝ)^2 ≤ (D.longEdges L (a/4*J)).card ∨ D.InverseWitness L (a/(20*C)) := by
  by_cases h : a/2 * (n : ℝ)^2 * J ≤ (∑ e, D.smallLength L e : ℕ)
  · exact Or.inl (D.longEdges_of_smallMass hn ha hC hJ hcap.hub h)
  right
  have hθ : 0 < a/(20*C) := by positivity
  apply D.inverse_of_largeMass hθ
  have hbudget := D.budget_le hn (mul_nonneg hC.le hJ.le) hcap
  apply (mul_le_mul_of_nonneg_left hbudget hθ.le).trans_lt
  have hscale : a/(20*C) * (10 * (n : ℝ)^2 * (C*J)) = a/2 * (n : ℝ)^2 * J := by
    field_simp; ring
  rw [hscale]
  have hsplit := congrArg (fun k : ℕ ↦ (k : ℝ)) (D.bill_split L)
  simp only [Nat.cast_add] at hsplit
  linarith only [hdense, hsplit, lt_of_not_ge h]

/-- Distinct eligible partners of `i` at this small tick of a restricted graph. -/
def neighbors (G : Finset E) (L : ℕ) (l : V × ℕ) (i : P) :=
  ((T.incident G i).filter fun e ↦ l ∈ D.smallLayers L e).image (T.partner i)

omit [Fintype E] in
theorem sum_neighbors (G : Finset E) (L : ℕ) (i : P) :
    ∑ l ∈ D.layers, (D.neighbors G L l i).card = ∑ e ∈ T.incident G i, D.smallLength L e := by
  have hinj (l : V × ℕ) := (T.partner_injOn G i).mono
    (coe_subset.mpr (filter_subset (fun e ↦ l ∈ D.smallLayers L e) (T.incident G i)))
  simp only [neighbors, card_image_of_injOn (hinj _)]
  rw [sum_card_filter_swap D.layers (T.incident G i) (fun l e ↦ l ∈ D.smallLayers L e)]
  apply sum_congr rfl
  intro e _
  have hs : D.smallLayers L e ⊆ D.layers := filter_subset ..
  rw [filter_mem_eq_inter, inter_eq_right.mpr hs]
  rfl

theorem neighbors_lt {G : Finset E} {L : ℕ} {l : V × ℕ} {i : P}
    (hn : (D.neighbors G L l i).Nonempty) : (D.neighbors G L l i).card < L ∧ D.u l < L := by
  have spec (j : P) (hj : j ∈ D.neighbors G L l i) : j ∈ D.cluster l (D.label l i) ∧
      D.c l (D.label l i) < L ∧ D.u l < L := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hj
    obtain ⟨hi, hs⟩ := mem_filter.mp he
    obtain ⟨_, hp, hmax⟩ := mem_filter.mp hs
    have hb : e ∈ D.block l (D.key l e) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
    obtain ⟨_, hq, hr, _⟩ := D.block_support hb
    obtain ⟨hc, hu⟩ := max_lt_iff.mp hmax
    by_cases eq : T.q e = i
    · subst i
      simp only [Table.partner]
      exact ⟨hr, hc, hu⟩
    · have eq' := (mem_filter.mp hi).2.resolve_left eq
      have hk : D.label l i = D.key l e := eq' ▸ (mem_filter.mp hr).2
      simp only [Table.partner, if_neg eq, hk]
      exact ⟨hq, hc, hu⟩
  obtain ⟨j, hj⟩ := hn
  exact ⟨(card_le_card (fun x hx ↦ (spec x hx).1)).trans_lt (spec j hj).2.1, (spec j hj).2.2⟩

/-- Apply this to the long edges from `dense_bill_longEdges`. Retain half the
edge density and obtain the endpoint length lower bound, summed with partner
multiplicity. On each participating tick `neighbors_lt` bounds the number of
*different* eligible partners. All lengths use the original assignments. -/
theorem prune_longEdges {L n : ℕ} (hn : T.pins.card ≤ n) {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hlong : b * (n : ℝ)^2 ≤ (D.longEdges L t).card) : ∃ G ⊆ D.longSites L t,
    b/2 * (n : ℝ)^2 ≤ (G.image T.edge).card ∧ ∀ i, (T.incident G i).Nonempty →
      b/2 * n ≤ ((T.incident G i).card : ℝ) ∧ b/2 * n * t ≤ (∑ l ∈ D.layers, (D.neighbors G L l i).card : ℕ) := by
  let d := b/2 * (n : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨G, hG, hcount, hdegree⟩ := T.prune (D.longSites L t) hd
  have hinj : Function.Injective T.edge := T.qr_inj
  rw [longEdges, card_image_of_injective _ hinj] at hlong
  refine ⟨G, hG, ?_, fun i hi ↦ ⟨hdegree i hi, ?_⟩⟩
  · rw [card_image_of_injective _ hinj]
    have he : T.ends.card ≤ n := (card_le_card (subset_union_right (s₁ := T.hubs))).trans hn
    have hloss := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr he) hd
    dsimp only [d] at hloss hcount
    linarith only [hlong, hcount, hloss]
  · rw [D.sum_neighbors, Nat.cast_sum]
    apply (mul_le_mul_of_nonneg_right (hdegree i hi) ht).trans
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he ↦ (mem_filter.mp (hG (mem_filter.mp he).1)).2

end
end Audit104.PoleLayer.Model
