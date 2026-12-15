import Submission.Affine
import Submission.Low
import Submission.Dictionary
import Submission.Multiplicity
import Submission.Parameters
import Submission.Counting

/-! A single binary palette for all fitted progressions. -/

namespace Erdos138Construction

set_option autoImplicit false

open Finset Filter

private abbrev Label (p : Data) (s : ℕ) := (Fin p.m → ℤ) × (Fin s → ℤ × ℤ)

private def word (p : Data) {s : ℕ} (Q : Fin s → ℕ) (ad : ℕ × ℕ) (t : Fin p.k) :
    Label p s := p.label Q (ad.1 + t.val * ad.2)

private def support {k : ℕ} {α : Type} [DecidableEq α] (w : Fin k → α) : Finset α :=
  Finset.univ.image w

private theorem mem_support {k : ℕ} {α : Type} [DecidableEq α] {w : Fin k → α} {v : α} :
    v ∈ support w ↔ ∃ t : Fin k, w t = v := by simp [support]

private theorem resize_fits {N N' k k' a d : ℕ} (hN : N ≤ N') (hk : k' ≤ k)
    (hf : Fits N k a d) : Fits N' k' a d := by
  refine ⟨hf.1, ?_⟩
  calc
    a + (k'-1)*d ≤ a + (k-1)*d :=
      Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hk 1)) a
    _ < N := hf.2
    _ ≤ N' := hN

private theorem fit_pair_bounds {N k a d : ℕ} (hk : 2 ≤ k) (hf : Fits N k a d) :
    a < N ∧ d < N := by
  have hd : d ≤ (k-1)*d := by
    simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
  exact ⟨(Nat.le_add_right _ _).trans_lt hf.2, (hd.trans (Nat.le_add_left _ _)).trans_lt hf.2⟩

private noncomputable def pairs (p : Data) : Finset (ℕ × ℕ) := by
  classical
  exact ((range p.N) ×ˢ (range p.N)).filter fun ad => Fits p.N p.k ad.1 ad.2

private theorem mem_pairs {p : Data} (hk : 2 ≤ p.k) {ad : ℕ × ℕ} :
    ad ∈ pairs p ↔ Fits p.N p.k ad.1 ad.2 := by
  classical
  unfold pairs
  rw [mem_filter]
  constructor
  · exact And.right
  · intro h
    obtain ⟨ha, hd⟩ := fit_pair_bounds hk h
    exact ⟨mem_product.2 ⟨mem_range.2 ha, mem_range.2 hd⟩, h⟩

private theorem ordered_triple {k : ℕ} (A : Finset (Fin k)) (h : 2 < A.card) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x < y ∧ y < z := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  rcases lt_or_gt_of_ne hab with ab | ba <;>
    rcases lt_or_gt_of_ne hac with ac | ca <;>
    rcases lt_or_gt_of_ne hbc with bc | cb <;>
    first
    | exact ⟨a, ha, b, hb, c, hc, by assumption, by assumption⟩
    | exact ⟨a, ha, c, hc, b, hb, by assumption, by assumption⟩
    | exact ⟨b, hb, a, ha, c, hc, by assumption, by assumption⟩
    | exact ⟨b, hb, c, hc, a, ha, by assumption, by assumption⟩
    | exact ⟨c, hc, a, ha, b, hb, by assumption, by assumption⟩
    | exact ⟨c, hc, b, hb, a, ha, by assumption, by assumption⟩

private theorem support_size {p : Data} {s : ℕ} {Q : Fin s → ℕ} (h : p.Valid Q)
    {ad : ℕ × ℕ} (hf : Fits p.N p.k ad.1 ad.2) :
    p.k ≤ 2 * (support (word p Q ad)).card := by
  classical
  let w := word p Q ad
  have hfib (v : Label p s) : (univ.filter (fun t : Fin p.k => w t = v)).card ≤ 2 := by
    by_contra! hh
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz⟩ := ordered_triple _ hh
    have ex := (mem_filter.1 hx).2
    have ey := (mem_filter.1 hy).2
    have ez := (mem_filter.1 hz).2
    exact label_no_triple h hf hxy hyz (ex.trans ey.symm) (ey.trans ez.symm)
  calc
    p.k = (univ : Finset (Fin p.k)).card := by simp
    _ = ∑ v ∈ support w, (univ.filter (fun t : Fin p.k => w t = v)).card :=
      card_eq_sum_card_image w univ
    _ ≤ ∑ _v ∈ support w, 2 := sum_le_sum (fun v _ => hfib v)
    _ = _ := by simp [w, mul_comm]

private theorem image_card_of_fibres {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ) (L : ℕ)
    (hb : ∀ r ∈ S.image f, ((S.filter fun x => f x = r).image g).card ≤ L) :
    (S.image g).card ≤ (S.image f).card * L := by
  let fibres (r : β) := (S.filter fun x => f x = r).image g
  calc
    _ ≤ ((S.image f).biUnion fibres).card := by
      apply card_le_card
      intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      exact mem_biUnion.2 ⟨f x, mem_image_of_mem _ hx,
        mem_image_of_mem _ (mem_filter.2 ⟨hx, rfl⟩)⟩
    _ ≤ ∑ r ∈ S.image f, (fibres r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ S.image f, L := sum_le_sum hb
    _ = _ := by simp

/-- Bounding only by the cardinality of all anchored low data suffices, with a wider parameter slack. -/
private theorem anchored_words {p : Data} {s : ℕ} {Q : Fin s → ℕ} (h : p.Valid Q)
    (E : Finset (ℕ × ℕ)) (hf : ∀ ad ∈ E, Fits p.N p.k ad.1 ad.2)
    (l : Fin p.m → ℤ) (ha : ∀ ad ∈ E, ∃ t : Fin p.k, p.low (ad.1 + t.val * ad.2) = l) :
    (E.image (word p Q)).card ≤ p.Bound Q := by
  classical
  let f (ad : ℕ × ℕ) := p.datum ad.1 ad.2
  let D := ∏ j, p.ObsBound (Q j)
  have hd := low_card affineCounting p h.hk (by have := h.hM; omega)
    (by have := h.hR; omega) E l ha
  have hs (r : _) (hr : r ∈ E.image f) : ((E.filter fun ad => f ad = r).image (word p Q)).card ≤ D := by
    obtain ⟨ad₀, _, hr₀⟩ := mem_image.1 hr
    let S := E.filter fun ad => f ad = r
    let obsAt (j : Fin s) (ad : ℕ × ℕ) (t : Fin p.k) := p.obs (Q j) (ad.1 + t.val * ad.2)
    let P := Fintype.piFinset (fun j => S.image (obsAt j))
    let decode (u : Fin s → Fin p.k → ℤ × ℤ) (t : Fin p.k) : Label p s :=
      (p.low (ad₀.1 + t.val * ad₀.2), fun j => u j t)
    have hsurj : Set.SurjOn decode ↑P ↑(S.image (word p Q)) := by
      intro w hw
      obtain ⟨ad, had, rfl⟩ := mem_image.1 hw
      refine ⟨fun j => obsAt j ad, Fintype.mem_piFinset.2 (fun j => mem_image_of_mem _ had), ?_⟩
      have hlo := datum_low p (hr₀.trans (mem_filter.1 had).2.symm)
      funext t
      exact Prod.ext (congrFun hlo t) rfl
    calc
      _ ≤ P.card := card_le_card_of_surjOn decode hsurj
      _ = ∏ j, (S.image (obsAt j)).card := Fintype.card_piFinset _
      _ ≤ D := prod_le_prod' (fun j _ =>
        obs_card affineCounting p (Q j) h.hk h.hm h.hM h.hR (h.hQ j) (h.hsmall j) S
          (fun ad had => hf ad (mem_filter.1 had).1) r (fun _ had => (mem_filter.1 had).2))
  exact (image_card_of_fibres E f (word p Q) D hs).trans (Nat.mul_le_mul_right D hd)

/-- Fitted progressions of length `k` are all split by a single binary word. -/
def Avoids (N k : ℕ) (c : ℕ → Fin 2) : Prop :=
  ∀ a d : ℕ, Fits N k a d → ¬ ∃ b : Fin 2, ∀ t : Fin k, c (a + t.val*d) = b

/-- The quotient and curvature data allow the counting local lemma to choose the palette. -/
theorem exists_avoider {p : Data} {s : ℕ} {Q : Fin s → ℕ} (h : p.Valid Q) :
    ∃ c, Avoids p.N p.k c := by
  classical
  have hk₂ : 2 ≤ p.k := by have := h.hk; omega
  let E₀ := pairs p
  let E := E₀.image (word p Q)
  let V (w : Fin p.k → Label p s) := support w
  let U := E.biUnion V
  let bad (w : Fin p.k → Label p s) : Finset (Finset (Label p s)) := {∅, V w}
  let β : ℝ := 3/2
  have hβ : 0 < β := by norm_num [β]
  have hne : ∀ w ∈ E, (V w).Nonempty := by
    intro w _
    let t : Fin p.k := ⟨0, by omega⟩
    exact ⟨w t, mem_support.2 ⟨t, rfl⟩⟩
  have hV (w : Fin p.k → Label p s) (hw : w ∈ E) : V w ⊆ U :=
    fun _ hv => mem_biUnion.2 ⟨w, hw, hv⟩
  have hinc {v : Label p s} :
      (Erdos138Counting.incident E V U v).card ≤ p.Bound Q := by
    let S := E₀.filter fun ad => v ∈ V (word p Q ad)
    have hsub : Erdos138Counting.incident E V U v ⊆ S.image (word p Q) := by
      intro w hw
      obtain ⟨hwE, _, hv⟩ := (Erdos138Counting.mem_incident E V).1 hw
      obtain ⟨ad, had, rfl⟩ := mem_image.1 hwE
      exact mem_image_of_mem _ (mem_filter.2 ⟨had, hv⟩)
    apply (card_le_card hsub).trans
    apply anchored_words h S (fun ad had => (mem_pairs hk₂).1 (mem_filter.1 had).1) v.1
    intro ad had
    obtain ⟨t, ht⟩ := mem_support.1 (mem_filter.1 had).2
    exact ⟨t, congrArg Prod.fst ht⟩
  obtain ⟨b, hb⟩ := h.hk8
  have hb4 : 4 ≤ b := by have := h.hk; omega
  have hd : p.k / 8 = b := by omega
  have hcount (v : Label p s) : (Erdos138Counting.incident E V U v).card ≤ 2^b :=
    hinc.trans (hd ▸ h.hcount)
  have hden (w : Fin p.k → Label p s) (hw : w ∈ E) :
      (2 : ℝ)^(b+2) ≤ β^((V w).card-1) := by
    obtain ⟨ad, had, rfl⟩ := mem_image.1 hw
    have hs := support_size h ((mem_pairs hk₂).1 had)
    change p.k ≤ 2 * (V (word p Q ad)).card at hs
    calc
      _ ≤ (β^2)^(b+2) := pow_le_pow_left₀ (by norm_num) (by norm_num [β]) _
      _ = β^(2*(b+2)) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [β]) (by omega)
  have hbad (w : Fin p.k → Label p s) : (bad w).card ≤ 2 := Finset.card_le_two
  have hweight (v : Label p s) (_hv : v ∈ U) :
      ∑ w ∈ Erdos138Counting.incident E V U v, ((bad w).card : ℝ) / β^((V w).card-1) ≤ 2-β := by
    let I := Erdos138Counting.incident E V U v
    have hsum : ∑ w ∈ I, ((bad w).card : ℝ) / β^((V w).card-1) ≤
        ∑ _w ∈ I, (2 : ℝ) / (2 : ℝ)^(b+2) := by
      apply sum_le_sum
      intro w hw
      have hwE := ((Erdos138Counting.mem_incident E V).1 hw).1
      exact div_le_div₀ (by positivity) (by exact_mod_cast hbad w) (by positivity) (hden w hwE)
    dsimp only [I] at hsum
    apply hsum.trans
    rw [sum_const, nsmul_eq_mul]
    calc
      _ ≤ ((2 : ℝ)^b) * (2 / (2 : ℝ)^(b+2)) := by
        gcongr
        exact_mod_cast hcount v
      _ = 2-β := by
        rw [pow_add]
        have hp : (2 : ℝ)^b ≠ 0 := by positivity
        norm_num [β]
        field_simp
        ring
  obtain ⟨T, hT⟩ := Erdos138Counting.solution_of_weight E V bad hβ hne hweight
  refine ⟨fun n => if p.label Q n ∈ T then 1 else 0, ?_⟩
  intro a d hf hm
  let w := word p Q (a,d)
  have hw : w ∈ E := mem_image_of_mem _ ((mem_pairs hk₂).2 hf)
  have hn := ((Erdos138Counting.mem_solutions E V bad).1 hT).2 w hw (hV w hw)
  obtain ⟨b', hmono⟩ := hm
  have hc (t : Fin p.k) : (if w t ∈ T then (1 : Fin 2) else 0) = b' := hmono t
  apply hn
  fin_cases b'
  · have hsz : T ∩ V w = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro v hv
      obtain ⟨hvT, hvV⟩ := mem_inter.1 hv
      obtain ⟨t, rfl⟩ := mem_support.1 hvV
      have ht := hc t
      rw [if_pos hvT] at ht
      exact (by decide : (1 : Fin 2) ≠ 0) ht
    simp [bad, hsz]
  · have hsz : T ∩ V w = V w := by
      apply inter_eq_right.2
      intro v hv
      obtain ⟨t, rfl⟩ := mem_support.1 hv
      by_contra hh
      have ht := hc t
      rw [if_neg hh] at ht
      exact (by decide : (0 : Fin 2) ≠ 1) ht
    simp [bad, hsz]

/-- Every fixed exponential size is eventually attained by an avoiding word. -/
theorem eventual_avoidance (b : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ c, Avoids (b^k) k c := by
  filter_upwards [eventual_parameters b] with k hk
  obtain ⟨p, s, Q, h, hpk, hN⟩ := hk
  obtain ⟨c, hc⟩ := exists_avoider h
  refine ⟨c, ?_⟩
  intro a d hf
  rintro ⟨v, hv⟩
  exact hc a d (resize_fits hN hpk hf) ⟨v, fun t => hv (Fin.castLE hpk t)⟩

end Erdos138Construction
