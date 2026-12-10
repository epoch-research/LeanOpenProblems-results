import Submission.PC.Rows
import Submission.PC.SampleU
import Submission.PC.SampleLocal
import Submission.PC.SampleCap
import Submission.PC.SampleW

/-!
# Finite private-curvature coloring

The label sampler is indexed by the low-word dictionary, not by the physical rows.
The residue and exact-address samplers cap flips on the physical rows; only the
lower (repair) tests for the exact-address sampler use the repair dictionary.
-/

namespace PC
open Finset

/-- Choose a single coloring attaining both shades in every row. The dictionaries may
contain unused entries: it suffices that they contain all actually queried tests. -/
theorem sampleRows {E H : Type*} [Fintype E] [Fintype H] [DecidableEq H]
    {k K L s bV bW capV capW : ℕ}
    (lo : E → Fin k → H) (val : E → Fin k → Fin (K+1)) (M : E → Fin (K+1))
    (q : H → ℕ) (D : Finset ((Fin k → H) × Fin (K+1)))
    (T : Finset (Finset (H × Fin (K+1))))
    (hM : ∀ e, 0 < (M e).val) (hrow : ∀ e, IsRow (lo e) (val e) (M e).val)
    (hp : ∀ h, (q h).Prime) (hq : ∀ h, k < q h)
    (hD : ∀ e, (lo e, M e) ∈ D)
    (hT : ∀ e, (badSites (lo e) q (M e).val).image (fun j => (lo e j, val e j)) ∈ T)
    (hL : 0 < L) (hLk : L ≤ k) (hbV : 2 ≤ bV) (hbW : 2 ≤ bW)
    (hs : s ≤ L / (8*bV)) (hloc : ∀ h, 4*(q h)^3 ≤ 2^(L / (8*bV)))
    (hUbudget : 2*D.card < 2^(k / (128*L)))
    (hVbudget : Fintype.card E * 2^(2*k+1) < bV^(capV/2))
    (hWbudget : Fintype.card E * 2^(k+1) < bW^(capW/2))
    (hTbudget : 4*T.card < 2^(k / (6*bW)))
    (hshort : 64*(capV+capW) ≤ k) (hlong : 6*L*capW ≤ k*s) :
    ∃ F : H → Fin (K+1) → Bool, ∀ (e : E) (shade : Bool),
      ∃ j : Fin k, F (lo e j) (val e j) = shade := by
  classical
  -- U sees only the low word and its common curvature.
  let word (d : D) := d.val.1
  let shorts (d : D) := shortSites (word d) q d.val.2.val L
  obtain ⟨U, hU⟩ := sampleU word shorts hL (fun d h =>
    (shortSites_label_weight_lt (w := word d) (q := q) (M := d.val.2.val) hL h).le)
    (by simpa using hUbudget)
  -- Condition each residue table on local richness while capping all good-site flips.
  let _ : ∀ h, NeZero (q h) := fun h => ⟨(hp h).ne_zero⟩
  let G (h : H) := univ.filter fun u : ZMod (q h) → Fin bV =>
    LocalCondition (q h) L s (fun x => decide ((u x).val = 0))
  let good (e : E) := goodSites (lo e) q (M e).val
  let res (e : E) (j : Fin k) : Σ h, ZMod (q h) := ⟨lo e j, (val e j).val⟩
  obtain ⟨vTab, hvTab, hVcap₀⟩ := sampleCap q G good res hbV
    (fun h => by
      simpa [G] using sampleLocal_half hbV (quad_zmod_fin_card (hp h) (hLk.trans (hq h).le)) hs (hloc h))
    (fun e => row_mod_sigma_fiber_le_two (hrow e) q hp hq (good e) Subset.rfl) hVbudget
  let V (h : H) (x : ZMod (q h)) : Bool := decide ((vTab h x).val = 0)
  have rich (h : H) : LocalRich (q h) L s (V h) := (mem_filter.mp (hvTab h)).2
  have hVcap (e : E) (P : Finset (Fin k)) (hP : P ⊆ good e) :
      (P.filter fun j => V (lo e j) (val e j).val = true).card < capV := by
    apply (card_le_card (filter_subset_filter _ hP)).trans_lt
    simpa only [V, res, decide_eq_true_eq] using hVcap₀ e
  -- W acts on exact addresses; its cap applies even to sites outside goodSites.
  let key (e : E) (j : Fin k) := (lo e j, val e j)
  let base (a : H × Fin (K+1)) := uvBit q U V a.1 a.2.val
  obtain ⟨W, hWcap₀, hWtests⟩ := sampleW T base (fun _ : E => univ) key hbW
    (fun e => row_exact_fiber_le_two (hrow e) (hM e) univ) hWbudget hTbudget
  let flip (a : H × Fin (K+1)) : Bool := decide ((W a).val = 0)
  let finalBit (a : H × Fin (K+1)) := base a ^^ flip a
  have hWcap (e : E) (P : Finset (Fin k)) :
      (P.filter fun j => flip (key e j) = true).card < capW := by
    apply (card_le_card (filter_subset_filter _ (subset_univ P))).trans_lt
    simpa only [flip, decide_eq_true_eq] using hWcap₀ e
  refine ⟨fun h x => finalBit (h, x), fun e shade => ?_⟩
  by_contra hmiss
  have pre (P : Finset (Fin k)) : (P.filter fun j => base (key e j) = shade).card < capW := by
    have he : P.filter (fun j => finalBit (key e j) = shade) = ∅ :=
      filter_eq_empty_iff.mpr fun j _ hj => hmiss ⟨j, hj⟩
    have loss := shade_hits_le_xor_hits_add_ones P (fun j => base (key e j))
      (fun j => flip (key e j)) shade
    change _ ≤ (P.filter fun j => finalBit (key e j) = shade).card + _ at loss
    rw [he, card_empty, zero_add] at loss
    exact loss.trans_lt (hWcap e P)
  rcases large_site_category (lo e) q (M e).val L with hB | hI | hJ
  · -- Exact-address multiplicity at most two turns a large bad part into an active test.
    let B := badSites (lo e) q (M e).val
    have hcard := card_le_image_card_mul_of_multiplicity B (key e) 2
      (row_exact_fiber_le_two (hrow e) (hM e) B)
    change k ≤ 3*B.card at hB
    obtain ⟨a, ha, hit⟩ := hWtests (B.image (key e)) (hT e) (show k ≤ 6*(B.image (key e)).card by omega) shade
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    exact hmiss ⟨j, hit⟩
  · -- On short sites the U quota exceeds the total possible V and W losses.
    let I := shortSites (lo e) q (M e).val L
    have count := hU (⟨(lo e, M e), hD e⟩ : D) hI shade
    change k ≤ 64*(I.filter fun j => U (lo e j) = shade).card at count
    have loss := shade_hits_le_xor_hits_add_ones I (fun j => U (lo e j))
      (fun j => V (lo e j) (val e j).val) shade
    change (I.filter fun j => U (lo e j) = shade).card ≤
      (I.filter fun j => base (key e j) = shade).card +
      (I.filter fun j => V (lo e j) (val e j).val = true).card at loss
    have hv := hVcap e I (filter_subset _ _)
    have hw := pre I
    omega
  · -- On long sites the local quadratic tests supplied a pre-W quota of k*s/(6*L).
    let J := longSites (lo e) q (M e).val L
    have cnt := longSites_xor_hits (hrow e) q hL U V (fun h _ => rich h) shade
    change J.card*s ≤ 2*L*(J.filter fun j => base (key e j) = shade).card at cnt
    change k ≤ 3*J.card at hJ
    have hk : k*s ≤ 6*L*(J.filter fun j => base (key e j) = shade).card := calc
      k*s ≤ 3*J.card*s := Nat.mul_le_mul_right s hJ
      _ = 3*(J.card*s) := Nat.mul_assoc ..
      _ ≤ 3*(2*L*(J.filter fun j => base (key e j) = shade).card) := Nat.mul_le_mul_left 3 cnt
      _ = _ := by ring
    exact (not_lt_of_ge (hlong.trans hk)) (Nat.mul_lt_mul_of_pos_left (pre J) (by omega))

end PC
