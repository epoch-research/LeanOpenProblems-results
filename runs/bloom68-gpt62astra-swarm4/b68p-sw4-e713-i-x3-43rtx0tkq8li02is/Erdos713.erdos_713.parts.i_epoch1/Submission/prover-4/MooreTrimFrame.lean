import Submission.MooreTrimPrune
import Submission.MooreDensity

/-!
# A frame-ready private subgraph

The last graph has all the numerical hypotheses of `extract_frame_relative`.
The scale restriction `n ≈ 2*4^j` is **not** needed for trimming. It is only
used to rule out proximity of the resulting alphabet to a power of two.
-/

namespace Erdos713.Moore.Trim

open Finset SimpleGraph Erdos713.Geom

variable {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

/-- Precisely the hypotheses of the relative frame extractor. -/
structure FrameReady (k a q : ℕ) : Prop where
  q_pos : 0 < q
  n_pos : 0 < Fintype.card I
  large : 1000*q ≤ k
  window : 100*q*a ≤ k
  scale : 100*q*Nat.dist (k^2) (Fintype.card I) ≤ Fintype.card I
  cap : ∀ x, G.degree x ≤ 2*k
  degree_bad : 1000*(degreeBad G k a).card ≤ Fintype.card I
  misses : 100000*q*missTotal G ≤ Fintype.card I ^ 2
  repeats : 100000*q*repeatMass G ≤ Fintype.card I ^ 2

theorem FrameReady.frame {k a q : ℕ} (h : FrameReady G k a q) :
    ∃ F : Frame G, ExactAxes G F ∧ DenseAt G F k q :=
  extract_frame_relative G k a q h.q_pos h.n_pos h.large h.window h.scale h.cap h.degree_bad
    h.misses h.repeats

private theorem ready_of_near {k t q : ℕ} (hscale : Scale (Fintype.card I) k)
    (ht : 1000 ≤ t) (hq : 0 < q) (hqt : 100000*q ≤ t) (h8 : t^8 ≤ k)
    (hcap : ∀ x, G.degree x ≤ 2*k) (h : Near G k (t^8)) : FrameReady G k (k/t) q := by
  let n := Fintype.card I
  have ht0 : 0 < t := by omega
  have ht8 : t ≤ t^8 := Nat.le_self_pow (by decide) t
  have htk := ht8.trans h8
  have hd := h.defects G (by omega) h8 hscale.square hscale.round
  have hV : t^8 * variance G k ≤ 6*n^2 :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans hd
  have hJ : t^8 * missTotal G ≤ 6*n^2 :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans hd
  have hB : t^8 * (degreeBad G k (k/t)).card ≤ 12*t^2*n := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hscale.pos
    have hb := degreeBad_charge G ht0 hscale.upper
    change _ * n ≤ _ at hb
    nlinarith only [Nat.mul_le_mul_left (t^8) hb, Nat.mul_le_mul_left (2*t^2) hV]
  have hdist : Nat.dist (k^2) n ≤ 2*k := by
    rw [Nat.dist_eq_sub_of_le hscale.square]; have hh : n ≤ k^2 + 2*k := hscale.round; omega
  have ht2 : 12000 ≤ t^2 := (by decide : 12000 ≤ 1000^2).trans (Nat.pow_le_pow_left ht 2)
  refine ⟨hq, hscale.pos, by omega, ?_, ?_, hcap, ?_, ?_, ?_⟩
  · calc
      100*q*(k/t) ≤ t*(k/t) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ k := by simpa only [mul_comm] using Nat.div_mul_le_self k t
  · nlinarith only [Nat.mul_le_mul_left (100*q) hdist, hscale.square,
      Nat.mul_le_mul_right k (show 200*q ≤ k by omega)]
  · apply shrink (C := 12*t^2) (by positivity) _ hB
    calc
      _ = 12000*t^2 := by ring
      _ ≤ t^2*t^2 := Nat.mul_le_mul_right _ ht2
      _ = t^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right ht0 (by decide)
  · apply shrink (by decide : 0 < 6) _ hJ
    calc
      6*(100000*q) ≤ t*t := Nat.mul_le_mul (by omega) hqt
      _ = t^2 := (sq t).symm
      _ ≤ _ := Nat.pow_le_pow_right ht0 (by decide)
  · exact (Nat.mul_le_mul_right _ (hqt.trans ht8)).trans h.repeats

/-- The final private graph `Q'`. -/
abbrev privateGraph (k t : ℕ) := core (capped G k) k t

/-- All local auxiliary facts refer to `T`, whereas frame extraction takes place in `H`. -/
structure Prepared (T : SimpleGraph I) [DecidableRel T.Adj] (H : SimpleGraph I)
    [DecidableRel H.Adj] (k t q : ℕ) : Prop where
  trim_le : T ≤ G
  core_le : H ≤ T
  trim_cap : ∀ x, T.degree x ≤ 2*k
  good : ∀ {x y}, H.Adj x y → LocalGood T k t x
  trim_near : Near T k (t^12)
  core_near : Near H k (t^8)
  dart_loss : t^8 * (Fintype.card G.Dart - Fintype.card H.Dart) ≤ Fintype.card I*k
  repeats_le : repeatMass H ≤ repeatMass G
  ready : FrameReady H k (k/t) q

/-- Quantitative two-pass preparation, with a tunable inverse local tolerance `t`.
Dart and repeat budgets of relative size `t⁻¹⁴` suffice, uniformly in the graph. -/
theorem prepare {k t q : ℕ} (hscale : Scale (Fintype.card I) k) (ht : 1000 ≤ t) (hq : 0 < q)
    (hqt : 100000*q ≤ t) (hk : t^14 ≤ k) (h : Near G k (t^14)) :
    Prepared G (capped G k) (privateGraph G k t) k t q := by
  let T := capped G k
  let H := privateGraph G k t
  have ht0 : 0 < t := by omega
  have h1000 : 1000 ≤ t^2 := ht.trans (Nat.le_self_pow (by decide) t)
  have h1 : 49*t^12 ≤ t^14 := calc
    _ ≤ t^2*t^12 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hcost : (224*t^2+48)*t^8 ≤ t^12 := calc
    _ ≤ (225*t^2)*t^8 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (t^2*t^2)*t^8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring
  have h2 : (224*t^2+1)*t^8 ≤ t^12 := (Nat.mul_le_mul_right _ (by omega)).trans hcost
  have htk : t ≤ k := (Nat.le_self_pow (by decide : 14 ≠ 0) t).trans hk
  have hT : Near T k (t^12) := capped_near G hscale hk h1 h
  have hH : Near H k (t^8) := core_near T hscale ht0
    ((Nat.pow_le_pow_right ht0 (by decide : 12 ≤ 14)).trans hk) h2 (capped_degree G k) hT
  have hHT : H ≤ T := core_le T k t
  have hTG : T ≤ G := capped_le G k
  have h12 : t^12 ≤ t^14 := Nat.pow_le_pow_right ht0 (by decide)
  have hl1 := (Nat.mul_le_mul_right _ h12).trans (capped_loss_bound G hscale hk h)
  have hl2 := core_loss_bound T hscale ht0 (h12.trans hk) (capped_degree G k) hT
  change t^12*(Fintype.card G.Dart - Fintype.card T.Dart) ≤ _ at hl1
  change t^12*(Fintype.card T.Dart - Fintype.card H.Dart) ≤ _ at hl2
  have hdiff : Fintype.card G.Dart - Fintype.card H.Dart ≤
      (Fintype.card G.Dart - Fintype.card T.Dart) + (Fintype.card T.Dart - Fintype.card H.Dart) := by omega
  have htot : t^8*(Fintype.card G.Dart - Fintype.card H.Dart) ≤ Fintype.card I*k := by
    apply shrink (by positivity) hcost
    nlinarith only [Nat.mul_le_mul_left (t^12) hdiff, hl1, hl2]
  exact ⟨hTG, hHT, capped_degree G k, good_of_adj T ht0 htk hscale.upper, hT, hH, htot,
    repeatMass_mono G (hHT.trans hTG), ready_of_near H hscale ht hq hqt
      ((Nat.pow_le_pow_right ht0 (by decide : 8 ≤ 14)).trans hk)
      (fun x => (degree_le_of_le hHT).trans (capped_degree G k x)) hH⟩

variable {G} {T : SimpleGraph I} [DecidableRel T.Adj] {H : SimpleGraph I} [DecidableRel H.Adj]
    {k t q : ℕ}

theorem Prepared.trim_maxDegree (P : Prepared G T H k t q) : T.maxDegree ≤ 2*k :=
  T.maxDegree_le_of_forall_degree_le _ P.trim_cap

theorem Prepared.supported (P : Prepared G T H k t q) {x : I} (hx : x ∈ H.support) :
    LocalGood T k t x := by obtain ⟨_,h⟩ := hx; exact P.good h

/-- In particular the six row labels are all good, regardless of which copy is returned.
No assertion about the yet-to-be-chosen auxiliary labels is needed. -/
theorem Prepared.copy_good (P : Prepared G T H k t q) (f : H0.Copy H) (a : Fin 7 ⊕ Fin 8) :
    LocalGood T k t (f a) := by
  obtain ⟨b,hb⟩ := (show ∀ i, ∃ j, H0.Adj i j by decide) a
  exact P.good (f.toHom.map_adj hb)

/-- For the budget of `Fan.diagram_of_good_subcopy`. -/
theorem LocalGood.aux_misses {x : I} (h : LocalGood T k t x) (ht : 1000 ≤ t) :
    (Moore.misses T x).card ≤ Fintype.card I / 1000 := h.misses.trans (Nat.div_le_div_left ht (by decide))

theorem LocalGood.aux_codeg {x : I} (h : LocalGood T k t x) (ht : 1000 ≤ t) (y : I) (hne : x ≠ y) :
    Moore.codeg T x y ≤ k/1000 := (h.codeg y hne).trans (Nat.div_le_div_left ht (by decide))

/-- The trough order need only approximate `2 * 4^j` to one percent. -/
def Valley (n j : ℕ) : Prop := 99*(2*4^j) ≤ 100*n ∧ 99*n ≤ 100*(2*4^j)

/-- The alphabet in the valley cannot be within a factor `10/9` of a power of two.
This separates the purely numerical gap from the Latin rigidity input. -/
theorem valley_gap {n j k K q : ℕ} (hv : Valley n j) (hs : Scale n k) (hk : 100 ≤ k)
    (hq : 100 ≤ q) (hK : q*Nat.dist K k ≤ k) (z : ℕ) :
    ¬ (9*K ≤ 10*2^z ∧ 9*2^z ≤ 10*K) := by
  let b := 2^j
  have hb : b^2 = 4^j := by dsimp [b]; rw [← pow_mul, mul_comm j 2, pow_mul]; rfl
  have hlo := hv.1; have hhi := hv.2
  rw [← hb] at hlo hhi
  have hd := (Nat.mul_le_mul_right (Nat.dist K k) hq).trans hK
  have h₁ : 99*k ≤ 100*K := by have := Nat.dist_tri_left K k; omega
  have h₂ : 100*K ≤ 101*k := by have := Nat.dist_tri_left' K k; omega
  have hbpos : 0 < b^2 := by dsimp [b]; positivity
  have hsep₁ : 10*b < 9*K := by
    by_contra! hc
    nlinarith only [Nat.pow_le_pow_left hc 2, Nat.pow_le_pow_left h₁ 2, hs.round,
      Nat.mul_le_mul_right k hk, hlo, hbpos]
  have hsep₂ : 10*K < 18*b := by
    by_contra! hc
    nlinarith only [Nat.pow_le_pow_left hc 2, Nat.pow_le_pow_left h₂ 2, hs.square, hhi, hbpos]
  rintro ⟨hleft,hright⟩
  rcases le_or_gt z j with hz | hz
  · have hpow : 2^z ≤ b := Nat.pow_le_pow_right (by decide) hz
    omega
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ z from hz)
    rw [pow_succ] at hpow; change b*2 ≤ _ at hpow; omega

/-- Optional Latin interface: if freeness forces the alphabet of a dense frame
near a power of two, that frame gives an ordinary `H0` copy in a valley. -/
theorem FrameReady.copy_of_power_rigidity {a j : ℕ} (R : FrameReady H k a q) (hq : 100 ≤ q)
    (hs : Scale (Fintype.card I) k) (hv : Valley (Fintype.card I) j)
    (rigid : ∀ F : Frame H, ExactAxes H F → DenseAt H F k q → H0.Free H →
      ∃ z : ℕ, 9*F.K ≤ 10*2^z ∧ 9*2^z ≤ 10*F.K) : Nonempty (H0.Copy H) := by
  by_contra hf
  obtain ⟨F,hex,hd⟩ := R.frame H
  obtain ⟨z,hz⟩ := rigid F hex hd hf
  exact valley_gap hv hs (by have := R.large; omega) hq hd.order z hz

end Erdos713.Moore.Trim
