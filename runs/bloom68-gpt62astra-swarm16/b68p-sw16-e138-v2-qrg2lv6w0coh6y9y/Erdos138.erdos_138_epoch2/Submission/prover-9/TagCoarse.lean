import Submission.TagMass
import Submission.TagFineDefs

/-!
# Dispersion by the coarse tag alone on positions with low tag multiplicity

The catalogue is for the complete tag word, not for the true integer trajectories.
We need only a union bound on large occurrence layers of words in this catalogue.
-/

namespace Erdos138.TagFine
open Finset Erdos138.Tag
universe u

private noncomputable def encode (T : Type u) [Fintype T] : T ↪ ℕ :=
  (Fintype.equivFin T).toEmbedding.trans Fin.valEmbedding

private noncomputable def decode (T : Type u) [Fintype T] [Nonempty T] (i : ℕ) : T :=
  if h : i < Fintype.card T then (Fintype.equivFin T).symm ⟨i,h⟩ else Classical.arbitrary T

@[simp] private lemma decode_encode {T : Type u} [Fintype T] [Nonempty T] (t : T) :
    decode T (encode T t) = t := by simp [decode, encode]

private noncomputable def setTest {T : Type u} [Fintype T] [Nonempty T]
    (S : Finset T) (z : Bool) : Test T := ⟨S.map (encode T), decode T, fun _ => z⟩

private lemma two_setTest {T : Type u} [Fintype T] [Nonempty T] (S : Finset T) (z : Bool) :
    (setTest S z).two := by
  classical
  intro a
  apply (le_trans · (by decide : 1 ≤ 2))
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, hia⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hja⟩ := Finset.mem_filter.mp hj
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hj
  change decode T (encode T _) = a at hia hja
  simpa using congrArg (encode T) ((decode_encode _).symm.trans (hia.trans (hja.symm.trans (decode_encode _))))

@[simp] private lemma matches_setTest {T : Type u} [Fintype T] [Nonempty T]
    (S : Finset T) (z : Bool) (b : T → Bool) :
    (setTest S z).matches b = bitCard b S z := by
  classical
  change ((S.map (encode T)).filter fun i => b (decode T i) = z).card = _
  rw [filter_map, card_map]
  simp only [Function.comp_def, decode_encode, bitCard]

private lemma exists_set_guard {T : Type u} [Fintype T] [Nonempty T]
    (hJ : JointTable.{u,u,0}) (sets : Finset (Finset T)) (r : ℕ)
    (hr : ∀ S ∈ sets, r ≤ S.card)
    (hbudget : (sets.card:ℝ) * 2 * Real.exp (-(r:ℝ)/16) < 1) :
    ∃ b : T → Bool, ∀ S ∈ sets, ∀ z : Bool, S.card ≤ 16 * bitCard b S z := by
  classical
  let ss := sets ×ˢ (univ : Finset Bool)
  let tls := fun p : Finset T × Bool => setTest p.1 p.2
  let tg := fun _ : Unit => setTest (∅:Finset T) false
  have hs : ∀ h ∈ ss, (tls h).two := fun h _ => two_setTest h.1 h.2
  have hloc : (∑ p ∈ ss, Real.exp (-((tls p).s.card:ℝ)/(8*(2:ℝ)))) < 1 := by
    apply lt_of_le_of_lt _ hbudget
    calc _ ≤ ((ss.card:ℝ))*Real.exp (-(r:ℝ)/16) := by
           rw [← nsmul_eq_mul]
           apply Finset.sum_le_card_nsmul
           intro p hp
           have h := hr p.1 (Finset.mem_product.mp hp).1
           apply Real.exp_monotone
           simp only [tls, setTest, Finset.card_map]
           have h' : (r:ℝ) ≤ (p.1.card:ℝ) := by exact_mod_cast h
           linarith
         _ = _ := by simp [ss]
  obtain ⟨b, hb, -⟩ := hJ 2 (by decide) tls tg ss ∅ 0 hs (by simp) (by simpa using hloc)
  refine ⟨b, fun S hS z => ?_⟩
  have h := hb (S,z) (Finset.mem_product.mpr ⟨hS,mem_univ z⟩)
  change ((S.map (encode T)).card:ℝ)/(8*(2:ℝ)) ≤ ((setTest S z).matches b:ℝ) at h
  rw [card_map, matches_setTest] at h
  exact_mod_cast (show (S.card:ℝ) ≤ 16 * (bitCard b S z:ℝ) by linarith)

private noncomputable def extendWord {T : Type*} [Nonempty T] {k : ℕ} (w : Fin k → T)
    (i : ℕ) : T := if h : i < k then w ⟨i,h⟩ else Classical.arbitrary T

private lemma layer_eq_extend {T : Type*} [DecidableEq T] [Nonempty T] {k : ℕ} (w : ℕ → T)
    (j : ℕ) : layer k (extendWord (fun i : Fin k => w i)) j = layer k w j := by
  classical
  have h : ∀ i ∈ range k, extendWord (fun i : Fin k => w i) i = w i := by
    intro i hi
    simp [extendWord, Finset.mem_range.mp hi]
  simp only [layer, wordSupport, occ]
  rw [Finset.image_congr h]
  apply Finset.filter_congr
  intro _ _
  rw [Finset.filter_congr (fun i hi => by rw [h i hi])]

/-- Coarse guard used before the two quadratic lookups. `s` is the minimum fibre length for
modular repair, `r` is a card cutoff for tag layers. All multiplicity predicates are on the
original word with its full prefix. -/
theorem exists_coarse_guard {T : Type u} [Fintype T] [Nonempty T]
    (hJ : JointTable.{u,u,0}) (k s r : ℕ) (cat : Finset (Fin k → T))
    (hcut : s*r ≤ k/8) (hbudget : (cat.card:ℝ)*s*2*Real.exp (-(r:ℝ)/16) < 1) :
    ∃ b : T → Bool, ∀ w : ℕ → T, (fun i : Fin k => w i.val) ∈ cat →
      k ≤ 4 * ((range k).filter fun i => (fiber k w (w i)).card < s).card →
      ∀ z : Bool, k ≤ 128 * bitcount k (fun i => b (w i)) z := by
  classical
  let raw := (cat ×ˢ range s).image fun p => layer k (extendWord p.1) p.2
  let sets := raw.filter fun S => r ≤ S.card
  have hcard : sets.card ≤ cat.card*s := calc
    sets.card ≤ raw.card := Finset.card_filter_le ..
    _ ≤ _ := (Finset.card_image_le).trans (by simp)
  have hbud' : (sets.card:ℝ) * 2 * Real.exp (-(r:ℝ)/16) < 1 := by
    apply lt_of_le_of_lt _ hbudget
    have hh : (sets.card:ℝ) ≤ (cat.card:ℝ)*s := by exact_mod_cast hcard
    gcongr
  obtain ⟨b, hb⟩ := exists_set_guard hJ sets r (fun S hS => (mem_filter.mp hS).2) hbud'
  refine ⟨b, fun w hw hm z => ?_⟩
  have hbal : ∀ j < s, r ≤ (layer k w j).card → (layer k w j).card ≤ 16*bitCard b (layer k w j) z := by
    intro j hj hr
    apply hb _ (mem_filter.mpr ⟨?_,hr⟩) z
    exact mem_image.mpr ⟨(_,j), mem_product.mpr ⟨hw,mem_range.mpr hj⟩, layer_eq_extend w j⟩
  have hh := labelMass_le_of_layers (U:=shortLabels k s w) (filter_subset ..)
    (fun v hv => (mem_filter.mp hv).2) hbal
  rw [labelMass_shortLabels] at hh
  have hh' : ((range k).filter fun i => (fiber k w (w i)).card < s).card ≤
      ((range k).filter fun i => occ k w (w i) ≤ s).card :=
    Finset.card_le_card (fun i hi => by
      obtain ⟨hi,hsz⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, Nat.le_of_lt hsz⟩)
  change k ≤ 128 * bitCount k w b z
  omega

end Erdos138.TagFine
