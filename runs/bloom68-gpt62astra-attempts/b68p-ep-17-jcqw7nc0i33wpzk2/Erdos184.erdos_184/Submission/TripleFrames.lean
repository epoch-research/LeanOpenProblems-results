import Submission.TripleFramesLocal

/-!
# Framing all exterior triples (§3)

Concatenating the labels of a partition adds the multiset of fixed edges and the
actual loads, not copies of a load bound. We use the same fiberwise accounting first
for the batches of one class, then for the classes of the region.
-/

namespace EG184
namespace TripleData

/-- A list certificate before the (zero) paid component is attached. -/
private def Certified (g : Region) (E : Multiset Edge) (n : ℕ) (q : ℕ → ℕ) : Prop :=
  ∃ fs : List Frame, fs.length ≤ n ∧ (fs.map Frame.fixedEdges).sum = E ∧
    (∀ f ∈ fs, LocalFrame g f) ∧ ∀ w, (fs.map (Frame.load · w)).sum = q w

private theorem certified_sum {g : Region} {ι : Type*} (I : Finset ι) (E : ι → Multiset Edge)
    (n : ι → ℕ) (q : ι → ℕ → ℕ) (h : ∀ i ∈ I, Certified g (E i) (n i) (q i)) :
    Certified g (∑ i ∈ I, E i) (∑ i ∈ I, n i) (fun w => ∑ i ∈ I, q i w) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨A, hA, eA, lA, qA⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨B, hB, eB, lB, qB⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    refine ⟨A ++ B, ?_, ?_, ?_, ?_⟩
    · simpa only [List.length_append] using Nat.add_le_add hA hB
    · rw [List.map_append, List.sum_append, eA, eB]
    · intro f hf; exact (List.mem_append.mp hf).elim (lA f) (lB f)
    · intro w; rw [List.map_append, List.sum_append, qA, qB]

private abbrev Framed (g : Region) (S : Finset Trip) (n : ℕ) :=
  Certified g (∑ t ∈ S, t.edges) n (fun w => ∑ t ∈ S, endCharge w t)

private theorem framed_fiberwise {g : Region} {ι : Type*} [DecidableEq ι] (S : Finset Trip)
    (I : Finset ι) (tag : Trip → ι) (hm : ∀ t ∈ S, tag t ∈ I) (n : ι → ℕ)
    (hf : ∀ i ∈ I, Framed g (S.filter fun t => tag t = i) (n i)) :
    Framed g S (∑ i ∈ I, n i) := by
  have h := certified_sum I (fun i => ∑ t ∈ S with tag t = i, t.edges) n
    (fun i w => ∑ t ∈ S with tag t = i, endCharge w t) hf
  simpa only [Finset.sum_fiberwise_of_maps_to hm] using h

variable {g : Region} (P : TripleData g)

private theorem framed_class {U : Finset ℕ} (hu : U ∈ g.us) : Framed g (P.classTr U) (5*U.card) := by
  obtain ⟨c, hc, hcap, hdis⟩ := P.class_batches hu
  let S := P.classTr U
  have H := framed_fiberwise (g := g) S (S.image c) c (fun _ => Finset.mem_image_of_mem c) (fun _ => 1) (by
    intro z hz
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hz
    obtain ⟨f, hlocal, hfixed, hload⟩ := P.frame_of_batch hu (S.filter fun r => c r = z)
      (Finset.filter_subset ..) ⟨t, Finset.mem_filter.mpr ⟨ht,he⟩⟩ (hcap z) (by
        intro a ha b hb hne
        obtain ⟨has,ea⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbs,eb⟩ := Finset.mem_filter.mp hb
        exact hdis a has b hbs hne (ea.trans eb.symm))
    exact ⟨[f], by simp, by simpa using hfixed, by simpa using hlocal, by simpa using hload⟩)
  obtain ⟨fs, hn, hrest⟩ := H
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hn
  exact ⟨fs, hn.trans hc, hrest⟩

/-- Stronger accounting form: nothing is paid, and every end is accounted for once
at its actual port, even across different labels and classes. -/
theorem framing_exact : ∃ B : Framing (∑ t ∈ P.tr, t.edges), B.paid = 0 ∧ B.price ≤ 5*g.s ∧
    (∀ f ∈ B.fs, LocalFrame g f) ∧
    ∀ w, B.load w = (P.tr.filter fun t => w = t.x ∨ w = t.y).card := by
  obtain ⟨fs, hn, he, hl, hq⟩ := framed_fiberwise P.tr g.us (fun t => g.part t.x)
    (fun _ ht => (P.frame_part ht).1) (fun U => 5*U.card) (fun _ hu => P.framed_class hu)
  let B : Framing (∑ t ∈ P.tr, t.edges) := ⟨fs, 0, 0, cost_nil, by simpa using he⟩
  refine ⟨B, rfl, ?_, hl, ?_⟩
  · have hsum : (g.us.biUnion id).card = ∑ U ∈ g.us, U.card := Finset.card_biUnion g.cls.pairwiseDisjoint
    rw [← Finset.mul_sum, ← hsum, g.cls.cover] at hn
    simpa only [B, Framing.price, Nat.zero_add] using
      hn.trans (Nat.mul_le_mul_left 5 (Finset.card_le_card Finset.sdiff_subset))
  · intro w
    change (fs.map (Frame.load · w)).sum = _
    rw [hq]; simp only [endCharge, Finset.sum_boole, Nat.cast_id]

end TripleData

/-- Exterior triple frames: absolute price bound, with the single global end budget `D`. -/
theorem triple_frames (g : Region) (P : TripleData g) :
    ∃ B : Framing (∑ t ∈ P.tr, t.edges), B.price ≤ 20*g.s ∧ B.OK g g.D := by
  obtain ⟨B, _, hp, hl, he⟩ := P.framing_exact
  refine ⟨B, by omega, hl, ?_⟩
  intro w _; rw [he]; exact P.load w

end EG184
