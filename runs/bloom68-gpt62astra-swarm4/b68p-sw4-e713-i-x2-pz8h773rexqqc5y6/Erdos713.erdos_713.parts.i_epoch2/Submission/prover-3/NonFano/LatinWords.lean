import Submission.NonFano.LatinBase

/-! # Rounding short permutation words using partial matchings -/

noncomputable section

namespace NonFano.Latin

open Finset
open scoped Classical

variable {q : ℕ} {D : RoundData q}

/-- `act` extends a partial matching to a permutation for convenience. Only on `dom`
are its values required to lie in `P` and approximate left multiplication by `w`.
The last field bounds the number of lost inputs by `n` percent of `P`. -/
private structure Matching (D : RoundData q) (w : Perm q) (n : ℕ) where
  act : Equiv.Perm (Perm q)
  dom : Finset (Perm q)
  sub : dom ⊆ D.P
  maps : ∀ b ∈ dom, act b ∈ D.P
  close : ∀ b ∈ dom, pd (w * b) (act b) ≤ (n : ℝ) / 100
  size : 100 * D.P.card ≤ 100 * dom.card + n * D.P.card

/-- An injective map into `p` loses at most `p.card - t.card` inputs when its output
is required to lie in `t`. -/
private lemma restrict_count {α : Type*} [DecidableEq α] {s t p : Finset α}
    (f : α → α) (hf : Function.Injective f) (hs : ∀ b ∈ s, f b ∈ p) (ht : t ⊆ p) :
    s.card + t.card ≤ (s.filter fun b => f b ∈ t).card + p.card := by
  have hbad : (s.filter fun b => f b ∉ t).card ≤ (p \ t).card := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro b hb
    obtain ⟨hb, hbt⟩ := mem_filter.mp hb
    exact mem_sdiff.mpr ⟨hs b hb, hbt⟩
  have hsplit := card_filter_add_card_filter_not (s := s) (fun b => f b ∈ t)
  have hdiff := card_sdiff_add_card_eq_card ht
  omega

/-- On the dense domain for a letter, choose a nearby target. Two inputs with the
same target would be at distance at most `2 / 100`, contradicting separation. -/
private lemma letterMatching {u : Perm q} (hu : u ∈ D.A) : Nonempty (Matching D u 1) := by
  let s := D.P.filter fun b => ∃ a ∈ D.P, pd (u * b) a ≤ (1 : ℝ) / 100
  have hs : s ⊆ D.P := filter_subset _ _
  have hnear (b : s) : ∃ a ∈ D.P, pd (u * b.val) a ≤ (1 : ℝ) / 100 :=
    (mem_filter.mp b.property).2
  let f (b : s) := (hnear b).choose
  have hf (b : s) : f b ∈ D.P ∧ pd (u * b.val) (f b) ≤ (1 : ℝ) / 100 :=
    (hnear b).choose_spec
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra h
    have hsep := D.sep _ (hs x.property) _ (hs y.property) h
    have hy := (hf y).2
    rw [← hxy] at hy
    have htri := pd_triangle (u * x.val) (f x) (u * y.val)
    rw [pd_mul_left, pd_symm (f x) (u * y.val)] at htri
    linarith [(hf x).2]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (fun b : s => b.val) f
    Subtype.val_injective hinj
  have he' (b : Perm q) (hb : b ∈ s) : e b ∈ D.P ∧ pd (u * b) (e b) ≤ (1 : ℝ) / 100 := by
    rw [show e b = f ⟨b, hb⟩ from he ⟨b, hb⟩]
    exact hf ⟨b, hb⟩
  refine ⟨{ act := e, dom := s, sub := hs, maps := fun b hb => (he' b hb).1,
            close := fun b hb => by simpa only [Nat.cast_one] using (he' b hb).2, size := ?_ }⟩
  have hd : 99 * D.P.card ≤ 100 * s.card := D.dense u hu
  omega

/-- Reversing a matching costs neither inputs nor accuracy. -/
private def Matching.reverse {u : Perm q} {m : ℕ} (M : Matching D u m) : Matching D u⁻¹ m where
  act := M.act.symm
  dom := M.dom.image M.act
  sub := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    exact M.maps c hc
  maps := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    simpa only [Equiv.symm_apply_apply] using M.sub hc
  close := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    rw [Equiv.symm_apply_apply, ← pd_mul_left u (u⁻¹ * M.act c) c, mul_inv_cancel_left, pd_symm]
    exact M.close c hc
  size := by simpa only [card_image_of_injective _ M.act.injective] using M.size

/-- Compose on the part of the right domain whose image meets the left domain.
The losses in domain size add, as do the Hamming errors. -/
private def Matching.comp {u v : Perm q} {m n : ℕ} (U : Matching D u m) (V : Matching D v n) :
    Matching D (u * v) (m + n) where
  act := U.act * V.act
  dom := V.dom.filter fun b => V.act b ∈ U.dom
  sub := fun _ hb => V.sub (mem_filter.mp hb).1
  maps := fun _ hb => U.maps _ (mem_filter.mp hb).2
  close := by
    intro b hb
    obtain ⟨hv, hu⟩ := mem_filter.mp hb
    change pd ((u * v) * b) (U.act (V.act b)) ≤ _
    rw [mul_assoc, Nat.cast_add]
    have htri := pd_triangle (u * (v * b)) (u * V.act b) (U.act (V.act b))
    rw [pd_mul_left] at htri
    linarith [V.close b hv, U.close _ hu]
  size := by
    have h := restrict_count V.act V.act.injective V.maps U.sub
    rw [Nat.add_mul]
    have hU := U.size
    have hV := V.size
    omega

private lemma wordMatching {w : Perm q} (hw : w ∈ words D) : Nonempty (Matching D w 2) := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hw
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  obtain ⟨U⟩ := letterMatching ha
  obtain ⟨V⟩ := letterMatching hb
  exact ⟨U.comp V.reverse⟩

private lemma inter_count {α : Type*} [DecidableEq α] {s t p : Finset α}
    (hs : s ⊆ p) (ht : t ⊆ p) : s.card + t.card ≤ (s ∩ t).card + p.card := by
  rw [← card_inter_add_card_union s t]
  exact Nat.add_le_add_left (card_le_card (union_subset hs ht)) _

/-- Inputs and outputs both in `A`, so the matched pair yields a word in `A * A⁻¹`. -/
private def Matching.anchors {u : Perm q} {n : ℕ} (M : Matching D u n) : Finset (Perm q) :=
  (M.dom ∩ D.A).filter fun b => M.act b ∈ D.A

private lemma Matching.anchor_spec {u b : Perm q} {n : ℕ} (M : Matching D u n)
    (hb : b ∈ M.anchors) :
    M.act b ∈ D.A ∧ b ∈ D.A ∧ pd u (M.act b * b⁻¹) ≤ (n : ℝ) / 100 := by
  obtain ⟨hi, ha⟩ := mem_filter.mp hb
  obtain ⟨hd, hbA⟩ := mem_inter.mp hi
  refine ⟨ha, hbA, ?_⟩
  rw [← pd_mul_right b u (M.act b * b⁻¹), inv_mul_cancel_right]
  exact M.close b hd

/-- Imposing each endpoint condition loses at most `P.card - A.card` inputs.
Even at length four, at least 94 percent of `q` distinct inputs remain. -/
private lemma Matching.anchor_count {u : Perm q} {n : ℕ} (M : Matching D u n) (hn : n ≤ 4) :
    94 * q ≤ 100 * M.anchors.card := by
  have hi := inter_count M.sub D.sub
  have ho := restrict_count (s := M.dom ∩ D.A) M.act M.act.injective
    (fun b hb => M.maps b (mem_inter.mp hb).1) D.sub
  have hsize := M.size
  have hlen := Nat.mul_le_mul_right D.P.card hn
  have hA := D.large
  have hP := D.cardP
  unfold Matching.anchors
  omega

private lemma Matching.findWord {u : Perm q} {n : ℕ} (M : Matching D u n) (hq : 0 < q)
    (hn : n ≤ 4) : ∃ w ∈ words D, pd u w ≤ (n : ℝ) / 100 := by
  have hc := M.anchor_count hn
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < M.anchors.card by omega)
  obtain ⟨ha, hbA, e⟩ := M.anchor_spec hb
  exact ⟨_, mem_image.mpr ⟨(M.act b, b), mem_product.mpr ⟨ha, hbA⟩, rfl⟩, e⟩

/-- Compare two length-two words on a common input. Their two matched targets either
coincide or are separated in `P`; right invariance then gives the gap for the words. -/
private lemma matching_gap {u v : Perm q} (hq : 0 < q) (U : Matching D u 2) (V : Matching D v 2) :
    pd u v ≤ (4 : ℝ) / 100 ∨ (3 : ℝ) / 4 - 4 / 100 ≤ pd u v := by
  have hpos : 0 < (U.dom ∩ V.dom).card := by
    have hU := U.size
    have hV := V.size
    have hI := inter_count U.sub V.sub
    have hA := D.large
    have hP := card_le_card D.sub
    omega
  obtain ⟨b, hb⟩ := card_pos.mp hpos
  obtain ⟨hu, hv⟩ := mem_inter.mp hb
  have eu := U.close b hu
  have ev := V.close b hv
  by_cases h : U.act b = V.act b
  · left
    have ht := pd_triangle (u * b) (U.act b) (v * b)
    rw [pd_mul_right, h, pd_symm (V.act b) (v * b)] at ht
    rw [h] at eu
    linarith
  · right
    have hs := D.sep _ (U.maps b hu) _ (V.maps b hv) h
    have h₁ := pd_triangle (U.act b) (u * b) (V.act b)
    rw [pd_symm (U.act b) (u * b)] at h₁
    have h₂ := pd_triangle (u * b) (v * b) (V.act b)
    rw [pd_mul_right] at h₂
    linarith

/-- The short-word distance gap, rounding, embedding, and representation bounds. -/
theorem wordFacts {q : ℕ} (hq : 0 < q) (D : RoundData q) : WordFacts D := by
  refine { gap := ?_, round := ?_, embed := ?_, repr := ?_ }
  · intro u hu v hv
    obtain ⟨U⟩ := wordMatching hu
    obtain ⟨V⟩ := wordMatching hv
    rcases matching_gap hq U V with h | h
    · left; linarith
    · right; linarith
  · intro u hu v hv
    obtain ⟨U⟩ := wordMatching hu
    obtain ⟨V⟩ := wordMatching hv
    obtain ⟨w, hw, e⟩ := (U.comp V).findWord hq (by decide)
    exact ⟨w, hw, e.trans (by norm_num)⟩
  · intro u hu
    obtain ⟨U⟩ := letterMatching hu
    obtain ⟨w, hw, e⟩ := U.findWord hq (by decide)
    exact ⟨w, hw, e.trans (by norm_num)⟩
  · intro w hw
    obtain ⟨M⟩ := wordMatching hw
    have hc : M.anchors.card ≤ ((D.A ×ˢ D.A).filter fun ab =>
        pd w (ab.1 * ab.2⁻¹) ≤ (1 : ℝ) / 10).card := by
      apply card_le_card_of_injOn (fun b => (M.act b, b))
      · intro b hb
        obtain ⟨ha, hbA, e⟩ := M.anchor_spec hb
        exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hbA⟩, e.trans (by norm_num)⟩
      · intro b _ c _ h
        exact congrArg Prod.snd h
    have hm := M.anchor_count (by decide)
    omega

end NonFano.Latin
