import Submission.WallStrands
import Mathlib
noncomputable section
namespace QuadStrands
open WallStrands Finset
attribute [local instance low] Classical.propDecidable
def disc (A B C : ℝ → ℝ) (t : ℝ) : ℝ := B t ^ 2 - 4 * A t * C t
def ZeroOrCuts (I : Set ℝ) (K : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ I, f t = 0) ∨ ∃ S : Finset ℝ, S.card ≤ K ∧ ∀ t ∈ I, f t = 0 → t ∈ S
def IsRootAt (A B C : ℝ → ℝ) (t z : ℝ) : Prop :=
  ¬ (A t = 0 ∧ B t = 0 ∧ C t = 0) ∧ A t * z ^ 2 + B t * z + C t = 0
structure Branch (c : Chart) where
  J : Set ℝ
  h : ℝ → ℝ
  subset : J ⊆ c.I
  nonempty : J.Nonempty
  ordConnected : J.OrdConnected
  continuousOn : ContinuousOn h J
def Branch.Covers {c : Chart} (b : Branch c) (t z : ℝ) : Prop := t ∈ b.J ∧ b.h t = z
structure Family (c : Chart) (A B C : ℝ → ℝ) where
  branches : Finset (Branch c)
  covers_iff : ∀ t z, (∃ b ∈ branches, b.Covers t z) ↔ t ∈ c.I ∧ IsRootAt A B C t z
  eq_of_covers : ∀ b ∈ branches, ∀ d ∈ branches, ∀ t z, b.Covers t z → d.Covers t z → b = d
  domain_eq_or_disjoint : ∀ b ∈ branches, ∀ d ∈ branches, b.J = d.J ∨ Disjoint b.J d.J
  active_card_le : ∀ t : ℝ, (branches.filter (fun b => t ∈ b.J)).card ≤ 2
private def Resolved (I : Set ℝ) (S : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ I, f t = 0) ∨ ∀ t ∈ I, f t = 0 → t ∈ S
private theorem resolve_cuts {I : Set ℝ} {K : ℕ} {f : ℝ → ℝ} (hf : ZeroOrCuts I K f) :
    ∃ S : Finset ℝ, S.card ≤ K ∧ Resolved I S f := by
  rcases hf with h | ⟨S, hc, h⟩
  · exact ⟨∅, by simp, Or.inl h⟩
  · exact ⟨S, hc, Or.inr h⟩
private theorem Resolved.mono {I : Set ℝ} {R S : Finset ℝ} {f : ℝ → ℝ} (h : Resolved I R f)
    (hrs : R ⊆ S) : Resolved I S f := h.imp_right fun h t ht e => hrs (h t ht e)
private theorem joint_cuts {I : Set ℝ} {K : ℕ} {f g : ℝ → ℝ}
    (hf : ZeroOrCuts I K f) (hg : ZeroOrCuts I K g) :
    ∃ S : Finset ℝ, S.card ≤ 2*K ∧ Resolved I S f ∧ Resolved I S g := by
  obtain ⟨R, hR, hr⟩ := resolve_cuts hf
  obtain ⟨T, hT, ht⟩ := resolve_cuts hg
  exact ⟨R ∪ T, (card_union_le ..).trans (by omega), hr.mono subset_union_left,
    ht.mono subset_union_right⟩
private abbrev PieceIndex (S : Finset ℝ) := ↥S ⊕ Fin (S.card + 1)
private def piece (I : Set ℝ) (S : Finset ℝ) : PieceIndex S → Set ℝ
  | .inl s => I ∩ {(s : ℝ)}
  | .inr j => I ∩ gap S j
private theorem piece_subset (I : Set ℝ) (S : Finset ℝ) (i : PieceIndex S) : piece I S i ⊆ I := by
  cases i <;> exact Set.inter_subset_left
private theorem piece_ordConnected (c : Chart) (S : Finset ℝ) (i : PieceIndex S) :
    (piece c.I S i).OrdConnected := by
  cases i with
  | inl s => exact c.ordConnected.inter Set.ordConnected_singleton
  | inr j => exact c.ordConnected.inter (gap_ordConnected S j)
private def owner (S : Finset ℝ) (t : ℝ) : PieceIndex S :=
  if ht : t ∈ S then .inl ⟨t, ht⟩ else .inr (gapIndex S t)
private theorem mem_owner {I : Set ℝ} (S : Finset ℝ) {t : ℝ} (ht : t ∈ I) :
    t ∈ piece I S (owner S t) := by
  unfold owner
  split
  · exact ⟨ht, rfl⟩
  · exact ⟨ht, mem_gapIndex (by assumption)⟩
private theorem owner_eq {I : Set ℝ} {S : Finset ℝ} {i : PieceIndex S} {t : ℝ}
    (ht : t ∈ piece I S i) : owner S t = i := by
  rcases i with s | j
  · obtain ⟨_, he : t = s.val⟩ := ht
    subst t
    simp [owner, s.property]
  · obtain ⟨_, hn, he⟩ := ht
    simp only [owner, dif_neg hn, Sum.inr.injEq]
    exact Fin.ext he
private theorem zero_or_nowhere {I : Set ℝ} {S : Finset ℝ} {f : ℝ → ℝ} (hf : Resolved I S f)
    (i : PieceIndex S) :
    (∀ t ∈ piece I S i, f t = 0) ∨ ∀ t ∈ piece I S i, f t ≠ 0 := by
  rcases i with s | j
  · by_cases he : f s = 0
    · exact Or.inl fun t ht => (congrArg f (Set.mem_singleton_iff.mp ht.2)).trans he
    · exact Or.inr fun t ht h => he ((congrArg f (Set.mem_singleton_iff.mp ht.2)).symm.trans h)
  · rcases hf with h | h
    · exact Or.inl fun t ht => h t ht.1
    · exact Or.inr fun t ht he => ht.2.1 (h t ht.1 he)
private theorem disc_continuousOn {I : Set ℝ} {A B C : ℝ → ℝ}
    (hA : ContinuousOn A I) (hB : ContinuousOn B I) (hC : ContinuousOn C I) :
    ContinuousOn (disc A B C) I :=
  (hB.pow 2).sub ((continuousOn_const.mul hA).mul hC)
private theorem disc_sign {I : Set ℝ} {S : Finset ℝ} {f : ℝ → ℝ} (hf : Resolved I S f)
    (i : PieceIndex S) (hc : (piece I S i).OrdConnected) (hcont : ContinuousOn f (piece I S i)) :
    (∀ t ∈ piece I S i, f t = 0) ∨ (∀ t ∈ piece I S i, 0 < f t) ∨
      (∀ t ∈ piece I S i, f t < 0) := by
  rcases zero_or_nowhere hf i with h | h
  · exact Or.inl h
  · exact Or.inr (hc.isPreconnected.mapsTo_Ioi_or_Iio hcont h)
private structure Packet (c : Chart) (A B C : ℝ → ℝ) (J : Set ℝ) where
  labels : Finset (Branch c)
  card_le : labels.card ≤ 2
  domain : ∀ b ∈ labels, b.J = J
  roots_iff : ∀ t ∈ J, ∀ z, IsRootAt A B C t z ↔ ∃ b ∈ labels, b.h t = z
  inj : ∀ b ∈ labels, ∀ d ∈ labels, ∀ t ∈ J, b.h t = d.h t → b = d
private def Packet.empty {c : Chart} {A B C : ℝ → ℝ} {J : Set ℝ}
    (hn : ∀ t ∈ J, ∀ z, ¬IsRootAt A B C t z) : Packet c A B C J where
  labels := ∅
  card_le := by simp
  domain := by simp
  roots_iff := by simpa using hn
  inj := by simp
private def Packet.single {c : Chart} {A B C : ℝ → ℝ} {J : Set ℝ}
    (u : Branch c) (hu : u.J = J) (h : ∀ t ∈ J, ∀ z, IsRootAt A B C t z ↔ u.h t = z) :
    Packet c A B C J where
  labels := {u}
  card_le := by simp
  domain := by simpa using hu
  roots_iff := by simpa using h
  inj := by simp
private def Packet.pair {c : Chart} {A B C : ℝ → ℝ} {J : Set ℝ}
    (u v : Branch c) (hu : u.J = J) (hv : v.J = J) (hne : ∀ t ∈ J, u.h t ≠ v.h t)
    (h : ∀ t ∈ J, ∀ z, IsRootAt A B C t z ↔ u.h t = z ∨ v.h t = z) : Packet c A B C J where
  labels := {u,v}
  card_le := card_le_two
  domain := by simp [hu, hv]
  roots_iff := by simpa [exists_mem_insert] using h
  inj := by
    intro b hb d hd t ht he
    simp only [mem_insert, mem_singleton] at hb hd
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
    · rfl
    · exact (hne t ht he).elim
    · exact (hne t ht he.symm).elim
    · rfl
private theorem exists_packet {c : Chart} {A B C : ℝ → ℝ} {J : Set ℝ}
    (hsub : J ⊆ c.I) (hJ : J.OrdConnected)
    (hA : ContinuousOn A J) (hB : ContinuousOn B J) (hC : ContinuousOn C J)
    (hAz : (∀ t ∈ J, A t = 0) ∨ ∀ t ∈ J, A t ≠ 0)
    (hD : (∀ t ∈ J, disc A B C t = 0) ∨ (∀ t ∈ J, 0 < disc A B C t) ∨
      (∀ t ∈ J, disc A B C t < 0)) : Nonempty (Packet c A B C J) := by
  by_cases hne : J.Nonempty
  swap
  · exact ⟨.empty (fun t ht => (hne ⟨t, ht⟩).elim)⟩
  let graph (r : ℝ → ℝ) (hr : ContinuousOn r J) : Branch c := ⟨J, r, hsub, hne, hJ, hr⟩
  have h2A : ContinuousOn (fun t => 2 * A t) J := continuousOn_const.mul hA
  rcases hD with hz | hp | hn
  · rcases hAz with ha | ha
    · 
      refine ⟨.empty (fun t ht z hr => ?_)⟩
      have hb : B t = 0 := by simpa [disc, ha t ht] using hz t ht
      exact hr.1 ⟨ha t ht, hb, by simpa [ha t ht, hb] using hr.2⟩
    · 
      have hd (t : ℝ) (ht : t ∈ J) : 2 * A t ≠ 0 := mul_ne_zero two_ne_zero (ha t ht)
      let u := graph (fun t => -B t / (2 * A t)) (hB.neg.div h2A hd)
      refine ⟨.single u rfl (fun t ht z => ?_)⟩
      simpa only [IsRootAt, ha t ht, false_and, not_false_eq_true, true_and, sq, u, graph] using
        (quadratic_eq_zero_iff_of_discrim_eq_zero (ha t ht) (hz t ht) z).trans eq_comm
  · rcases hAz with ha | ha
    · 
      have hb (t : ℝ) (ht : t ∈ J) : B t ≠ 0 := by
        intro he
        simpa [disc, ha t ht, he] using hp t ht
      let u := graph (fun t => -C t / B t) (hC.neg.div hB hb)
      refine ⟨.single u rfl (fun t ht z => ?_)⟩
      change IsRootAt A B C t z ↔ -C t / B t = z
      simp only [IsRootAt, ha t ht, hb t ht, false_and, and_false, not_false_eq_true, true_and,
        zero_mul, zero_add, div_eq_iff (hb t ht), mul_comm z (B t)]
      constructor <;> intro he <;> linarith
    · 
      have hd (t : ℝ) (ht : t ∈ J) : 2 * A t ≠ 0 := mul_ne_zero two_ne_zero (ha t ht)
      have hs := (disc_continuousOn hA hB hC).sqrt
      let u := graph (fun t => (-B t + Real.sqrt (disc A B C t)) / (2 * A t))
        ((hB.neg.add hs).div h2A hd)
      let v := graph (fun t => (-B t - Real.sqrt (disc A B C t)) / (2 * A t))
        ((hB.neg.sub hs).div h2A hd)
      refine ⟨.pair u v rfl rfl (fun t ht he => ?_) (fun t ht z => ?_)⟩
      · have e := (div_left_inj' (hd t ht)).mp he
        change -B t + Real.sqrt (disc A B C t) = -B t - Real.sqrt (disc A B C t) at e
        linarith [Real.sqrt_pos.2 (hp t ht)]
      · have e : discrim (A t) (B t) (C t) = Real.sqrt (disc A B C t) * Real.sqrt (disc A B C t) :=
          (Real.mul_self_sqrt (hp t ht).le).symm
        simpa only [IsRootAt, ha t ht, false_and, not_false_eq_true, true_and, sq, u, v, graph] using
          (quadratic_eq_zero_iff (ha t ht) e z).trans (or_congr eq_comm eq_comm)
  · 
    refine ⟨.empty (fun t ht z hr => ?_)⟩
    have e := discrim_eq_sq_of_quadratic_eq_zero (by simpa only [sq] using hr.2)
    exact (hn t ht).not_ge ((sq_nonneg _).trans_eq e.symm)
theorem exists_family_of_two_cuts (c : Chart) (A B C : ℝ → ℝ) {K : ℕ}
    (hA : ContinuousOn A c.I) (hB : ContinuousOn B c.I) (hC : ContinuousOn C c.I)
    (hAc : ZeroOrCuts c.I K A) (hDc : ZeroOrCuts c.I K (disc A B C)) :
    ∃ F : Family c A B C, F.branches.card ≤ 8*K + 2 := by
  obtain ⟨S, hS, hsa, hsd⟩ := joint_cuts hAc hDc
  have hp (i : PieceIndex S) : Nonempty (Packet c A B C (piece c.I S i)) := by
    have hs := piece_subset c.I S i
    have hc := piece_ordConnected c S i
    exact exists_packet hs hc (hA.mono hs) (hB.mono hs) (hC.mono hs) (zero_or_nowhere hsa i)
      (disc_sign hsd i hc ((disc_continuousOn hA hB hC).mono hs))
  let P (i : PieceIndex S) := (hp i).some
  let L : Finset (Branch c) := univ.biUnion fun i => (P i).labels
  have memL {b : Branch c} : b ∈ L ↔ ∃ i, b ∈ (P i).labels := by simp [L]
  have active {b : Branch c} {t : ℝ} (hb : b ∈ L) (ht : t ∈ b.J) :
      b ∈ (P (owner S t)).labels ∧ b.J = piece c.I S (owner S t) := by
    obtain ⟨i, hi⟩ := memL.mp hb
    have he := (P i).domain b hi
    rw [owner_eq (show t ∈ piece c.I S i from he ▸ ht)]
    exact ⟨hi, he⟩
  refine ⟨⟨L, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t z
    constructor
    · rintro ⟨b, hb, ht, he⟩
      have hI := b.subset ht
      exact ⟨hI, ((P _).roots_iff t (mem_owner S hI) z).mpr ⟨b, (active hb ht).1, he⟩⟩
    · rintro ⟨ht, hroot⟩
      obtain ⟨b, hb, he⟩ := ((P _).roots_iff t (mem_owner S ht) z).mp hroot
      refine ⟨b, memL.mpr ⟨_, hb⟩, ?_, he⟩
      rw [(P _).domain _ hb]
      exact mem_owner S ht
  · intro b hb d hd t z h₁ h₂
    exact (P _).inj b (active hb h₁.1).1 d (active hd h₂.1).1 t (mem_owner S (b.subset h₁.1))
      (h₁.2.trans h₂.2.symm)
  · intro b hb d hd
    by_cases he : b.J = d.J
    · exact Or.inl he
    · exact Or.inr (Set.disjoint_left.mpr fun _ ht hu => he ((active hb ht).2.trans (active hd hu).2.symm))
  · intro t
    apply le_trans (card_le_card ?_) (P (owner S t)).card_le
    intro b hb
    obtain ⟨hbL, ht⟩ := mem_filter.mp hb
    exact (active hbL ht).1
  · calc
      L.card ≤ (univ : Finset (PieceIndex S)).card * 2 :=
        card_biUnion_le_card_mul _ _ _ (fun i _ => (P i).card_le)
      _ = (S.card + (S.card + 1)) * 2 := by simp [PieceIndex]
      _ ≤ 8*K + 2 := by omega
end QuadStrands
