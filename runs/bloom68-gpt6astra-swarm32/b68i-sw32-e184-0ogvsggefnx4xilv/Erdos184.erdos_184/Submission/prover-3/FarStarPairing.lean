import Submission.FinitePairing12
import Submission.OwnedBankScales

/-!
# Pairing whole far stars and bounding lifetime label frequencies

Every outgoing neighbor set is paired once, without regard to its neighbors'
individual ranks. A token consists of one center and one pair of distinct heads.
The counting lemmas apply to all tokens ever created, so remain valid after any
online removals. The graph-facing lemmas only use genuine original adjacency.
-/

universe u

namespace FarStarPairing

open FinitePairing12

variable {V : Type u} [DecidableEq V]
variable (N : V → Finset V)

/-- A pair index in one complete outgoing star. -/
abbrev Token := (v : V) × Fin ((N v).card / 2)

variable (P : ∀ v, Pairing (N v))

/-- The two upper endpoints of the original two-edge path. -/
def heads (e : Token N) : Finset V := (P e.1).pair2 e.2

/-- The three internal vertices of the eventual length-four spoke token. -/
def labels (e : Token N) : Finset V := insert e.1 (heads N P e)

@[simp] lemma mem_heads {e : Token N} {v : V} :
    v ∈ heads N P e ↔ v = (P e.1).ends e.2 0 ∨ v = (P e.1).ends e.2 1 := by
  exact (P e.1).mem_pair2

@[simp] lemma card_heads (e : Token N) : (heads N P e).card = 2 :=
  (P e.1).pair2_card e.2

lemma heads_subset (e : Token N) : heads N P e ⊆ N e.1 :=
  (P e.1).pair2_subset e.2

@[simp] lemma mem_labels {e : Token N} {v : V} :
    v ∈ labels N P e ↔ v = e.1 ∨ v ∈ heads N P e := by
  simp only [labels, Finset.mem_insert]

lemma labels_nonempty (e : Token N) : (labels N P e).Nonempty :=
  ⟨e.1, Finset.mem_insert_self _ _⟩

lemma card_labels_le (e : Token N) : (labels N P e).card ≤ 3 := by
  calc
    (labels N P e).card ≤ (heads N P e).card + 1 := Finset.card_insert_le _ _
    _ = 3 := by rw [card_heads]

/-- All pair tokens whose centers belong to `C`. -/
def tokensOn (C : Finset V) : Finset (Token N) :=
  C.sigma fun _v => Finset.univ

omit [DecidableEq V] in
@[simp] lemma mem_tokensOn {C : Finset V} {e : Token N} :
    e ∈ tokensOn N C ↔ e.1 ∈ C := by
  simp [tokensOn]

omit [DecidableEq V] in
lemma card_tokensOn (C : Finset V) :
    (tokensOn N C).card = ∑ v ∈ C, (N v).card / 2 := by
  simp [tokensOn, Finset.card_sigma]

/-- Number of tokens carrying a vertex as an upper endpoint. -/
def headCount (C : Finset V) (v : V) : ℕ :=
  ((tokensOn N C).filter fun e => v ∈ heads N P e).card

/-- Number of tokens having the given center. -/
def centerCount (C : Finset V) (v : V) : ℕ :=
  ((tokensOn N C).filter fun e => e.1 = v).card

/-- Number of tokens carrying a particular internal label. -/
def labelCount (C : Finset V) (v : V) : ℕ :=
  ((tokensOn N C).filter fun e => v ∈ labels N P e).card

lemma centerCount_eq (C : Finset V) (v : V) :
    centerCount N C v = if v ∈ C then (N v).card / 2 else 0 := by
  simp [centerCount, tokensOn, Finset.filter_sigma, Finset.card_sigma, apply_ite Finset.card]

lemma headCount_le (C : Finset V) (v : V) :
    headCount N P C v ≤ (C.filter fun c => v ∈ N c).card := by
  apply Finset.card_le_card_of_injOn Sigma.fst
  · intro e he
    have h := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(mem_tokensOn N).mp h.1, heads_subset N P e h.2⟩
  · rintro ⟨c, i⟩ hi ⟨d, j⟩ hj h
    dsimp only at h
    subst d
    have he : i = j := (P c).index_eq_of_mem_pair2
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    subst j
    rfl

/-- Head occurrences are exactly the incoming edges not left for parity. -/
lemma headCount_eq (C : Finset V) (v : V) :
    headCount N P C v = (C.filter fun c => v ∈ N c ∧ v ∉ (P c).rest).card := by
  apply Finset.card_bij (fun e _ => e.1)
  · intro e he
    have hh := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨(mem_tokensOn N).mp hh.1,
      heads_subset N P e hh.2, ?_⟩
    exact Finset.disjoint_left.mp ((P e.1).pair2_disjoint_rest e.2) hh.2
  · rintro ⟨c, i⟩ hi ⟨d, j⟩ hj h
    dsimp only at h
    subst d
    have he : i = j := (P c).index_eq_of_mem_pair2
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    subst j
    rfl
  · intro c hc
    obtain ⟨hcC, hcv, hrest⟩ := Finset.mem_filter.mp hc
    obtain hr | ⟨i, hi⟩ := (P c).mem_iff_rest_or_pair2.mp hcv
    · exact (hrest hr).elim
    · exact ⟨⟨c, i⟩, Finset.mem_filter.mpr ⟨(mem_tokensOn N).mpr hcC, hi⟩, rfl⟩

lemma labelCount_le (C : Finset V) (v : V) :
    labelCount N P C v ≤ centerCount N C v + headCount N P C v := by
  have he : ((tokensOn N C).filter fun e => v ∈ labels N P e) =
      ((tokensOn N C).filter fun e => e.1 = v) ∪
      ((tokensOn N C).filter fun e => v ∈ heads N P e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, mem_labels]
    tauto
  unfold labelCount centerCount headCount
  rw [he]
  exact Finset.card_union_le _ _

lemma labelCount_mono {C C' : Finset V} (h : C ⊆ C') (v : V) :
    labelCount N P C v ≤ labelCount N P C' v := by
  apply Finset.card_le_card
  intro e he
  have hh := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨(mem_tokensOn N).mpr (h ((mem_tokensOn N).mp hh.1)), hh.2⟩

lemma labelCount_le_of_subset {E : Finset (Token N)} {C : Finset V}
    (h : E ⊆ tokensOn N C) (v : V) :
    (E.filter fun e => v ∈ labels N P e).card ≤ labelCount N P C v := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

section Finite

variable [Fintype V]

/-- All original lower centers incident with a fixed upper vertex. -/
def incoming (v : V) : Finset V := Finset.univ.filter fun c => v ∈ N c

lemma headCount_le_incoming (C : Finset V) (v : V) :
    headCount N P C v ≤ (incoming N v).card := by
  exact (headCount_le N P C v).trans
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ C)))

lemma labelCount_le_incident (C : Finset V) (v : V) :
    labelCount N P C v ≤ (N v).card + (incoming N v).card := by
  have hc : centerCount N C v ≤ (N v).card := by
    rw [centerCount_eq]
    split_ifs <;> omega
  exact (labelCount_le N P C v).trans
    (Nat.add_le_add hc (headCount_le_incoming N P C v))

omit [DecidableEq V] in
/-- The whole star is trimmed only once, so all parity remainders cost at most n. -/
lemma total_parity_le : (∑ v : V, (P v).rest.card) ≤ Fintype.card V := by
  calc
    (∑ v : V, (P v).rest.card) ≤ ∑ _v : V, 1 :=
      Finset.sum_le_sum fun v _ => (P v).rest_card_le_one
    _ = Fintype.card V := by simp

/-- Centers in one frozen rank. -/
def atRank (rank : V → ℕ) (j : ℕ) : Finset V :=
  Finset.univ.filter fun v => rank v = j

/-- Centers which have been reached by the end of stage `j`. -/
def before (rank : V → ℕ) (j : ℕ) : Finset V :=
  Finset.univ.filter fun v => rank v ≤ j

omit [DecidableEq V] in
@[simp] lemma mem_atRank {rank : V → ℕ} {j : ℕ} {v : V} :
    v ∈ atRank rank j ↔ rank v = j := by simp [atRank]

omit [DecidableEq V] in
@[simp] lemma mem_before {rank : V → ℕ} {j : ℕ} {v : V} :
    v ∈ before rank j ↔ rank v ≤ j := by simp [before]

/-- Exact fiberwise decomposition of the original incoming packets. -/
lemma incoming_before_eq_sum (rank : V → ℕ) (j : ℕ) (v : V) :
    ((before rank j).filter fun c => v ∈ N c).card =
      ∑ i ∈ Finset.range (j + 1), ((atRank rank i).filter fun c => v ∈ N c).card := by
  have h := (Finset.sum_card_fiberwise_eq_card_filter
    (incoming N v) (Finset.range (j + 1)) rank).symm
  simpa [incoming, before, atRank, Finset.filter_filter, Nat.lt_succ_iff,
    and_comm, and_left_comm, and_assoc] using h

lemma incoming_before_le (rank : V → ℕ)
    (hcap : ∀ i v, ((atRank rank i).filter fun c => v ∈ N c).card ≤
      OwnedBankScales.D i ^ 2) (j : ℕ) (v : V) :
    ((before rank j).filter fun c => v ∈ N c).card ≤ 2 * OwnedBankScales.D j ^ 2 := by
  rw [incoming_before_eq_sum N rank]
  exact (Finset.sum_le_sum fun i _ => hcap i v).trans (OwnedBankScales.sum_D_sq_le j)

/-- The all-ever-created frequency bound does not require a proper coloring.
Vertices already reached use their full original incident budget; all other
vertices occur only as upper endpoints of earlier stars. -/
lemma lifetime_labelCount_le (rank : V → ℕ)
    (hdegree : ∀ v, (N v).card + (incoming N v).card ≤ OwnedBankScales.D (rank v))
    (hcap : ∀ i v, ((atRank rank i).filter fun c => v ∈ N c).card ≤
      OwnedBankScales.D i ^ 2) (j : ℕ) (v : V) :
    labelCount N P (before rank j) v ≤ 2 * OwnedBankScales.D j ^ 2 := by
  by_cases hv : rank v ≤ j
  · have h₁ := labelCount_le_incident N P (before rank j) v
    have h₂ := hdegree v
    have h₃ := OwnedBankScales.D_mono hv
    have h₄ : OwnedBankScales.D j ≤ OwnedBankScales.D j ^ 2 :=
      Nat.le_pow (a := OwnedBankScales.D j) (b := 2) (by decide)
    omega
  · have hz : centerCount N (before rank j) v = 0 := by
      rw [centerCount_eq]
      simp only [mem_before, if_neg hv]
    have h₁ := labelCount_le N P (before rank j) v
    have h₂ := headCount_le N P (before rank j) v
    have h₃ := incoming_before_le N rank hcap j v
    omega

/-- Subsets of the ever-created tokens obey the same frequency bound. -/
lemma lifetime_subset_labelCount_le (rank : V → ℕ)
    (hdegree : ∀ v, (N v).card + (incoming N v).card ≤ OwnedBankScales.D (rank v))
    (hcap : ∀ i v, ((atRank rank i).filter fun c => v ∈ N c).card ≤
      OwnedBankScales.D i ^ 2) (j : ℕ) {E : Finset (Token N)}
    (hE : E ⊆ tokensOn N (before rank j)) (v : V) :
    (E.filter fun e => v ∈ labels N P e).card ≤ 2 * OwnedBankScales.D j ^ 2 :=
  (labelCount_le_of_subset N P hE v).trans
    (lifetime_labelCount_le N P rank hdegree hcap j v)

lemma incoming_atRank_empty_of_le (rank : V → ℕ)
    (hup : ∀ c v, v ∈ N c → rank c < rank v) {i : ℕ} {v : V}
    (hv : rank v ≤ i) : ((atRank rank i).filter fun c => v ∈ N c) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hh := Finset.mem_filter.mp hc
  have hr := (mem_atRank.mp hh.1)
  have hu := hup c v hh.2
  omega

/-- A single creation-bin family has the sharper terminal-cleanup cap `D_j²`. -/
lemma bin_labelCount_le (rank : V → ℕ)
    (hup : ∀ c v, v ∈ N c → rank c < rank v)
    (hdegree : ∀ v, (N v).card ≤ OwnedBankScales.D (rank v))
    (hcap : ∀ i v, ((atRank rank i).filter fun c => v ∈ N c).card ≤
      OwnedBankScales.D i ^ 2) (j : ℕ) (v : V) :
    labelCount N P (atRank rank j) v ≤ OwnedBankScales.D j ^ 2 := by
  have h₁ := labelCount_le N P (atRank rank j) v
  have h₂ := headCount_le N P (atRank rank j) v
  by_cases hv : rank v = j
  · have he := incoming_atRank_empty_of_le N rank hup (le_of_eq hv)
    rw [he, Finset.card_empty] at h₂
    have hc : centerCount N (atRank rank j) v = (N v).card / 2 := by
      rw [centerCount_eq]
      simp only [mem_atRank, if_pos hv]
    have hd := hdegree v
    rw [hv] at hd
    have hp : OwnedBankScales.D j ≤ OwnedBankScales.D j ^ 2 :=
      Nat.le_pow (a := OwnedBankScales.D j) (b := 2) (by decide)
    omega
  · have hz : centerCount N (atRank rank j) v = 0 := by
      rw [centerCount_eq]
      simp only [mem_atRank, if_neg hv]
    have h₃ := hcap j v
    omega

/-- Each upper endpoint consumes at most one spoke for each entering original edge. -/
lemma owner_use_le (rank : V → ℕ)
    (hfar : ∀ c v, v ∈ N c → rank c + 6 ≤ rank v)
    (hcap : ∀ i v, ((atRank rank i).filter fun c => v ∈ N c).card ≤
      OwnedBankScales.D i ^ 2) (v : V) :
    headCount N P Finset.univ v ≤
      if 6 ≤ rank v then 2 * OwnedBankScales.D (rank v - 6) ^ 2 else 0 := by
  have hh := headCount_le_incoming N P Finset.univ v
  by_cases hv : 6 ≤ rank v
  · rw [if_pos hv]
    have he : incoming N v = (before rank (rank v - 6)).filter fun c => v ∈ N c := by
      ext c
      simp only [incoming, Finset.mem_filter, Finset.mem_univ, true_and, mem_before]
      constructor
      · intro hc
        have hr := hfar c v hc
        exact ⟨by omega, hc⟩
      · exact And.right
    rw [he] at hh
    exact hh.trans (incoming_before_le N rank hcap _ v)
  · rw [if_neg hv]
    have he : incoming N v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      have hr := hfar c v (Finset.mem_filter.mp hc).2
      omega
    simpa only [he, Finset.card_empty] using hh

omit [DecidableEq V] [Fintype V] in
lemma twice_card_tokensOn_le (C : Finset V) (d : ℕ)
    (hd : ∀ v ∈ C, (N v).card ≤ d) : 2 * (tokensOn N C).card ≤ C.card * d := by
  rw [card_tokensOn, Finset.mul_sum]
  calc
    (∑ v ∈ C, 2 * ((N v).card / 2)) ≤ ∑ _v ∈ C, d := by
      apply Finset.sum_le_sum
      intro v hv
      have := hd v hv
      omega
    _ = C.card * d := by simp

omit [DecidableEq V] in
lemma twice_card_bin_tokens_le (rank : V → ℕ)
    (hd : ∀ v, (N v).card ≤ OwnedBankScales.D (rank v)) (j : ℕ) :
    2 * (tokensOn N (atRank rank j)).card ≤ (atRank rank j).card * OwnedBankScales.D j := by
  apply twice_card_tokensOn_le
  intro v hv
  simpa only [mem_atRank.mp hv] using hd v

omit [DecidableEq V] [Fintype V] in
lemma asymm_of_far (rank : V → ℕ)
    (hfar : ∀ c v, v ∈ N c → rank c + 6 ≤ rank v) :
    ∀ c v, v ∈ N c → c ∉ N v := by
  intro c v hcv hvc
  have h₁ := hfar c v hcv
  have h₂ := hfar v c hvc
  omega

omit [DecidableEq V] [Fintype V] in
lemma strict_of_far (rank : V → ℕ)
    (hfar : ∀ c v, v ∈ N c → rank c + 6 ≤ rank v) :
    ∀ c v, v ∈ N c → rank c < rank v := by
  intro c v hcv
  have := hfar c v hcv
  omega

omit [Fintype V] in
lemma heads_far (rank : V → ℕ)
    (hfar : ∀ c v, v ∈ N c → rank c + 6 ≤ rank v)
    (e : Token N) {v : V} (hv : v ∈ heads N P e) :
    rank e.1 + 6 ≤ rank v :=
  hfar e.1 v (heads_subset N P e hv)

lemma incoming_atRank_empty_of_not_far (rank : V → ℕ)
    (hfar : ∀ c v, v ∈ N c → rank c + 6 ≤ rank v) {i : ℕ} {v : V}
    (hv : ¬ i + 6 ≤ rank v) : ((atRank rank i).filter fun c => v ∈ N c) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hh := Finset.mem_filter.mp hc
  have hr := mem_atRank.mp hh.1
  have hu := hfar c v hh.2
  omega

/-- Only genuinely higher vertices require an input packet cap; all other
packets are empty by the far-edge condition. -/
lemma caps_of_far_caps (rank : V → ℕ)
    (hfar : ∀ c v, v ∈ N c → rank c + 6 ≤ rank v)
    (hcap : ∀ i v, i + 6 ≤ rank v →
      ((atRank rank i).filter fun c => v ∈ N c).card ≤ OwnedBankScales.D i ^ 2) :
    ∀ i v, ((atRank rank i).filter fun c => v ∈ N c).card ≤ OwnedBankScales.D i ^ 2 := by
  intro i v
  by_cases hv : i + 6 ≤ rank v
  · exact hcap i v hv
  · rw [incoming_atRank_empty_of_not_far N rank hfar hv, Finset.card_empty]
    exact Nat.zero_le _

/-- Add the actual far-head count to any already certified comparable-use
budget. This is a permanent lifetime budget, not a count of currently stored
spokes. -/
lemma combined_owner_use_le_reserve (rank : V → ℕ)
    (hfar : ∀ c v, v ∈ N c → rank c + 6 ≤ rank v)
    (hcap : ∀ i v, ((atRank rank i).filter fun c => v ∈ N c).card ≤
      OwnedBankScales.D i ^ 2) (v : V) {comp : ℕ}
    (hc : comp ≤ 12 * OwnedBankScales.t (rank v) ^ 2) :
    comp + headCount N P Finset.univ v ≤ OwnedBankScales.R (rank v) := by
  have hh := owner_use_le N P rank hfar hcap v
  by_cases hv : 6 ≤ rank v
  · rw [if_pos hv] at hh
    have hr := OwnedBankScales.total_bank_use_le_R hv
    omega
  · rw [if_neg hv] at hh
    have hr := OwnedBankScales.comparable_twice_use_le_R (rank v)
    omega

end Finite

end FarStarPairing
