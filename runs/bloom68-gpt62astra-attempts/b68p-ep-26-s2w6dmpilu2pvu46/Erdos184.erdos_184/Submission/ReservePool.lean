import Submission.ClustersDefs

/-! A maximal intercluster edge pool, with counting lemmas for its incident edges. -/
namespace EG.ReserveAux

def key (c : ℕ → ℕ) (e : Edge) := ed (c e.1) (c e.2)

def fiber (B : ES) (c : ℕ → ℕ) (p : Edge) : ES := B.filter (fun e => key c e = p)

def source (E : ES) (U : VS) (c : ℕ → ℕ) : ES :=
  (ind E U).filter (fun e => c e.1 ≠ c e.2)

def degree (B : ES) (x : ℕ) := (B.filter (fun e => x = e.1 ∨ x = e.2)).card

private lemma insert_filter_bound {α : Type*} [DecidableEq α] (s : Finset α) (a : α)
    (P : α → Prop) [DecidablePred P] {l : ℕ} (hs : (s.filter P).card ≤ l)
    (ha : P a → (s.filter P).card < l) : ((insert a s).filter P).card ≤ l := by
  rw [Finset.filter_insert]
  split_ifs with h
  · exact (Finset.card_insert_le _ _).trans (ha h)
  · exact hs

/-- In a largest feasible pool, an available edge with slack in all three
constraints (its two endpoints and its color pair) is already present. -/
lemma maxPool (E : ES) (U : VS) (c : ℕ → ℕ) (L cap : ℕ) :
    ∃ B ⊆ source E U c, (∀ x, degree B x ≤ L) ∧
      (∀ p, (fiber B c p).card ≤ cap) ∧
      ∀ e ∈ source E U c, degree B e.1 < L → degree B e.2 < L →
        (fiber B c (key c e)).card < cap → e ∈ B := by
  classical
  let ok (B : ES) := (∀ x, degree B x ≤ L) ∧ ∀ p, (fiber B c p).card ≤ cap
  let pools := (source E U c).powerset.filter ok
  have h0 : (∅ : ES) ∈ pools := by simp [pools, ok, degree, fiber]
  obtain ⟨B, hB, hm⟩ := pools.exists_max_image Finset.card ⟨∅, h0⟩
  obtain ⟨hbsub, hb⟩ := Finset.mem_filter.mp hB
  have hsub := Finset.mem_powerset.mp hbsub
  refine ⟨B, hsub, hb.1, hb.2, ?_⟩
  intro e he h₁ h₂ hp
  by_contra hnot
  have hi : insert e B ∈ pools := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hsub), ?_, ?_⟩
    · intro x
      apply insert_filter_bound B e _ (hb.1 x)
      rintro (rfl|rfl) <;> assumption
    · intro p
      apply insert_filter_bound B e _ (hb.2 p)
      rintro rfl; exact hp
  have h := hm _ hi
  rw [Finset.card_insert_of_notMem hnot] at h
  omega

/-- All possible (sorted) color keys are in this finite square. -/
def grid (k : ℕ) : ES := Finset.range k ×ˢ Finset.range k

lemma key_mem_grid {U : VS} {c : ℕ → ℕ} {k : ℕ} (hc : ∀ x ∈ U, c x < k) {e : Edge}
    (h₁ : e.1 ∈ U) (h₂ : e.2 ∈ U) : key c e ∈ grid k := by
  have h := hc _ h₁
  have h' := hc _ h₂
  simp [grid, key, ed, h, h']

lemma card_pool_le {E B : ES} {U : VS} {c : ℕ → ℕ} {k cap : ℕ} (hB : B ⊆ source E U c)
    (hc : ∀ x ∈ U, c x < k) (hp : ∀ p, (fiber B c p).card ≤ cap) :
    B.card ≤ (grid k).card * cap := by
  calc
    _ = ∑ p ∈ grid k, (fiber B c p).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro e he
      obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (hB he)).1
      exact key_mem_grid hc h₁ h₂
    _ ≤ ∑ _p ∈ grid k, cap := Finset.sum_le_sum (fun p _ => hp p)
    _ = _ := by simp

private lemma incidence_sum (B : ES) (S : VS) :
    ∑ x ∈ S, degree B x = ∑ e ∈ B, (S.filter (fun x => x = e.1 ∨ x = e.2)).card :=
  Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x (e : Edge) => x = e.1 ∨ x = e.2)

lemma sum_degree_le (B : ES) (S : VS) : ∑ x ∈ S, degree B x ≤ 2 * B.card := by
  rw [incidence_sum]
  calc
    _ ≤ ∑ _e ∈ B, 2 := by
      apply Finset.sum_le_sum
      intro e _
      have hsub : S.filter (fun x => x = e.1 ∨ x = e.2) ⊆ {e.1, e.2} := by
        intro x hx; simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hx).2
      have := Finset.card_insert_le e.1 {e.2}
      exact (Finset.card_le_card hsub).trans (by simpa using this)
    _ = _ := by simp [Nat.mul_comm]

/-- For a canonically oriented edge set the incidence count is the usual
neighborhood degree: send each neighbor to the edge joining it to `x`. -/
lemma card_nb_eq_degree {B : ES} {T : VS} (hon : On B T) (x : ℕ) :
    (nb B T x).card = degree B x := by
  have him : (nb B T x).image (ed x) = B.filter (fun e => x = e.1 ∨ x = e.2) := by
    ext e
    constructor
    · intro he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, ?_⟩
      simp only [ed_fst, ed_snd]; omega
    · intro he
      obtain ⟨heB, hx⟩ := Finset.mem_filter.mp he
      obtain ⟨hlt, h₁, h₂⟩ := hon e heB
      have heq : ed e.1 e.2 = e := by simp [ed, min_eq_left hlt.le, max_eq_right hlt.le]
      rcases hx with rfl|rfl
      · exact Finset.mem_image.mpr ⟨e.2, Finset.mem_filter.mpr ⟨h₂, by rwa [heq]⟩, heq⟩
      · have hrev := (ed_comm e.2 e.1).trans heq
        exact Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨h₁, by rwa [hrev]⟩, hrev⟩
  unfold degree
  rw [← him, Finset.card_image_of_injective]
  intro y z hyz
  have h₁ := congrArg Prod.fst hyz
  have h₂ := congrArg Prod.snd hyz
  simp only [ed_fst, ed_snd] at h₁ h₂
  omega

/-- Vertices ineligible because their degree constraint is tight. -/
def eligible (B : ES) (U : VS) (L : ℕ) : VS := U.filter (fun x => degree B x < L)

lemma saturated_bound (B : ES) (U : VS) (L : ℕ) :
    (U \ eligible B U L).card * L ≤ 2 * B.card := by
  let H := U \ eligible B U L
  calc
    _ = ∑ _x ∈ H, L := by simp [H]
    _ ≤ ∑ x ∈ H, degree B x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hx
      exact le_of_not_gt (fun h => hxS (Finset.mem_filter.mpr ⟨hxU, h⟩))
    _ ≤ _ := sum_degree_le _ _

/-- Every deleted edge has at least one incidence at a deleted vertex. -/
lemma loss_bound {Q : ES} {U : VS} (A : VS) (hQ : ∀ e ∈ Q, e.1 ∈ U ∧ e.2 ∈ U) :
    (Q \ ind Q (U \ A)).card ≤ ∑ x ∈ A, degree Q x := by
  let D := Q \ ind Q (U \ A)
  rw [incidence_sum]
  calc
    _ = ∑ _e ∈ D, 1 := by simp [D]
    _ ≤ ∑ e ∈ D, (A.filter (fun x => x = e.1 ∨ x = e.2)).card := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨heQ, he'⟩ := Finset.mem_sdiff.mp he
      apply Finset.card_pos.mpr
      by_cases h₁ : e.1 ∈ A
      · exact ⟨e.1, Finset.mem_filter.mpr ⟨h₁, Or.inl rfl⟩⟩
      by_cases h₂ : e.2 ∈ A
      · exact ⟨e.2, Finset.mem_filter.mpr ⟨h₂, Or.inr rfl⟩⟩
      exact False.elim (he' (Finset.mem_filter.mpr ⟨heQ, Finset.mem_sdiff.mpr ⟨(hQ e heQ).1, h₁⟩,
        Finset.mem_sdiff.mpr ⟨(hQ e heQ).2, h₂⟩⟩))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)

lemma pairE_ind (B : ES) (C : VS) (c : ℕ → ℕ) (i j : ℕ) :
    pairE (ind B C) C c i j = ind (fiber B c (ed i j)) C := by
  ext e
  simp only [pairE, ind, fiber, Finset.mem_filter]
  unfold key
  tauto

lemma different_of_key {c : ℕ → ℕ} {e : Edge} {i j : ℕ}
    (hk : key c e = ed i j) (hij : i ≠ j) : c e.1 ≠ c e.2 := by
  intro h
  have h₁ := congrArg Prod.fst hk
  have h₂ := congrArg Prod.snd hk
  simp only [key, ed_fst, ed_snd, h, min_self, max_self] at h₁ h₂
  omega

end EG.ReserveAux
