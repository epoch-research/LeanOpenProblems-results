import FormalConjecturesUtil
import Submission.FanSelection25

/-!
# Bounded-degree path-vector counts and disjoint fans

The counting results apply to arbitrary finite families of raw vectors
`Fin (k + 1) → V` whose consecutive entries are adjacent and whose initial
entry is fixed.  Repeated vertices are allowed in all counting lemmas.
Injectivity is only needed when extracting nontrivial stars of simple paths.
-/

namespace Erdos571.PathFan25

open Finset

variable {V : Type*}

/-- Consecutive entries of a vector of `k + 1` vertices are adjacent. -/
def Adjacent (G : SimpleGraph V) {k : ℕ} (p : Fin (k + 1) → V) : Prop :=
  ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)

/-- Deleting the first entry preserves adjacency. -/
theorem Adjacent.tail {G : SimpleGraph V} {k : ℕ} {p : Fin (k + 2) → V}
    (hp : Adjacent G p) : Adjacent G (Fin.tail p) := by
  intro i
  simpa only [Fin.tail, Fin.castSucc_succ] using hp i.succ

/-- On a family with a fixed first entry, deleting that entry is injective. -/
theorem tail_injOn {k : ℕ} (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w) :
    Set.InjOn (fun p : Fin (k + 1) → V => Fin.tail p) (P : Set _) := by
  intro p hp q hq hpq
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (hstart p hp).trans (hstart q hq).symm
  · exact congrFun hpq j

/-- Dropping the fixed initial entry does not change the family's size. -/
theorem card_image_tail [DecidableEq V] {k : ℕ}
    (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w) :
    (P.image (fun p => Fin.tail p)).card = P.card :=
  Finset.card_image_of_injOn (tail_injOn P w hstart)

section Counting

variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Partition a family by its second entry, then delete the fixed first entry.
There are at most `degree w` fibers. -/
theorem card_le_mul_degree_of_tail {k : ℕ}
    (P : Finset (Fin (k + 2) → V)) (w : V) (N : ℕ)
    (hstart : ∀ p ∈ P, p 0 = w)
    (hadj : ∀ p ∈ P, Adjacent G p)
    (htail : ∀ b : V,
      ((P.filter (fun p => Fin.tail p 0 = b)).image (fun p => Fin.tail p)).card ≤ N) :
    P.card ≤ N * G.degree w := by
  have hmaps : ∀ p ∈ P, Fin.tail p 0 ∈ G.neighborFinset w := by
    intro p hp
    apply (G.mem_neighborFinset w _).2
    simpa only [Fin.tail, Fin.castSucc_zero, hstart p hp] using hadj p hp 0
  have hfiber : ∀ b ∈ G.neighborFinset w,
      (P.filter (fun p => Fin.tail p 0 = b)).card ≤ N := by
    intro b _
    rw [← card_image_tail (P.filter (fun p => Fin.tail p 0 = b)) w
      (fun p hp => hstart p (Finset.mem_filter.1 hp).1)]
    exact htail b
  simpa only [G.card_neighborFinset_eq_degree] using
    Finset.card_le_mul_card_image_of_maps_to hmaps N hfiber

/-- At most `D ^ k` adjacent vectors of length `k` have a prescribed start.
This applies to every finite subfamily, without any simplicity hypothesis. -/
theorem card_le_pow {D k : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w)
    (hadj : ∀ p ∈ P, Adjacent G p) :
    P.card ≤ D ^ k := by
  induction k generalizing w with
  | zero =>
      rw [pow_zero]
      apply Finset.card_le_one.2
      intro p hp q hq
      funext i
      rw [Fin.eq_zero i, hstart p hp, hstart q hq]
  | succ k ih =>
      have htail (b : V) :
          ((P.filter (fun p => Fin.tail p 0 = b)).image (fun p => Fin.tail p)).card
            ≤ D ^ k := by
        apply ih _ b
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
          exact (Finset.mem_filter.1 hp).2
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
          exact (hadj p (Finset.mem_filter.1 hp).1).tail
      calc
        P.card ≤ D ^ k * G.degree w :=
          card_le_mul_degree_of_tail G P w (D ^ k) hstart hadj htail
        _ ≤ D ^ k * D := Nat.mul_le_mul_left _ (hdeg w)
        _ = D ^ (k + 1) := (pow_succ D k).symm

/-- Prescribing any noninitial entry removes one factor of `D` from the count.
Neither the vectors nor the prescribed endpoints need to be distinct. -/
theorem card_le_pow_pred_of_fixed {D k : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w)
    (hadj : ∀ p ∈ P, Adjacent G p)
    (i : Fin (k + 1)) (hi : i ≠ 0) (v : V)
    (hfixed : ∀ p ∈ P, p i = v) :
    P.card ≤ D ^ (k - 1) := by
  induction k generalizing w with
  | zero => exact (hi (Fin.eq_zero i)).elim
  | succ k ih =>
      obtain ⟨j, rfl⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left hi
      rw [Nat.succ_sub_one]
      by_cases hj : j = 0
      · subst j
        rw [← card_image_tail P w hstart]
        apply card_le_pow G hdeg _ v
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
          exact hfixed p hp
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
          exact (hadj p hp).tail
      · have hk : 1 ≤ k := by
          have hjval : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have := j.isLt
          omega
        have htail (b : V) :
            ((P.filter (fun p => Fin.tail p 0 = b)).image (fun p => Fin.tail p)).card
              ≤ D ^ (k - 1) := by
          refine ih _ b ?_ ?_ j hj ?_
          · intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
            exact (Finset.mem_filter.1 hp).2
          · intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
            exact (hadj p (Finset.mem_filter.1 hp).1).tail
          · intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
            exact hfixed p (Finset.mem_filter.1 hp).1
        calc
          P.card ≤ D ^ (k - 1) * G.degree w :=
            card_le_mul_degree_of_tail G P w (D ^ (k - 1)) hstart hadj htail
          _ ≤ D ^ (k - 1) * D := Nat.mul_le_mul_left _ (hdeg w)
          _ = D ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]

/-- Fixed-index counting, in filter form for an arbitrary finite subfamily. -/
theorem card_filter_apply_le {D k : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w)
    (hadj : ∀ p ∈ P, Adjacent G p)
    (i : Fin (k + 1)) (hi : i ≠ 0) (v : V) :
    (P.filter (fun p => p i = v)).card ≤ D ^ (k - 1) := by
  apply card_le_pow_pred_of_fixed G hdeg _ w
    (fun p hp => hstart p (Finset.mem_filter.1 hp).1)
    (fun p hp => hadj p (Finset.mem_filter.1 hp).1) i hi v
  intro p hp
  exact (Finset.mem_filter.1 hp).2

/-- A fixed vertex other than the start occurs on at most
`k * D ^ (k - 1)` adjacent vectors.  Occurrences at different positions need
not be disjoint; the union bound suffices. -/
theorem card_filter_mem_image_le {D k : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w)
    (hadj : ∀ p ∈ P, Adjacent G p)
    (v : V) (hv : v ≠ w) :
    (P.filter (fun p => v ∈ Finset.univ.image p)).card ≤ k * D ^ (k - 1) := by
  have hcover : P.filter (fun p => v ∈ Finset.univ.image p) ⊆
      Finset.univ.biUnion (fun i : Fin k => P.filter (fun p => p i.succ = v)) := by
    intro p hp
    obtain ⟨hpP, hpv⟩ := Finset.mem_filter.1 hp
    obtain ⟨i, _, hiv⟩ := Finset.mem_image.1 hpv
    have hi : i ≠ 0 := by
      intro hi
      apply hv
      simpa only [hi, hstart p hpP] using hiv.symm
    obtain ⟨j, rfl⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left hi
    exact Finset.mem_biUnion.2
      ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨hpP, hiv⟩⟩
  calc
    (P.filter (fun p => v ∈ Finset.univ.image p)).card ≤
        (Finset.univ.biUnion (fun i : Fin k => P.filter (fun p => p i.succ = v))).card :=
      Finset.card_le_card hcover
    _ ≤ Finset.univ.card * D ^ (k - 1) :=
      Finset.card_biUnion_le_card_mul _ _ _
        (fun i _ => card_filter_apply_le G hdeg P w hstart hadj i.succ i.succ_ne_zero v)
    _ = k * D ^ (k - 1) := by simp

end Counting

/-- The vertices of a vector, excluding its prescribed start. -/
def support [DecidableEq V] {k : ℕ} (w : V) (p : Fin (k + 1) → V) : Finset V :=
  (Finset.univ.image p).erase w

/-- The first vertex after the start is the center of the associated star. -/
def center {k : ℕ} (hk : 0 < k) (p : Fin (k + 1) → V) : V :=
  p ⟨1, by omega⟩

section Support

variable [DecidableEq V]

@[simp]
theorem not_mem_support {k : ℕ} (w : V) (p : Fin (k + 1) → V) :
    w ∉ support w p := by
  simp [support]

/-- Membership of the support is membership of the vector away from the start. -/
theorem mem_support_iff {k : ℕ} {w v : V} {p : Fin (k + 1) → V} :
    v ∈ support w p ↔ v ≠ w ∧ ∃ i, p i = v := by
  simp [support]

/-- Deleting the start leaves at most `k` vertices, even without injectivity. -/
theorem support_card_le {k : ℕ} (w : V) (p : Fin (k + 1) → V)
    (hstart : p 0 = w) : (support w p).card ≤ k := by
  have hw : w ∈ Finset.univ.image p :=
    hstart ▸ Finset.mem_image_of_mem p (Finset.mem_univ 0)
  have hcard : (Finset.univ.image p).card ≤ k + 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := p))
  rw [support, Finset.card_erase_of_mem hw]
  omega

/-- The center belongs to the support of a simple vector of positive length. -/
theorem center_mem_support {k : ℕ} (hk : 0 < k) (w : V)
    (p : Fin (k + 1) → V) (hstart : p 0 = w) (hinj : Function.Injective p) :
    center hk p ∈ support w p := by
  apply mem_support_iff.2
  refine ⟨?_, ⟨⟨1, by omega⟩, rfl⟩⟩
  intro heq
  have h := congrArg Fin.val (hinj (heq.trans hstart.symm))
  norm_num [center] at h

/-- A simple vector of length at least two still has a vertex after deleting
both its start and its center. -/
theorem support_erase_center_nonempty {k : ℕ} (hk : 2 ≤ k) (w : V)
    (p : Fin (k + 1) → V) (hstart : p 0 = w) (hinj : Function.Injective p) :
    ((support w p).erase (center (by omega) p)).Nonempty := by
  refine ⟨p ⟨2, by omega⟩, Finset.mem_erase.2 ⟨?_, ?_⟩⟩
  · intro heq
    have h := congrArg Fin.val (hinj heq)
    norm_num [center] at h
  · apply mem_support_iff.2
    refine ⟨?_, ⟨⟨2, by omega⟩, rfl⟩⟩
    intro heq
    have h := congrArg Fin.val (hinj (heq.trans hstart.symm))
    norm_num at h

/-- Every support vertex survives deletion of the first vector entry. -/
theorem mem_image_tail_of_mem_support {k : ℕ} {w v : V}
    {p : Fin (k + 2) → V} (hstart : p 0 = w) (hv : v ∈ support w p) :
    v ∈ Finset.univ.image (Fin.tail p) := by
  obtain ⟨hvw, i, hiv⟩ := mem_support_iff.1 hv
  have hi : i ≠ 0 := by
    intro hi
    apply hvw
    simpa only [hi, hstart] using hiv.symm
  obtain ⟨j, rfl⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left hi
  exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hiv⟩

end Support

section GraphSupport

variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The first edge joins the prescribed start to the center. -/
theorem adj_center {k : ℕ} (hk : 0 < k) (w : V) (p : Fin (k + 1) → V)
    (hstart : p 0 = w) (hadj : Adjacent G p) : G.Adj w (center hk p) := by
  have h := hadj ⟨0, hk⟩
  change G.Adj (p 0) (center hk p) at h
  rwa [hstart] at h

/-- There are at most `D` distinct centers in a family starting at `w`. -/
theorem card_image_center_le {D k : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (hk : 0 < k) (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w) (hadj : ∀ p ∈ P, Adjacent G p) :
    (P.image (center hk)).card ≤ D := by
  have hsub : P.image (center hk) ⊆ G.neighborFinset w := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
    exact (G.mem_neighborFinset w _).2 (adj_center G hk w p (hstart p hp) (hadj p hp))
  exact (Finset.card_le_card hsub).trans
    ((G.card_neighborFinset_eq_degree w).trans_le (hdeg w))

/-- The support incidence bound is uniform in the vertex, including the start
(which has incidence zero). -/
theorem card_filter_mem_support_le {D k : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w) (hadj : ∀ p ∈ P, Adjacent G p) (v : V) :
    (P.filter (fun p => v ∈ support w p)).card ≤ k * D ^ (k - 1) := by
  by_cases hv : v = w
  · subst v
    simp
  · apply le_trans (Finset.card_le_card ?_)
      (card_filter_mem_image_le G hdeg P w hstart hadj v hv)
    intro p hp
    exact Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hp).1, Finset.mem_of_mem_erase (Finset.mem_filter.1 hp).2⟩

/-- Fixing the center saves a further factor of `D` in vertex incidence.
The proof drops the first edge and applies the point-incidence bound to the
remaining vectors.  This still does not require injectivity. -/
theorem card_filter_center_mem_support_le {D k : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (hk : 0 < k) (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w) (hadj : ∀ p ∈ P, Adjacent G p)
    (b v : V) (hvb : v ≠ b) :
    (P.filter (fun p => center hk p = b ∧ v ∈ support w p)).card ≤
      k * D ^ (k - 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let F := P.filter (fun p => center hk p = b ∧ v ∈ support w p)
  let Q := F.image (fun p => Fin.tail p)
  have hFstart : ∀ p ∈ F, p 0 = w :=
    fun p hp => hstart p (Finset.mem_filter.1 hp).1
  have hQstart : ∀ q ∈ Q, q 0 = b := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact (Finset.mem_filter.1 hp).2.1
  have hQadj : ∀ q ∈ Q, Adjacent G q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact (hadj p (Finset.mem_filter.1 hp).1).tail
  have hQcontains : ∀ q ∈ Q, v ∈ Finset.univ.image q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact mem_image_tail_of_mem_support (hFstart p hp) (Finset.mem_filter.1 hp).2.2
  have hQfilter : Q.filter (fun q => v ∈ Finset.univ.image q) = Q :=
    Finset.filter_eq_self.2 hQcontains
  have hcount : Q.card ≤ n * D ^ (n - 1) := by
    simpa only [hQfilter] using
      card_filter_mem_image_le G hdeg Q b hQstart hQadj v hvb
  calc
    F.card = Q.card := (card_image_tail F w hFstart).symm
    _ ≤ n * D ^ (n - 1) := hcount
    _ ≤ (n + 1) * D ^ (n + 1 - 2) := by
      have he : n + 1 - 2 = n - 1 := by omega
      rw [he]
      exact Nat.mul_le_mul_right _ (Nat.le_succ n)

/-- Strong-broom extraction from a large finite family of simple path vectors.
There are exactly `L` stars, each containing exactly `M` path indices with a
common first neighbor.  Inside each star the supports are disjoint after
removing that neighbor; across stars the supports (already excluding `w`)
are fully disjoint.

The explicit largeness threshold uses rank `k`, at most `D` centers,
global incidence `k * D ^ (k - 1)`, and conditional incidence
`k * D ^ (k - 2)`.  In fact no assumption `1 ≤ D` is needed. -/
theorem exists_disjoint_path_stars {D k L M : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hk : 2 ≤ k) (hM : 0 < M)
    (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w)
    (hadj : ∀ p ∈ P, Adjacent G p)
    (hinj : ∀ p ∈ P, Function.Injective p)
    (hlarge : L * M * k * (k * D ^ (k - 1)) +
      D * M * k * (k * D ^ (k - 2)) < P.card) :
    ∃ S : Finset (Finset (Fin (k + 1) → V)), S.card = L ∧
      (∀ s ∈ S, s ⊆ P ∧ s.card = M ∧
        (∃ b, ∀ p ∈ s, center (by omega) p = b) ∧
        (s : Set (Fin (k + 1) → V)).PairwiseDisjoint
          (fun p => (support w p).erase (center (by omega) p))) ∧
      (S : Set (Finset (Fin (k + 1) → V))).PairwiseDisjoint
        (fun s => s.biUnion (support w)) := by
  have hkpos : 0 < k := by omega
  exact FanSelection25.exists_disjoint_stars_of_large
    P (center hkpos) (support w) k D (k * D ^ (k - 1)) (k * D ^ (k - 2)) L M hM
    (fun p hp => center_mem_support hkpos w p (hstart p hp) (hinj p hp))
    (fun p hp => support_card_le w p (hstart p hp))
    (fun p hp => support_erase_center_nonempty hk w p (hstart p hp) (hinj p hp))
    (card_image_center_le G hdeg hkpos P w hstart hadj)
    (card_filter_mem_support_le G hdeg P w hstart hadj)
    (card_filter_center_mem_support_le G hdeg hkpos P w hstart hadj)
    hlarge

/-- The preceding extraction theorem with the center and support definitions
fully expanded, so its interface uses only raw path vectors and finite sets. -/
theorem exists_disjoint_path_stars_raw {D k L M : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hk : 2 ≤ k) (hM : 0 < M)
    (P : Finset (Fin (k + 1) → V)) (w : V)
    (hstart : ∀ p ∈ P, p 0 = w)
    (hadj : ∀ p ∈ P, ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hinj : ∀ p ∈ P, Function.Injective p)
    (hlarge : L * M * k * (k * D ^ (k - 1)) +
      D * M * k * (k * D ^ (k - 2)) < P.card) :
    ∃ S : Finset (Finset (Fin (k + 1) → V)), S.card = L ∧
      (∀ s ∈ S, s ⊆ P ∧ s.card = M ∧
        (∃ b, ∀ p ∈ s, p ⟨1, by omega⟩ = b) ∧
        (s : Set (Fin (k + 1) → V)).PairwiseDisjoint
          (fun p => ((Finset.univ.image p).erase w).erase (p ⟨1, by omega⟩))) ∧
      (S : Set (Finset (Fin (k + 1) → V))).PairwiseDisjoint
        (fun s => s.biUnion (fun p => (Finset.univ.image p).erase w)) := by
  exact exists_disjoint_path_stars G hdeg hk hM P w hstart hadj hinj hlarge

end GraphSupport

end Erdos571.PathFan25
