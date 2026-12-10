import Submission.KernelData

/-!
# Coherent orientations of modular sign-orbits

At each level we identify an integer with its negative modulo a power of `p`.
A nonfixed orbit has two sides.  Orienting at the first nonfixed level gives
one sign on each integer, compatible with every subsequent level.  No
primality assumption, and no separate argument at the prime two, is needed.
-/

noncomputable section

namespace Erdos126Aux.ModularOrbit

open scoped BigOperators

/-- Equality at one level of the congruence tower. -/
def Same (p k : ℕ) (a b : ℤ) : Prop := Int.ModEq ((p : ℤ) ^ k) a b

/-- A residue class fixed by negation. -/
def Fixed (p k : ℕ) (a : ℤ) : Prop := Same p k a (-a)

/-- The orbit of a residue class under negation. -/
def Related (p k : ℕ) (a b : ℤ) : Prop :=
  Same p k a b ∨ Same p k a (-b)

lemma same_refl (p k : ℕ) (a : ℤ) : Same p k a a := Int.ModEq.refl a

lemma same_symm {p k : ℕ} {a b : ℤ} (h : Same p k a b) : Same p k b a := h.symm

lemma same_trans {p k : ℕ} {a b c : ℤ}
    (h : Same p k a b) (h' : Same p k b c) : Same p k a c := h.trans h'

lemma same_neg {p k : ℕ} {a b : ℤ} (h : Same p k a b) :
    Same p k (-a) (-b) := h.neg

lemma same_mono {p j k : ℕ} {a b : ℤ} (hjk : j ≤ k)
    (h : Same p k a b) : Same p j a b :=
  h.of_dvd (pow_dvd_pow _ hjk)

lemma related_refl (p k : ℕ) (a : ℤ) : Related p k a a := Or.inl (same_refl p k a)

lemma related_symm {p k : ℕ} {a b : ℤ} (h : Related p k a b) :
    Related p k b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa [Same] using h.symm.neg)

lemma related_trans {p k : ℕ} {a b c : ℤ}
    (h : Related p k a b) (h' : Related p k b c) : Related p k a c := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h.trans h')
  · exact Or.inr (h.trans h'.neg)
  · exact Or.inl (by simpa [Same] using h.trans h'.neg)

lemma related_mono {p j k : ℕ} {a b : ℤ} (hjk : j ≤ k)
    (h : Related p k a b) : Related p j a b :=
  h.imp (same_mono hjk) (same_mono hjk)

lemma fixed_of_related {p k : ℕ} {a b : ℤ}
    (h : Related p k a b) (ha : Fixed p k a) : Fixed p k b := by
  rcases h with h | h
  · exact h.symm.trans (ha.trans h.neg)
  · have hb : Same p k b (-a) := by simpa [Same] using h.neg.symm
    exact hb.trans (ha.symm.trans h)

lemma fixed_iff_of_related {p k : ℕ} {a b : ℤ} (h : Related p k a b) :
    Fixed p k a ↔ Fixed p k b :=
  ⟨fixed_of_related h, fixed_of_related (related_symm h)⟩

lemma same_iff_opposite_of_fixed {p k : ℕ} {a b : ℤ} (ha : Fixed p k a) :
    Same p k a b ↔ Same p k a (-b) := by
  constructor
  · intro h
    exact ha.trans h.neg
  · intro h
    simpa [Same] using ha.trans h.neg

lemma not_same_and_opposite {p k : ℕ} {a b : ℤ} (ha : ¬ Fixed p k a)
    (h : Same p k a b) : ¬ Same p k a (-b) := by
  intro h'
  exact ha (h'.trans h.neg.symm)

/-- The first level where an integer's residue is not fixed by negation.
The default zero is used only when the integer is fixed at every level. -/
def firstSplit (p : ℕ) (a : ℤ) : ℕ := by
  classical
  exact if h : ∃ k, ¬ Fixed p k a then Nat.find h else 0

lemma firstSplit_le {p k : ℕ} {a : ℤ} (h : ¬ Fixed p k a) :
    firstSplit p a ≤ k := by
  classical
  have hex : ∃ j, ¬ Fixed p j a := ⟨k, h⟩
  simp only [firstSplit, dif_pos hex]
  exact Nat.find_min' hex h

lemma not_fixed_firstSplit {p k : ℕ} {a : ℤ} (h : ¬ Fixed p k a) :
    ¬ Fixed p (firstSplit p a) a := by
  classical
  have hex : ∃ j, ¬ Fixed p j a := ⟨k, h⟩
  simp only [firstSplit, dif_pos hex]
  exact Nat.find_spec hex

lemma fixed_of_lt_firstSplit {p j : ℕ} {a : ℤ} (h : j < firstSplit p a) :
    Fixed p j a := by
  by_contra h'
  exact (not_le_of_gt h) (firstSplit_le h')

lemma firstSplit_eq_of_related {p k : ℕ} {a b : ℤ}
    (ha : ¬ Fixed p k a) (hab : Related p k a b) :
    firstSplit p a = firstSplit p b := by
  have hb : ¬ Fixed p k b := fun hb => ha ((fixed_iff_of_related hab).mpr hb)
  apply le_antisymm
  · by_contra h
    have hlt : firstSplit p b < firstSplit p a := Nat.lt_of_not_ge h
    have hr := related_mono (firstSplit_le hb) hab
    exact not_fixed_firstSplit hb ((fixed_iff_of_related hr).mp (fixed_of_lt_firstSplit hlt))
  · by_contra h
    have hlt : firstSplit p a < firstSplit p b := Nat.lt_of_not_ge h
    have hr := related_mono (firstSplit_le ha) hab
    exact not_fixed_firstSplit ha ((fixed_iff_of_related hr).mpr (fixed_of_lt_firstSplit hlt))

/-- A coherent real sign, chosen by the order of the two residues at the first split. -/
def sign (p : ℕ) (a : ℤ) : ℝ :=
  if a % ((p : ℤ) ^ firstSplit p a) < (-a) % ((p : ℤ) ^ firstSplit p a)
    then 1 else -1

lemma sign_sq (p : ℕ) (a : ℤ) : sign p a * sign p a = 1 := by
  unfold sign
  split_ifs <;> norm_num

lemma sign_eq_of_same {p k : ℕ} {a b : ℤ}
    (ha : ¬ Fixed p k a) (hab : Same p k a b) : sign p a = sign p b := by
  have heq := firstSplit_eq_of_related ha (Or.inl hab)
  have h := same_mono (firstSplit_le ha) hab
  have hn := h.neg
  unfold sign
  rw [← heq]
  change (if a % _ < (-a) % _ then (1 : ℝ) else -1) = _
  rw [h.eq, hn.eq]

lemma sign_eq_neg_of_opposite {p k : ℕ} {a b : ℤ}
    (ha : ¬ Fixed p k a) (hab : Same p k a (-b)) : sign p a = -sign p b := by
  have heq := firstSplit_eq_of_related ha (Or.inr hab)
  have h := same_mono (firstSplit_le ha) hab
  have hn : Same p (firstSplit p a) (-a) b := by simpa [Same] using h.neg
  have hne : a % ((p : ℤ) ^ firstSplit p a) ≠ (-a) % ((p : ℤ) ^ firstSplit p a) :=
    not_fixed_firstSplit ha
  unfold sign
  rw [← heq, ← h.eq, ← hn.eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [hlt, not_lt_of_gt hlt]
  · simp [hgt, not_lt_of_gt hgt]

section Clusters

variable {V : Type*} [Fintype V] (f : V → ℤ)

/-- The occupied orbit cluster through a vertex. -/
def cluster (p k : ℕ) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => Related p k (f u) (f v)

@[simp] lemma mem_cluster (p k : ℕ) (u v : V) :
    v ∈ cluster f p k u ↔ Related p k (f u) (f v) := by
  classical
  simp [cluster]

lemma self_mem_cluster (p k : ℕ) (u : V) : u ∈ cluster f p k u :=
  (mem_cluster f p k u u).mpr (related_refl p k (f u))

lemma cluster_eq_of_mem {p k : ℕ} {u v : V} (h : v ∈ cluster f p k u) :
    cluster f p k v = cluster f p k u := by
  classical
  have h' := (mem_cluster f p k u v).mp h
  ext w
  simp only [mem_cluster]
  exact ⟨related_trans h', related_trans (related_symm h')⟩

lemma cluster_subset_of_le_of_mem {p j k : ℕ} {u v w : V}
    (hjk : j ≤ k) (hwu : w ∈ cluster f p j u) (hwv : w ∈ cluster f p k v) :
    cluster f p k v ⊆ cluster f p j u := by
  intro x hx
  rw [mem_cluster] at hwu hwv hx ⊢
  exact related_trans hwu
    (related_mono hjk (related_trans (related_symm hwv) hx))

lemma clusters_laminar (p j k : ℕ) (u v : V)
    (h : ∃ w, w ∈ cluster f p j u ∧ w ∈ cluster f p k v) :
    cluster f p j u ⊆ cluster f p k v ∨ cluster f p k v ⊆ cluster f p j u := by
  obtain ⟨w, hwu, hwv⟩ := h
  rcases le_total j k with hle | hle
  · exact Or.inr (cluster_subset_of_le_of_mem f hle hwu hwv)
  · exact Or.inl (cluster_subset_of_le_of_mem f hle hwv hwu)

end Clusters

end Erdos126Aux.ModularOrbit
