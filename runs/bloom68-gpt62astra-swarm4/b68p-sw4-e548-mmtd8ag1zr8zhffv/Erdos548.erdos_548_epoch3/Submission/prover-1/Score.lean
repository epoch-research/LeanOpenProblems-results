import FormalConjecturesUtil

/-!
# A permutation score for rooted embeddings

The available set in `P x s` excludes the prescribed root label `x`. A permutation places
the root and a forbidden neighbor in its final two slots. In the other slots we count how
many prefixes must be tried before `P` holds. Summing over permutations with adjacent final
slots gives `cost`.
-/

open Finset SimpleGraph Equiv
open scoped BigOperators
noncomputable section
namespace ESscore

abbrev V (m : ℕ) := Fin (m+2)
abbrev Ω (m : ℕ) := Equiv.Perm (V m)
abbrev Pred (m : ℕ) := V m → Finset (V m) → Prop

def src (m : ℕ) : V m := ⟨m,by omega⟩
def dst (m : ℕ) : V m := ⟨m+1,by omega⟩

def pref {m : ℕ} (σ : Ω m) (j : ℕ) : Finset (V m) :=
  (Finset.univ.filter (fun i : V m ↦ i.val < j)).image σ

open Classical in
def bit (U : Prop) : ℕ := if U then 1 else 0

def wait {m : ℕ} (P : Pred m) (σ : Ω m) : ℕ :=
  ∑ j ∈ range (m+1), bit (¬P (σ (src m)) (pref σ j))

def cost {m : ℕ} (G : SimpleGraph (V m)) (P : Pred m) : ℕ :=
  ∑ σ : Ω m, bit (G.Adj (σ (src m)) (σ (dst m))) * wait P σ

@[simp] lemma bit_true : bit True = 1 := by simp [bit]
@[simp] lemma bit_false : bit False = 0 := by simp [bit]
lemma bit_le_one (p : Prop) : bit p ≤ 1 := by classical by_cases hp : p <;> simp [bit,hp]
lemma bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  classical by_cases hp : p <;> simp_all [bit]
lemma bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  classical by_cases hp : p <;> by_cases hq : q <;> simp_all [bit]

variable {m : ℕ}

@[simp] lemma mem_prefix {σ : Ω m} {j : ℕ} {v : V m} : v ∈ pref σ j ↔ (σ.symm v).val < j := by
  classical simp [pref, ← Equiv.eq_symm_apply]

lemma prefix_mono (σ : Ω m) : Monotone (pref σ) := by
  intro u v huv x hx; exact mem_prefix.mpr ((mem_prefix.mp hx).trans_le huv)

lemma prefix_succ (σ : Ω m) (j : V m) : pref σ (j.val+1) = insert (σ j) (pref σ j.val) := by
  classical ext x
  simp only [mem_insert, mem_prefix, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, σ.symm_apply_eq, or_comm]

lemma notMem_prefix {σ : Ω m} {j : ℕ} {u : V m} (h : j ≤ u.val) : σ u ∉ pref σ j := by
  simpa only [mem_prefix, symm_apply_apply] using (not_lt.mpr h)

lemma prefix_perm (σ : Ω m) (e : Equiv.Perm (V m)) (j : ℕ)
    (h : ∀ i : V m, i.val < j → e i = i) : pref (e.trans σ) j = pref σ j := by
  classical ext x
  simp only [pref, Finset.mem_image, mem_filter, mem_univ, true_and, Equiv.trans_apply]
  constructor <;> rintro ⟨i,hi,hh⟩ <;> exact ⟨i,hi,by simpa [h _ hi] using hh⟩

/-- Relabel the positions of a permutation. -/
def editSlots (e : Equiv.Perm (V m)) : Equiv.Perm (Ω m) :=
  { toFun := fun σ ↦ e.trans σ
    invFun := fun σ ↦ e.symm.trans σ
    left_inv := by intro σ; ext; simp
    right_inv := by intro σ; ext; simp }

lemma sum_edit (e : Equiv.Perm (V m)) (f : Ω m → ℕ) :
    ∑ σ : Ω m, f (e.trans σ) = ∑ σ : Ω m, f σ := Equiv.sum_comp (editSlots e) f

end ESscore
