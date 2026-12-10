import Submission.HNSix.RawMesh

/-! Mod-two perimeters of labeled squares. Degenerate edges (including loops) need no
special treatment: the two ordered incidences are counted with multiplicity. -/
namespace HNSix.Degree.Grid
open Set
open scoped Classical
noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Vertex (n : ℕ) := Fin (n+1) × Fin (n+1)

def Corner {n} (k : Cell n) (u : Vertex n) : Prop :=
  (u.1 = k.1.castSucc ∨ u.1 = k.1.succ) ∧ (u.2 = k.2.castSucc ∨ u.2 = k.2.succ)

def rim {n} (h : Fin n → Fin (n+1) → Bit) (v : Fin (n+1) → Fin n → Bit) (k : Cell n) : Bit :=
  (h k.1 k.2.castSucc + h k.1 k.2.succ) + (v k.1.castSucc k.2 + v k.1.succ k.2)

def border {n} (h : Fin n → Fin (n+1) → Bit) (v : Fin (n+1) → Fin n → Bit) : Bit :=
  (∑ i, (h i 0 + h i (Fin.last n))) + (∑ j, (v 0 j + v (Fin.last n) j))

theorem telescope {n} (f : Fin (n+1) → Bit) :
    ∑ k : Fin n, (f k.castSucc + f k.succ) = f 0 + f (Fin.last n) := by
  have e := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  rw [Finset.sum_add_distrib]
  linear_combination (norm := simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_assoc,
    add_left_comm, add_comm, CharTwo.add_self_eq_zero]) e

/-- Every internal edge appears twice; only the four sides remain. -/
theorem sum_rim {n} (h : Fin n → Fin (n+1) → Bit) (v : Fin (n+1) → Fin n → Bit) :
    ∑ k, rim h v k = border h v := by
  unfold rim border
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]; simp only [telescope]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => telescope (v · j)

variable {I : Type*}

def delta (a i : I) : Bit := if i = a then 1 else 0

def edge (a b i j : I) : Bit := delta a i * delta b j + delta b i * delta a j

theorem edge_symm (a b i j : I) : edge a b i j = edge a b j i := by unfold edge; ring

@[simp] theorem edge_diag (a b i : I) : edge a b i i = 0 := by
  simp [edge, mul_comm (delta b i) (delta a i), CharTwo.add_self_eq_zero]

theorem edge_support {a b i j : I} (hn : edge a b i j ≠ 0) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  contrapose! hn
  simp_all only [edge, delta]; split_ifs <;> simp_all

theorem edge_row [Fintype I] (a b i : I) : ∑ j, edge a b i j = delta a i + delta b i := by
  classical simp [edge, delta, Finset.sum_add_distrib]

theorem test_edge [Fintype I] (a b : I) (T : I → I → Bit) :
    ∑ i, ∑ j, edge a b i j * T i j = T a b + T b a := by
  classical simp [edge, delta, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite]

/-- Canonical (increasing-coordinate) order on horizontal and vertical sides. -/
def hor {n} (l : Vertex n → I) (E : I → I → Bit) (i : Fin n) (j : Fin (n+1)) :=
  E (l (i.castSucc,j)) (l (i.succ,j))

def ver {n} (l : Vertex n → I) (E : I → I → Bit) (i : Fin (n+1)) (j : Fin n) :=
  E (l (i,j.castSucc)) (l (i,j.succ))

def chain {n} (l : Vertex n → I) (k : Cell n) (i j : I) : Bit :=
  rim (hor l (edge · · i j)) (ver l (edge · · i j)) k

theorem chain_symm {n} (l : Vertex n → I) (k : Cell n) (i j : I) : chain l k i j = chain l k j i := by
  simp only [chain, edge_symm _ _ i j]

@[simp] theorem chain_diag {n} (l : Vertex n → I) (k : Cell n) (i : I) : chain l k i i = 0 := by
  simp [chain, rim, hor, ver]

theorem chain_row [Fintype I] {n} (l : Vertex n → I) (k : Cell n) (i : I) : ∑ j, chain l k i j = 0 := by
  simp only [chain, rim, hor, ver, Finset.sum_add_distrib, edge_row]
  abel_nf
  simp [CharTwo.two_eq_zero]

theorem chain_test [Fintype I] {n} (l : Vertex n → I) (k : Cell n) (T : I → I → Bit) :
    ∑ i, ∑ j, chain l k i j * T i j =
      rim (hor l (fun a b => T a b + T b a)) (ver l (fun a b => T a b + T b a)) k := by
  simp only [chain, rim, hor, ver, add_mul, Finset.sum_add_distrib, test_edge]

/-- Simultaneous support of both endpoints uses only hits on the cell. -/
theorem chain_support {n} {l : Vertex n → I} {k : Cell n} {S : Set I}
    (hs : ∀ u, Corner k u → l u ∈ S) {i j} (hn : chain l k i j ≠ 0) : i ∈ S ∧ j ∈ S := by
  have H (a b : Vertex n) (ha : Corner k a) (hb : Corner k b) (hne : edge (l a) (l b) i j ≠ 0) :
      i ∈ S ∧ j ∈ S := by
    rcases edge_support hne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hs _ ha, hs _ hb⟩
    · exact ⟨hs _ hb, hs _ ha⟩
  contrapose! hn
  have HH (a b : Vertex n) (ha : Corner k a) (hb : Corner k b) : edge (l a) (l b) i j = 0 :=
    by_contra fun he => (hn (H a b ha hb he).1) (H a b ha hb he).2
  simp only [chain, rim, hor, ver]
  rw [HH _ _ ⟨.inl rfl,.inl rfl⟩ ⟨.inr rfl,.inl rfl⟩,
    HH _ _ ⟨.inl rfl,.inr rfl⟩ ⟨.inr rfl,.inr rfl⟩,
    HH _ _ ⟨.inl rfl,.inl rfl⟩ ⟨.inl rfl,.inr rfl⟩,
    HH _ _ ⟨.inr rfl,.inl rfl⟩ ⟨.inr rfl,.inr rfl⟩]; simp

/-- An even loopless chain on at most two vertices is zero. -/
theorem chain_eq_zero_of_two [Fintype I] {n} {l : Vertex n → I} {k : Cell n} {S : Set I}
    (hs : ∀ u, Corner k u → l u ∈ S) (hc : S.ncard ≤ 2) (i j : I) : chain l k i j = 0 := by
  classical
  by_contra hn
  have h := chain_support hs hn
  have hij : i ≠ j := by rintro rfl; exact hn (chain_diag ..)
  have hz (t : I) (_ : t ∈ Finset.univ) (ht : t ≠ j) : chain l k i t = 0 := by
    by_contra hne
    have hit : i ≠ t := by rintro rfl; exact hne (chain_diag ..)
    exact hc.not_gt ((two_lt_ncard_iff (Set.toFinite _)).mpr
      ⟨i,j,t,h.1,h.2,(chain_support hs hne).2,hij,hit,Ne.symm ht⟩)
  exact hn ((Finset.sum_eq_single j hz (by simp)).symm.trans (chain_row l k i))

end
end HNSix.Degree.Grid
