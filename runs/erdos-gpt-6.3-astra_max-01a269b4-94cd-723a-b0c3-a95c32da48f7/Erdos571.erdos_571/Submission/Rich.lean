import Submission.Line
import Submission.Grid

/-!
# Connections by paths, with two anchors

A rich pair admits a path avoiding any bounded set of already used vertices.
The avoidance budget decreases with the length; this makes the notion stable
under extension. Too many rich pairs between two neighborhoods give an
anchored subdivision of a complete bipartite graph.
-/

namespace Erdos571
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {Z k t h m D : ℕ} {x y : V}

/-- Richness of the pair `x,y` by paths of length `t`, with budget `Z`. -/
def Rich (G : SimpleGraph V) (Z t : ℕ) (x y : V) : Prop :=
  x ≠ y ∧ ∀ s : Finset V, #s + t ≤ Z →
    ∃ p : ℕ → V, Line G t p ∧ p 0 = x ∧ p t = y ∧ ∀ i, 0 < i → i < t → p i ∉ s

lemma Rich.symm (h : Rich G Z t x y) : Rich G Z t y x := by
  refine ⟨h.1.symm, ?_⟩
  intro s hs
  obtain ⟨p,hp,hx,hy,ha⟩ := h.2 s hs
  exact ⟨_,hp.rev,by simpa,by simpa,fun i hi hit => ha _ (by omega) (by omega)⟩

/-- One more edge at the end of a rich connection. -/
lemma Rich.snoc {u : Finset V} (hne : x ≠ y) (hc : Z+2 < #u)
    (hu : ∀ b ∈ u, G.Adj y b ∧ Rich G Z t x b) : Rich G Z (t+1) x y := by
  refine ⟨hne,fun s hs => ?_⟩
  obtain ⟨b,hb,hbs⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert x s) < #u by have := card_insert_le x s; omega)
  obtain ⟨e,r⟩ := hu b hb
  obtain ⟨p,hp,hx,hpb,avoid⟩ := r.2 (insert y s) (by have := card_insert_le y s; omega)
  have py (i : ℕ) (hi : i ≤ t) : p i ≠ y := by
    by_cases e0 : i = 0
    · rwa [e0,hx]
    by_cases et : i = t
    · rw [et,hpb]; exact e.ne.symm
    exact fun h => avoid i (by omega) (by omega) (by rw [h]; exact mem_insert_self ..)
  let q (i : ℕ) := if i ≤ t then p i else y
  refine ⟨q, ⟨?_,?_⟩, by simpa [q], by simp [q], ?_⟩
  · intro i hi
    by_cases hi' : i < t
    · simpa only [q, if_pos hi'.le, if_pos (show i+1 ≤ t from hi')] using hp.edge i hi'
    · rw [show i=t by omega]
      simpa [q,hpb] using e.symm
  · intro i j hi hj eq
    by_cases h : i ≤ t <;> by_cases h' : j ≤ t
    · exact hp.inj _ _ h h' (by simpa only [q, if_pos h, if_pos h'] using eq)
    · exact (py _ h (by simpa only [q, if_pos h, if_neg h'] using eq)).elim
    · exact (py _ h' (by simpa only [q, if_pos h', if_neg h] using eq.symm)).elim
    · omega
  · intro i hi hit
    have hil : i ≤ t := by omega
    simp only [q, if_pos hil]
    by_cases h : i = t
    · rw [h,hpb]
      exact fun h' => hbs (mem_insert_of_mem h')
    exact fun h' => avoid i hi (by omega) (mem_insert_of_mem h')

variable [Fintype V]

/-- All the required pairs are rich, and the two different anchor vertices
`a,b` have neighborhoods covering the two sides respectively. -/
def HasGrid (G : SimpleGraph V) (Z k h : ℕ) : Prop :=
  ∃ (a b : V) (u v : Finset V), a ≠ b ∧ u ⊆ ng G a ∧ v ⊆ ng G b ∧
    b ∉ u ∧ a ∉ v ∧ #u = h ∧ #v = h ∧ ∀ x ∈ u, ∀ y ∈ v, Rich G Z k x y

/-- Many `t`-rich connections to a given neighborhood. -/
def Active (G : SimpleGraph V) (Z D m t : ℕ) (a x : V) : Prop :=
  D ≤ m * #((ng G a).filter (fun y => Rich G Z t y x))

lemma Active.extend (h : Active G Z D m t x y) (hne : x ≠ y)
    (hD : m * (Z+2) < D) : Rich G Z (t+1) x y := by
  refine Rich.symm (Rich.snoc hne.symm (Nat.lt_of_mul_lt_mul_left (hD.trans_le h)) ?_)
  intro b hb
  obtain ⟨had,hr⟩ := mem_filter.mp hb
  exact ⟨(mem_ng ..).mp had, hr.symm⟩

/-- Most vertices of any other neighborhood have few rich connections to
the given neighborhood, unless the required grid already exists. -/
theorem few_active (m h : ℕ) (hm : 0 < m) :
    ∃ C : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) {Z k D : ℕ},
    C ≤ D → (∀ x, #(ng G x) ≤ D) → ¬ HasGrid G Z k h → ∀ a b, a ≠ b →
      #((ng G b).filter (Active G Z D m k a)) ≤ C := by
  obtain ⟨C,hC,H⟩ := dense_grid m (h+1) hm (by omega)
  refine ⟨C,hC,?_⟩
  intro V _ G Z k D hc hd hg a b hne
  by_contra! hlarge
  obtain ⟨u,v,hu,hv,hu',hv',huv⟩ := H (ng G a) _ (Rich G Z k) D hc (hd a) hlarge.le
    (fun y hy => (mem_filter.mp hy).2)
  obtain ⟨u',hsu,hcu⟩ := exists_subset_card_eq
    (show h ≤ #(u.erase b) by rw [card_erase_eq_ite]; split <;> omega)
  obtain ⟨v',hsv,hcv⟩ := exists_subset_card_eq
    (show h ≤ #(v.erase a) by rw [card_erase_eq_ite]; split <;> omega)
  have us := hsu.trans (erase_subset b u)
  have vs := hsv.trans (erase_subset a v)
  exact hg ⟨a,b,u',v',hne,us.trans hu,(vs.trans hv).trans (filter_subset _ _),
    fun e => notMem_erase _ _ (hsu e), fun e => notMem_erase _ _ (hsv e),hcu,hcv,
    fun x hx y hy => huv x (us hx) y (vs hy)⟩

/-- If many members of a neighborhood have many `(k-1)`-rich links to
`ng G a`, then their center has many `k`-rich links there. -/
lemma active_down (hk : 1 ≤ k) (hD : 4 * m ≤ D) (hd : ∀ z, #(ng G z) ≤ D)
    (hn : ¬ Active G Z D (4*m) k x y) :
    #((ng G y).filter (Active G Z D m (k-1) x)) ≤ 4*m*(Z+2) := by
  let t := (ng G y).filter (Active G Z D m (k-1) x)
  let u := (ng G x).filter (fun z => Rich G Z k z y)
  have hu : 4*m*#u < D := lt_of_not_ge hn
  have huy : 4*m*#(insert y u) ≤ 2*D := by
    refine (Nat.mul_le_mul_left _ (card_insert_le y u)).trans ?_
    rw [mul_add,mul_one]
    omega
  let r (z w : V) := Rich G Z (k-1) z w
  have bound (z : V) (hz : z ∈ ng G x) :
      #(t.filter (r z)) ≤ (Z+2) + if z ∈ insert y u then #t else 0 := by
    split
    · exact (card_filter_le ..).trans (Nat.le_add_left ..)
    rename_i hnz
    rw [Nat.add_zero]
    by_contra! h
    have hne : z ≠ y := fun e => hnz (mem_insert.mpr (Or.inl e))
    have hr : Rich G Z k z y := by
      rw [← Nat.sub_add_cancel hk]
      apply Rich.snoc hne h
      intro w hw
      obtain ⟨hwt,hzw⟩ := mem_filter.mp hw
      exact ⟨(mem_ng ..).mp (mem_filter.mp hwt).1,hzw⟩
    exact hnz (mem_insert_of_mem (mem_filter.mpr ⟨hz,hr⟩))
  have count : #t * D ≤ m * (D * (Z+2) + #(insert y u) * #t) := by
    have hh (w : V) (hw : w ∈ t) :
        D ≤ m * #((ng G x).filter (fun z => r z w)) := (mem_filter.mp hw).2
    have ht := cap_sum hh
    rw [← mul_sum, ← swap_filter (ng G x) t r] at ht
    refine ht.trans (Nat.mul_le_mul_left _ ((sum_le_sum bound).trans ?_))
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hd x))
      (Nat.mul_le_mul_right _ (card_le_card (fun _ h => (mem_filter.mp h).2)))
  by_contra! hlarge
  change 4*m*(Z+2) < #t at hlarge
  have contra : 4 * (#t * D) ≤ 3 * (#t * D) := by
    calc
      _ ≤ 4 * (m * (D * (Z+2) + #(insert y u) * #t)) := Nat.mul_le_mul_left 4 count
      _ = (4*m*(Z+2))*D + (4*m*#(insert y u))*#t := by ring
      _ ≤ #t * D + (2*D) * #t := Nat.add_le_add (Nat.mul_le_mul_right _ hlarge.le)
        (Nat.mul_le_mul_right _ huy)
      _ = _ := by ring
  have : 0 < #t * D := Nat.mul_pos (by omega) (by omega)
  omega

end
end Erdos571
