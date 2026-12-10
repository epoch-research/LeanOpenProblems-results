import Submission.OneSideRoutes713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Finite spine decomposition for the one-sided hereditary bound
Counts are on directed incidences of ordinary vertex sets, which may overlap.
Strength is always measured in the original host (not a later restriction).
-/
namespace Erdos713.Hereditary
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

def nb (G : SimpleGraph V) (s : Finset V) (x : V) := s.filter (G.Adj x)
def mass (G : SimpleGraph V) (s t : Finset V) := ∑ x ∈ s, (nb G t x).card
def cmn (G : SimpleGraph V) (s : Finset V) (x u : V) := (nb G s x).filter (G.Adj u)
def rich (G : SimpleGraph V) (s : Finset V) (k : ℕ) (x : V) :=
  s.filter fun u => k < (cmn G s x u).card

@[simp] theorem mem_nb {G : SimpleGraph V} {s : Finset V} {x y : V} :
    y ∈ nb G s x ↔ y ∈ s ∧ G.Adj x y := mem_filter
@[simp] theorem mem_cmn {G : SimpleGraph V} {s : Finset V} {x u y : V} :
    y ∈ cmn G s x u ↔ (y ∈ s ∧ G.Adj x y) ∧ G.Adj u y := by simp [cmn]
@[simp] theorem mem_rich {G : SimpleGraph V} {s : Finset V} {x u : V} {k : ℕ} :
    u ∈ rich G s k x ↔ u ∈ s ∧ k < (cmn G s x u).card := mem_filter

theorem mass_comm (G : SimpleGraph V) (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass nb
  simp_rw [card_filter]
  rw [sum_comm]; simp_rw [G.adj_comm]

theorem mass_mono (G : SimpleGraph V) {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := by
  apply (sum_le_sum_of_subset (f := fun x => (nb G t x).card) hs).trans
  exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ ht)

theorem mass_le_mul (G : SimpleGraph V) (s t : Finset V) : mass G s t ≤ s.card * t.card := by
  apply (sum_le_sum fun (x : V) (_ : x ∈ s) => card_filter_le t (G.Adj x)).trans
  simp

theorem mass_univ_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    mass G univ univ = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]; apply sum_congr rfl
  intro x _; rw [← G.card_neighborFinset_eq_degree]; apply congrArg card
  ext; simp

theorem sum_cmn (G : SimpleGraph V) (s t : Finset V) (h : V) :
    ∑ u ∈ t, (cmn G s h u).card = mass G (nb G s h) t := by
  unfold cmn mass; simp_rw [card_filter]; rw [sum_comm]; unfold nb
  simp_rw [card_filter, G.adj_comm]

/-- Outside `t` the summands cost at most `k` each. -/
theorem sum_split_le (s t : Finset V) (f : V → ℕ) {k : ℕ} (ht : t ⊆ s)
    (hl : ∀ u ∈ s, u ∉ t → f u ≤ k) : ∑ u ∈ s, f u ≤ ∑ u ∈ t, f u + k*s.card := by
  rw [← sum_sdiff ht, add_comm]; apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _u ∈ s \ t, k := sum_le_sum fun u hu => hl u (mem_sdiff.1 hu).1 (mem_sdiff.1 hu).2
    _ ≤ k*s.card := by simp only [sum_const,smul_eq_mul]; rw [mul_comm]; gcongr; exact sdiff_subset

/-- A clean three-edge walk exists outside any blacklist of cardinality ≤ k.
The blacklist will itself include the spine ends when we use a walk as a page. -/
def Clean (G : SimpleGraph V) (k : ℕ) (x w : V) : Prop := ∀ U : Finset V, U.card ≤ k →
  ∃ a b, a ∉ U ∧ b ∉ U ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b w

theorem clean_symm {G : SimpleGraph V} {k : ℕ} {x w : V} (hc : Clean G k x w) : Clean G k w x := by
  intro U hU; obtain ⟨a,b,ha,hb,hxa,hab,hbw⟩ := hc U hU
  exact ⟨b,a,hb,ha,hbw.symm,hab.symm,hxa.symm⟩

def strong (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj x w := G.Adj x w ∧ Clean G k x w
  symm := ⟨fun _ _ h => ⟨h.1.symm,clean_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def weak (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj x w := G.Adj x w ∧ ¬ Clean G k x w
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun hc => h.2 (clean_symm hc)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem mass_split (G : SimpleGraph V) (k : ℕ) (s t : Finset V) :
    mass (strong G k) s t + mass (weak G k) s t = mass G s t := by
  unfold mass; rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
  convert card_filter_add_card_filter_not (s := nb G t x) (Clean G k x) using 2 <;> apply congrArg card <;>
    ext <;> simp [strong,weak,and_assoc]

/-- At a weak spine, all rich partners on the other side lie in one blacklist. -/
theorem weak_rich (G : SimpleGraph V) (k : ℕ) (s : Finset V) {h x : V} (hx : (weak G k).Adj h x) :
    (nb (weak G k) (rich (weak G k) s k h) x).card ≤ k := by
  obtain ⟨U,hU,hbad⟩ : ∃ U : Finset V, U.card ≤ k ∧ ¬ ∃ a b, a ∉ U ∧ b ∉ U ∧
      G.Adj h a ∧ G.Adj a b ∧ G.Adj b x := by simpa [Clean,not_forall] using hx.2
  apply (card_le_card (t := U) ?_).trans hU
  intro u hu; obtain ⟨hr,hu⟩ := mem_nb.mp hu
  by_contra hnot
  obtain ⟨a,ha,havoid⟩ := exists_mem_notMem_of_card_lt_card (hU.trans_lt (mem_rich.mp hr).2)
  obtain ⟨⟨_,hha⟩,hua⟩ := mem_cmn.mp ha
  exact hbad ⟨a,u,havoid,hnot,hha.1,hua.1.symm,hu.1.symm⟩

private theorem weak_local (G : SimpleGraph V) (k : ℕ) (s : Finset V) (h : V) :
    mass (weak G k) (nb (weak G k) s h) s ≤ 2*k*s.card := by
  let W := weak G k
  let R := rich W s k h
  have low := sum_split_le s R (fun u => (cmn W s h u).card) (filter_subset _ _)
    (k := k) (fun u hu hn => le_of_not_gt fun hc => hn (mem_rich.mpr ⟨hu,hc⟩))
  rw [sum_cmn,sum_cmn] at low
  have high : mass W (nb W s h) R ≤ s.card*k := calc
    _ ≤ ∑ _x ∈ nb W s h, k := sum_le_sum fun _ hx => weak_rich G k s (mem_nb.mp hx).2
    _ ≤ _ := by simp only [sum_const,smul_eq_mul]; gcongr; exact filter_subset _ _
  change mass W (nb W s h) s ≤ _; nlinarith

/-- The weak-spine directed mass cubically normalized, without any regularity
assumption. In particular the unoriented graph costs `O_k(|s|^(3/2))`. -/
theorem weak_mass_sq (G : SimpleGraph V) (k : ℕ) (s : Finset V) :
    (mass (weak G k) s s)^2 ≤ 2*k*s.card^3 := by
  let W := weak G k
  let d := fun x => (nb W s x).card
  have sq : ∑ x ∈ s, d x ^ 2 = ∑ h ∈ s, mass W (nb W s h) s := calc
    _ = ∑ x ∈ s, ∑ _h ∈ nb W s x, d x := by simp [d, sq]
    _ = _ := sum_comm' (by intro x y; simp only [mem_nb,W.adj_comm x y]; tauto)
  have bound : ∑ x ∈ s, d x ^ 2 ≤ 2*k*s.card^2 := calc
    _ = _ := sq
    _ ≤ ∑ _h ∈ s, 2*k*s.card := sum_le_sum fun h _ => weak_local G k s h
    _ = _ := by simp; ring
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => 1 : V → ℕ) d
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  exact cs.trans (by calc
    _ ≤ s.card*(2*k*s.card^2) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring)

end
end Erdos713.Hereditary
