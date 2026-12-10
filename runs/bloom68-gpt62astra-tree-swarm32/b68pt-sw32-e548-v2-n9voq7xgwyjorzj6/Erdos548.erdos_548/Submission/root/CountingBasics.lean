import FormalConjecturesUtil

/-! # Weights on partial embeddings

Weights are stored on full maps but depend only on the coordinates so far chosen.
The normalization in `mass` clears all denominators coming from uniform averaging
on the unused coordinates.
-/

open Finset Function SimpleGraph
namespace Erdos548.Count

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]

abbrev Wt (U V : Type*) := (U → V) → ℚ

def On (s : Finset U) (w : Wt U V) := ∀ f g, (∀ i ∈ s, f i = g i) → w f = w g

def marginal (x : U) (w : Wt U V) (f : U → V) : ℚ := ∑ v, w (update f x v)

def mass (s : Finset U) (w : Wt U V) : ℚ := (Fintype.card V : ℚ) ^ s.card * ∑ f, w f

def oneLoss (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] : ℚ :=
  (Fintype.card (U → V) : ℚ) * Fintype.card V

private def swapCoord (x : U) : (U → V) × V ≃ (U → V) × V where
  toFun p := (update p.1 x p.2, p.1 x)
  invFun p := (update p.1 x p.2, p.1 x)
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

theorem mass_insert {s : Finset U} {x : U} (hx : x ∉ s) (w : Wt U V) :
    mass (insert x s) w = mass s (marginal x w) := by
  have h := (swapCoord (V := V) x).sum_comp fun p ↦ w p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change ∑ f : U → V, (∑ v : V, w (update f x v)) = _ at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  simp only [mass, marginal, h, card_insert_of_notMem hx, pow_succ]
  rw [← Finset.mul_sum]; ring

theorem mass_mono {s : Finset U} {p q : Wt U V} (h : ∀ f, p f ≤ q f) : mass s p ≤ mass s q := by
  apply mul_le_mul_of_nonneg_left (sum_le_sum fun f _ ↦ h f); positivity

theorem mass_add (s : Finset U) (p q : Wt U V) :
    mass s (fun f ↦ p f + q f) = mass s p + mass s q := by simp [mass, sum_add_distrib, mul_add]

theorem mass_sub (s : Finset U) (p q : Wt U V) :
    mass s (fun f ↦ p f - q f) = mass s p - mass s q := by simp [mass, mul_sub]

def ExtendsAt (x : U) (p q : Wt U V) := ∀ f v, marginal x q f + q (update f x v) ≤ p f

structure Good (T : SimpleGraph U) (G : SimpleGraph V) (s : Finset U) (w : Wt U V) : Prop where
  dep : On s w
  nonneg : ∀ f, 0 ≤ w f
  inj : ∀ f, 0 < w f → Set.InjOn f (s : Set U)
  hom : ∀ f, 0 < w f → ∀ u ∈ s, ∀ v ∈ s, T.Adj u v → G.Adj (f u) (f v)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def rootW (r : U) (f : U → V) : ℚ := G.degree (f r) + 1

def edgeW (r s : U) (f : U → V) : ℚ := if G.Adj (f r) (f s) then 1 else 0

theorem good_root (T : SimpleGraph U) (r : U) : Good T G {r} (rootW G r) where
  dep f g h := by exact congrArg (fun x : V ↦ (G.degree x : ℚ) + 1) (h r (mem_singleton_self _))
  nonneg f := by unfold rootW; positivity
  inj _ _ := by simp
  hom f _ u hu v hv h := by simp_all

theorem edgeW_swap (r s : U) : edgeW G r s = edgeW G s r := by
  ext f; simp [edgeW, G.adj_comm (f r) (f s)]

theorem good_edge (T : SimpleGraph U) (r s : U) : Good T G {r,s} (edgeW G r s) where
  dep f g h := by simp [edgeW,h r (by simp),h s (by simp)]
  nonneg f := by unfold edgeW; split <;> norm_num
  inj f hf := by
    have ha : G.Adj (f r) (f s) := by by_contra h; simp [edgeW, h] at hf
    intro a ba b bb h
    simp only [mem_coe, mem_insert, mem_singleton] at ba bb
    rcases ba with rfl | rfl <;> rcases bb with rfl | rfl <;> first | rfl | exact (ha.ne h).elim | exact (ha.ne h.symm).elim
  hom f hf u hu v hv hh := by
    have ha : G.Adj (f r) (f s) := by by_contra h; simp [edgeW,h] at hf
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact ha | exact ha.symm | exact (hh.ne rfl).elim

private lemma sum_nb (x : V) : (∑ y, (if G.Adj x y then (1:ℚ) else 0)) = (G.degree x : ℚ) := by
  rw [sum_boole]; congr 1
  rw [← G.card_neighborFinset_eq_degree]; congr; ext; simp

theorem edgeW_marginal {r s : U} (hrs : r ≠ s) (f : U → V) :
    marginal s (edgeW G r s) f = G.degree (f r) := by
  simpa [marginal, edgeW,update_of_ne hrs] using sum_nb G (f r)

theorem root_extends {r s : U} (hrs : r ≠ s) : ExtendsAt s (rootW G r) (edgeW G r s) := by
  intro f v; rw [edgeW_marginal G hrs]; simp [rootW,edgeW]; split <;> linarith

theorem mass_rootW (r : U) : mass {r} (rootW G r) =
    (Fintype.card (U→V) : ℚ) * (2 * (G.edgeSet.ncard : ℚ) + Fintype.card V) := by
  rw [show ({r}:Finset U) = insert r ∅ by rfl, mass_insert (notMem_empty r)]
  simp only [mass,card_empty,pow_zero,one_mul,marginal,rootW,update_self, sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul, mul_one]
  have hn : Fintype.card (↑G.edgeSet) = G.edgeSet.ncard := by rw [Set.ncard_eq_toFinset_card']; simp
  have he := G.sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card,hn] at he
  have he' : (∑ v, (G.degree v : ℚ)) = 2 * (G.edgeSet.ncard : ℚ) := by exact_mod_cast he
  have hd : ∀ (f : U → V) (v : V), (G.degree (update f r v r) : ℚ) = G.degree v :=
    fun f v ↦ congrArg (fun x : V ↦ (G.degree x : ℚ)) (update_self r v f)
  simp only [hd, he', sum_const,card_univ,nsmul_eq_mul]; ring

theorem edge_loss {r s : U} (hrs : r ≠ s) :
    mass {r} (rootW G r) - mass (insert s {r}) (edgeW G r s) ≤ oneLoss U V := by
  rw [mass_insert (by simpa using Ne.symm hrs)]
  simp only [mass, card_singleton,pow_one,edgeW_marginal G hrs,rootW,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one, oneLoss]; linarith

inductive Cert (T : SimpleGraph U) (G : SimpleGraph V) [DecidableRel G.Adj] (r : U) :
    Finset U → Wt U V → Prop
  | root : Cert T G r {r} (rootW G r)
  | snoc {s p} (hc : Cert T G r s p) (u) (hu : u ∉ s) (q) (hg : Good T G (insert u s) q)
      (hcap : ExtendsAt u p q) (hloss : mass s p - mass (insert u s) q ≤ oneLoss U V) :
      Cert T G r (insert u s) q

end Erdos548.Count
