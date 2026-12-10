import Submission.TreeWeights

/-! Positive telescoping identities for rooted and unrooted tree sums. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Classical
open Finset MvPowerSeries SimpleGraph

namespace Series548
universe u v
variable {A : Type u} {V : Type v} [Fintype A] [Fintype V]

abbrev massD (T : SimpleGraph A) (G : SimpleGraph V) (d : A → ℕ) := mass T G (nodeWeight G d)

theorem inc_weight (G : SimpleGraph V) (a : A) (f : A → V) (d d' : A → ℕ)
    (hd : ∀ i, d' i = d i + if i=a then 1 else 0) :
    weight f (nodeWeight G d') = weight f (nodeWeight G d) * skips G (f a) := by
  have hh : ∀ i, nodeWeight G d' i (f i) = nodeWeight G d i (f i) *
      (if i=a then skips G (f a) else 1) := by
    intro i
    by_cases hi : i=a <;> simp_all [nodeWeight, pow_succ, mul_assoc, hd]
  simp only [weight, hh, prod_mul_distrib, Finset.prod_ite_eq', mem_univ, if_true]

/-- Peeling a leaf separates the mass of the smaller tree into a continuing and a stopped part. -/
theorem mass_step {T : SimpleGraph A} {G : SimpleGraph V} {v p : A} (hvp : T.Adj v p)
    (hu : ∀a,T.Adj v a → a=p) (d : A → ℕ) (d₀ : Rest v → ℕ)
    (hdv : d v = 0) (hdelta : ∀ a : Rest v, d a.val = d₀ a + if a.val=p then 1 else 0) :
    allWords V * massD T G d +
      (∑ f : Del T v →g G, weight f (nodeWeight G d₀) * skips G (f ⟨p,hvp.ne.symm⟩)) =
    allWords V * massD (Del T v) G d₀ := by
  let q : Rest v := ⟨p,hvp.ne.symm⟩
  let P := allWords V
  have he (f : Del T v →g G) : weight f (fun a x ↦ nodeWeight G d a.val x) =
      weight f (nodeWeight G d₀) * skips G (f q) := by
    apply inc_weight G q f d₀ (fun a ↦ d a.val)
    intro a
    rw [hdelta, Subtype.ext_iff]
  rw [massD, mass_leaf hvp hu, mul_sum]
  unfold massD mass
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr (by ext; simp) fun f _ ↦ ?_
  rw [he]
  simp only [nodeWeight, hdv, pow_zero, mul_one]
  change P * ((weight f _ * skips G (f q)) * nexts G (f q)) +
    weight f _ * skips G (f q) = P * weight f _
  calc _ = weight f (nodeWeight G d₀) * (P * skips G (f q) * nexts G (f q) + skips G (f q)) := by ring
       _ = _ := by rw [words_step]; ring

/-- On a rooted tree the exponent counts the children of each node. -/
theorem rt_delta {T : SimpleGraph A} {v p r : A} (hr : v ≠ r) (hvp : T.Adj v p)
    (hu : ∀a,T.Adj v a → a=p) (ht : T.IsTree) (a : Rest v) :
    dRt T r a.val = dRt (Del T v) ⟨r,hr.symm⟩ a + if a.val=p then 1 else 0 := by
  simp only [dRt, deg0_leaf hvp hu]
  by_cases har : a.val=r
  · have har' : a = ⟨r,hr.symm⟩ := Subtype.ext har
    simp only [if_pos har, if_pos har', Nat.sub_zero]
  · have har' : a ≠ ⟨r,hr.symm⟩ := fun h ↦ har (congrArg Subtype.val h)
    simp only [if_neg har, if_neg har']
    have hc := ht.connected.induce_compl_singleton_of_degree_eq_one
        (degree_eq_one_iff_existsUnique_adj.mpr ⟨p,hvp,hu⟩)
    have hh := (hc.preconnected a ⟨r,hr.symm⟩).degree_pos_left har'
    have hpos : 0 < deg0 (Del T v) a := by rwa [deg0_eq]
    omega

def homSingle {T : SimpleGraph A} (G : SimpleGraph V) [Subsingleton A] (r : A) : (T →g G) ≃ V where
  toFun f := f r
  invFun u := ⟨fun _ ↦ u, fun {a b} h ↦ (h.ne (Subsingleton.elim a b)).elim⟩
  left_inv f := by ext a; exact congrArg f (Subsingleton.elim r a)
  right_inv _ := rfl

theorem mass_single {T : SimpleGraph A} (G : SimpleGraph V) [Subsingleton A] (r : A)
    (d : A → ℕ) (hd : d r = 0) : massD T G d = letters univ := by
  letI : Unique A := uniqueOfSubsingleton r
  apply Fintype.sum_equiv (homSingle G r)
  intro f
  change (∏ a, X (f a) * skips G (f a) ^ d a) = X (f r)
  rw [Fintype.prod_unique]; change X (f r) * skips G (f r) ^ d r = X (f r)
  simp [hd]

/-- The stopped series at an arbitrary designated root is coefficientwise bounded by the
series of all words. -/
theorem root_bound (G : SimpleGraph V) (s : Finset V) : ∀ (m : ℕ) (A : Type u) [Fintype A]
    (T : SimpleGraph A), T.IsTree → Fintype.card A=m → ∀ r,
    square s (allWords V * massD T G (dRt T r)) ≤ square s (allWords V) := by
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => _
  intro A _ T ht hm r
  cases subsingleton_or_nontrivial A with
  | inl hs =>
    have htop : T.degree r = 0 := by
      apply Nat.eq_zero_of_not_pos
      rintro h
      obtain ⟨w,hw⟩ := (T.degree_pos_iff_exists_adj r).mp h
      exact hw.ne (Subsingleton.elim r w)
    rw [mass_single G r _ (by simp [dRt,deg0_eq,htop]), mul_comm]
    have hh := congrArg (square s) (words_eq (univ : Finset V))
    change square s (allWords V) = _ at hh
    simp only [map_add] at hh
    exact hh.ge.trans' (Nat.le_add_left _ _)
  | inr hnt =>
    obtain ⟨a,b,hab,ha,hb⟩ := ht.exists_ne_and_degree_eq_one
    obtain ⟨v,hvr,hv⟩ : ∃v, v≠r ∧ T.degree v = 1 := by
      by_cases hr : a=r
      · subst a; exact ⟨b,hab.symm,hb⟩
      · exact ⟨a,hr,ha⟩
    obtain ⟨p,hvp,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let R : Rest v := ⟨r,hvr.symm⟩
    have hc : (Del T v).IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,
      ht.isAcyclic.induce _⟩
    have hs : Fintype.card (Rest v) = m-1 := by
      dsimp only [Rest]; rw [Fintype.card_compl_set]; simp [hm]
    have hm2 : 2 ≤ m := by rw [← hm]; exact Fintype.one_lt_card_iff_nontrivial.mpr hnt
    have small := ih (m-1) (by omega) _ (Del T v) hc hs R
    have step := mass_step hvp hu (G:=G) (dRt T r) (dRt (Del T v) R)
      (by simp [dRt,deg0_eq,hvr,hv]) (rt_delta hvr hvp hu ht)
    have hh := congrArg (square s) step
    simp only [map_add] at hh
    omega

end Series548
