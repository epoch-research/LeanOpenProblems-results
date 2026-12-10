import Mathlib

/-! Filling a forest of overlapping tags by a continuous map to the geometric
one-skeleton of a simplex. The construction below works for all finite trees,
using a single leaf-fold recursion. -/

namespace HN.ForestFill
noncomputable section
open Finset Set SimpleGraph
open scoped BigOperators
universe u
variable {V : Type u} [Fintype V]

abbrev Δ (V : Type u) [Fintype V] := ↥(stdSimplex ℝ V)

/-- The support of the barycentric vector is a clique of `G`. For trees this
is exactly a vertex or a point on one edge. -/
def Carried (G : SimpleGraph V) (x : Δ V) : Prop :=
  ∀ ⦃i j : V⦄, i ≠ j → x i ≠ 0 → x j ≠ 0 → G.Adj i j

def Retractible (G : SimpleGraph V) : Prop :=
  ∃ r : Δ V → Δ V, Continuous r ∧
    (∀ x, Carried G (r x)) ∧ ∀ x, Carried G x → r x = x

private lemma coord_cont (i : V) : Continuous (fun x : Δ V => x i) :=
  (continuous_apply i).comp continuous_subtype_val

/-- Remaining vertices after peeling the leaf `v`. -/
private abbrev Rem (v : V) := {z : V // z ≠ v}

private def folded [DecidableEq V] (v : V) (p : Rem v) (x : Δ V) : Δ (Rem v) :=
  ⟨fun a => x a.1 + if a = p then x v else 0, by
    constructor
    · intro a
      have h₁ := stdSimplex.zero_le x a.1; have h₂ := stdSimplex.zero_le x v
      change 0 ≤ x a.val + _
      split_ifs <;> linarith
    · have h := Fintype.sum_eq_add_sum_subtype_ne (x : V → ℝ) v
      simp [Finset.sum_add_distrib, ← h, add_comm]⟩

private lemma cont_folded [DecidableEq V] (v : V) (p : Rem v) : Continuous (folded v p) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  change Continuous (fun x : Δ V => x a.1 + if a = p then x v else 0)
  split_ifs
  · exact (coord_cont _).add (coord_cont _)
  · exact (coord_cont _).add continuous_const

private lemma folded_apply [DecidableEq V] {v : V} {p a : Rem v} {x : Δ V} :
  folded v p x a = x a.1 + if a = p then x v else 0 := rfl

/-- Formula to add back a leaf of weight `t`. `y` is carried by an edge of the
smaller tree. The centering amount is `m=t*y(p)`; first absorb the neighboring
mass into `p`, then move leftover excess weight onto the leaf. -/
private def liftCoef [DecidableEq V] {v : V} (p : Rem v) (y : Δ (Rem v)) (t : ℝ) (j : V) : ℝ :=
 let m := t * y p
 let z : Rem v → ℝ := fun q => if q = p then 0 else max (y q - m) 0
 let zₗ := max (m + y p - 1) 0
 if hj : j = v then zₗ else
   if j = p.val then 1 - zₗ - ∑ q, z q else z ⟨j,hj⟩

private lemma sum_skip {v : V} [DecidableEq V] (p : Rem v) (h : Rem v → ℝ) :
   (∑ q : Rem v, if q = p then 0 else h q) + h p = ∑ q, h q := by
  rw [Fintype.sum_eq_add_sum_subtype_ne h p]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun q => if q = p then (0:ℝ) else h q) p]
  simpa [add_comm] using Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => if_neg i.property)

private lemma liftCoef_nonneg [DecidableEq V] {v : V} (p : Rem v) (y : Δ (Rem v)) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (j : V) : 0 ≤ liftCoef p y t j := by
  unfold liftCoef
  dsimp only
  split_ifs with hj hp h
  all_goals try positivity
  have hm₀ : 0 ≤ t * y p := mul_nonneg ht (stdSimplex.zero_le y p)
  have hm₁ : t * y p ≤ (1 : ℝ) := mul_le_one₀ ht' (stdSimplex.zero_le y p) (stdSimplex.le_one y p)
  have hs : (∑ q : Rem v, if q = p then 0 else max (y q - t * y p) 0) ≤ 1 - y p := by
    have hsum := sum_skip p (y : Rem v → ℝ)
    rw [stdSimplex.sum_eq_one y] at hsum
    calc
      _ ≤ ∑ q : Rem v, if q = p then 0 else y q := by
        apply Finset.sum_le_sum
        intro q _
        split_ifs <;> first | rfl | exact max_le (by linarith) (stdSimplex.zero_le y q)
      _ = _ := by linarith
  have hx : max (t * y p + y p - 1) 0 ≤ y p := max_le (by linarith) (stdSimplex.zero_le y _)
  linarith


private lemma liftCoef_leaf [DecidableEq V] {v : V} (p : Rem v) (y : Δ (Rem v)) (t : ℝ) :
    liftCoef p y t v = max (t * y p + y p - 1) 0 := by simp [liftCoef]

private lemma liftCoef_parent [DecidableEq V] {v : V} (p : Rem v) (y : Δ (Rem v)) (t : ℝ) :
    liftCoef p y t p.val = 1 - max (t * y p + y p - 1) 0 -
      ∑ q : Rem v, (if q = p then 0 else max (y q - t * y p) 0) := by
  simp [liftCoef, p.property]

private lemma liftCoef_other [DecidableEq V] {v : V} (p : Rem v) (y : Δ (Rem v)) (t : ℝ)
    (q : Rem v) (h : q ≠ p) :
    liftCoef p y t q.val = max (y q - t * y p) 0 := by
  simp [liftCoef, q.property, h, show q.val ≠ p.val from fun e => h (Subtype.ext e)]

private lemma liftCoef_sum [DecidableEq V] {v : V} (p : Rem v) (y : Δ (Rem v)) (t : ℝ) :
    ∑ q : V, liftCoef p y t q = 1 := by
  let z : Rem v → ℝ := fun q => if q = p then 0 else max (y q - t * y p) 0
  rw [Fintype.sum_eq_add_sum_subtype_ne _ v, liftCoef_leaf]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun q : Rem v => liftCoef p y t q.val) p]
  rw [liftCoef_parent]
  change _ + (1 - _ - ∑ q, z q + _) = 1
  rw [Fintype.sum_eq_add_sum_subtype_ne z p]
  have hzero : z p = 0 := by simp [z]
  rw [hzero]
  have hrest : (∑ q : {q : Rem v // q ≠ p}, liftCoef p y t q.val.val) =
      ∑ q : {q : Rem v // q ≠ p}, z q.val := Finset.sum_congr rfl (by
    intro q _
    simp [z, q.property, liftCoef_other _ _ _ _ q.property])
  rw [hrest]; ring

private def lifted [DecidableEq V] {v : V} (p : Rem v) (y : Δ (Rem v)) (t : Set.Icc (0:ℝ) 1) :
    Δ V := ⟨liftCoef p y t.val, by
    exact ⟨liftCoef_nonneg p y t.property.1 t.property.2, liftCoef_sum p y _⟩⟩

private lemma cont_liftCoef [DecidableEq V] {v : V} (p : Rem v) (j : V) :
    Continuous (fun a : Δ (Rem v) × Set.Icc (0:ℝ) 1 => liftCoef p a.1 a.2 j) := by
  have hc (i : Rem v) : Continuous (fun a : Δ (Rem v) × Set.Icc (0:ℝ) 1 => a.1 i) :=
    (coord_cont i).comp continuous_fst
  have ht : Continuous (fun a : Δ (Rem v) × Set.Icc (0:ℝ) 1 => a.2.val) :=
    continuous_subtype_val.comp continuous_snd
  by_cases hj : j = v
  · subst j
    simp_rw [liftCoef_leaf]
    fun_prop
  by_cases h : j = p.val
  · subst j
    simp_rw [liftCoef_parent]
    refine Continuous.sub (by fun_prop) (continuous_finsetSum _ ?_)
    intro q _
    split_ifs <;> fun_prop
  let q : Rem v := ⟨j,hj⟩
  have hq : q ≠ p := fun e => h (congrArg Subtype.val e)
  change Continuous (fun a : Δ (Rem v) × Set.Icc (0:ℝ) 1 => liftCoef p a.1 a.2 q.val)
  simp_rw [liftCoef_other _ _ _ _ hq]
  fun_prop

private lemma liftCoef_parent_zero [DecidableEq V] {v : V} (p : Rem v) (y : Δ (Rem v))
    (t : ℝ) (hy : y p = 0) : liftCoef p y t p.val = 0 := by
  have h:=sum_skip p (y : Rem v → ℝ)
  simp_rw [liftCoef_parent,hy,mul_zero,sub_zero,zero_add,max_eq_left (stdSimplex.zero_le y _)]
  rw [stdSimplex.sum_eq_one y, hy, add_zero] at h
  rw [h]; norm_num

private lemma liftOtherZero [DecidableEq V] {v : V} (p q : Rem v) (hqp : q ≠ p)
    (y : Δ (Rem v)) (t : Set.Icc (0 : ℝ) 1) (hz : y q = 0) :
    (lifted p y t) q.val = 0 := by
  have h₀ : 0 ≤ t.val * y p := mul_nonneg t.property.1 (stdSimplex.zero_le y _)
  change liftCoef _ _ _ _ = 0
  rw [liftCoef_other _ _ _ _ hqp, hz, max_eq_right (by linarith)]

private lemma liftLeafForcesOtherZero [DecidableEq V] {v : V} (p q : Rem v) (hqp : q ≠ p)
    (y : Δ (Rem v)) (t : Set.Icc (0 : ℝ) 1) (hz : (lifted p y t) v ≠ 0) :
    (lifted p y t) q.val = 0 := by
  change liftCoef p y t.val v ≠ 0 at hz
  rw [liftCoef_leaf] at hz
  have hm : 0 < t.val * y p + y p - 1 := lt_of_not_ge (fun e => hz (max_eq_right e))
  have hs := Fintype.sum_eq_add_sum_subtype_ne (y : Rem v → ℝ) p
  have hq' : y q ≤ ∑ a : {z : Rem v // z ≠ p}, y a.val :=
    Finset.single_le_sum (f := fun a : {z : Rem v // z ≠ p} => y a.val)
      (fun a _ => stdSimplex.zero_le y _) (Finset.mem_univ (⟨q,hqp⟩ : {z : Rem v // z ≠ p}))
  rw [stdSimplex.sum_eq_one] at hs
  change liftCoef p y t.val q.val = 0
  rw [liftCoef_other _ _ _ _ hqp, max_eq_right (by linarith)]

private lemma lift_carried [DecidableEq V] (G : SimpleGraph V) {v : V} (p : Rem v)
    (hvp : G.Adj v p.val) (y : Δ (Rem v)) (hy : Carried (G.induce {z | z ≠ v}) y)
    (t : Set.Icc (0 : ℝ) 1) : Carried G (lifted p y t) := by
  have hv (j : V) (hj : j ≠ v) (hj' : j ≠ p.val) (hv' : (lifted p y t) v ≠ 0) :
       (lifted p y t) j = 0 :=
    liftLeafForcesOtherZero p ⟨j,hj⟩ (fun he => hj' (congrArg Subtype.val he)) y t hv'
  have hOld (j : Rem v) (h : (lifted p y t) j.val ≠ 0) : y j ≠ 0 := by
    intro h'
    by_cases hj : j = p
    · subst j; exact h (liftCoef_parent_zero _ _ _ h')
    · exact h (liftOtherZero _ _ hj _ _ h')
  intro i j hij hi hj
  by_cases hiv : i = v
  · subst i; by_cases h : j = p.val
    · rwa [h]
    · exact (hj (hv j hij.symm h hi)).elim
  by_cases hjv : j = v
  · subst j; by_cases h : i = p.val
    · rw [h]; exact hvp.symm
    · exact (hi (hv i hiv h hj)).elim
  exact hy (i:=⟨i,hiv⟩) (j:=⟨j,hjv⟩) (fun e => hij (congrArg Subtype.val e)) (hOld _ hi) (hOld _ hj)


private lemma liftCoef_parent_base [DecidableEq V] {v : V} (p : Rem v) (y : Δ (Rem v)) :
    liftCoef p y 0 p.val = y p := by
  have hsum := sum_skip p (y : Rem v → ℝ)
  rw [stdSimplex.sum_eq_one y] at hsum
  rw [liftCoef_parent]
  simp_rw [zero_mul, zero_add, max_eq_right (sub_nonpos.mpr (stdSimplex.le_one y p)),
    sub_zero, max_eq_left (stdSimplex.zero_le y _)]
  linarith

private lemma fold_lift_fixed [DecidableEq V] (G : SimpleGraph V) {v : V} (p : Rem v)
    (hu : ∀ z, G.Adj v z → z = p.val) (x : Δ V) (hx : Carried G x) :
    Carried (G.induce {z | z ≠ v}) (folded v p x) ∧
    (lifted p (folded v p x) (⟨x v,stdSimplex.zero_le x _,stdSimplex.le_one x _⟩)) = x := by
  by_cases ht : x v = 0
  · have hf (q : Rem v) : folded v p x q = x q.val := by simp [folded_apply, ht]
    refine ⟨fun {i j} hij hi hj => hx (fun e => hij (Subtype.ext e)) (hf i ▸ hi) (hf j ▸ hj), ?_⟩
    apply Subtype.ext; funext j
    change liftCoef p (folded v p x) (x v) j = x j
    rw [ht]
    by_cases hj : j = v
    · subst j; rw [liftCoef_leaf, ht, zero_mul, zero_add,
        max_eq_right (sub_nonpos.mpr (stdSimplex.le_one _ _))]
    by_cases hp : j = p.val
    · subst j; rw [liftCoef_parent_base, hf]
    let q : Rem v := ⟨j,hj⟩
    have he : q ≠ p := fun h => hp (congrArg Subtype.val h)
    change liftCoef p _ 0 q.val = x q.val
    rw [liftCoef_other _ _ _ _ he, hf, zero_mul, sub_zero, max_eq_left (stdSimplex.zero_le x _)]
  · have hz (q : Rem v) (h : q ≠ p) : x q.val = 0 := by
      by_contra hn
      exact h (Subtype.ext (hu q.val (hx q.property.symm ht hn)))
    have hf (q : Rem v) (h : q ≠ p) : folded v p x q = 0 := by
      simp [folded_apply, h, hz q h]
    have hp : folded v p x p = 1 := by
      have h := Fintype.sum_eq_add_sum_subtype_ne (folded v p x : Rem v → ℝ) p
      rw [stdSimplex.sum_eq_one, Finset.sum_eq_zero (fun (q : {q : Rem v // q ≠ p}) _ =>
        hf q.val q.property),add_zero] at h
      exact h.symm
    have hvp : x p.val + x v = 1 := by simpa [folded_apply] using hp
    refine ⟨?_,?_⟩
    · intro i j h h₁ h₂
      have hi : i = p := by_contra (fun hi => h₁ (hf i hi))
      have hj : j = p := by_contra (fun hj => h₂ (hf j hj))
      exact (h (hi.trans hj.symm)).elim
    · apply Subtype.ext; funext j
      change liftCoef p (folded v p x) (x v) j = x j
      by_cases hj : j = v
      · subst j
        simp [liftCoef_leaf, hp]
      by_cases h : j = p.val
      · subst j
        rw [liftCoef_parent, hp, Finset.sum_eq_zero]
        · simp; linarith
        · intro a _
          split_ifs with h
          · rfl
          · simp [hf a h]
      let q : Rem v := ⟨j,hj⟩
      have he : q ≠ p := fun h' => h (congrArg Subtype.val h')
      change liftCoef p _ _ q.val = x q.val
      simp [liftCoef_other _ _ _ _ he, hf q he, hz q he, hp, stdSimplex.zero_le]

private theorem retractible_of_leaf [DecidableEq V] (G : SimpleGraph V) (v : V) (p : Rem v)
    (hadj : G.Adj v p.val) (hu : ∀ z, G.Adj v z → z = p.val)
    (ih : Retractible (G.induce {z | z ≠ v})) : Retractible G := by
  obtain ⟨g,hg,gcar,gfix⟩ := ih
  let r (x : Δ V) := g (folded v p x)
  let t (x : Δ V) : Set.Icc (0:ℝ) 1 := ⟨x v,stdSimplex.zero_le _ _,stdSimplex.le_one _ _⟩
  have hr : Continuous r := hg.comp (cont_folded _ _)
  have ht : Continuous t := (coord_cont v).subtype_mk _
  refine ⟨fun x => lifted p (r x) (t x), ?_, fun x => lift_carried G p hadj _ (gcar _) _, ?_⟩
  · apply Continuous.subtype_mk
    refine continuous_pi (fun j => (cont_liftCoef p j).comp (hr.prodMk ht))
  · intro x hx
    have h := fold_lift_fixed G p hu x hx
    change lifted p (g (folded v p x)) (t x) = x
    rw [gfix _ h.1]; exact h.2

private theorem tree_retraction_aux (n : ℕ) (V : Type u) [Fintype V] (hn : Fintype.card V = n)
    (G : SimpleGraph V) (hG : G.IsTree) : Retractible G := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V with
    | inl h =>
      exact ⟨id, continuous_id, fun x i j hij => (hij (Subsingleton.elim _ _)).elim,
        fun _ _ => rfl⟩
    | inr h =>
      obtain ⟨v,hv⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨p,hp,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      have hpv : p ≠ v := hp.ne.symm
      have hT : (G.induce {v}ᶜ).IsTree :=
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv,hG.isAcyclic.induce _⟩
      have hT' : (G.induce {z | z ≠ v}).IsTree := hT
      have hl : Fintype.card (Rem v) < n := hn ▸ Fintype.card_subtype_lt (x:=v) (p := (· ≠ v)) (by simp)
      have t := ih _ hl (Rem v) rfl _ hT'
      exact retractible_of_leaf G v ⟨p,hpv⟩ hp hu t

/-- On the standard simplex of its finite vertex set, the edge realization of
a tree admits a continuous retraction. -/
theorem tree_retraction (G : SimpleGraph V) (hG : G.IsTree) : Retractible G :=
  tree_retraction_aux (Fintype.card V) _ rfl G hG

/-- On any finite palette, an acyclic overlap graph admits a continuous
simplex endomorphism taking values only on a spanning tree and fixing points
carried by the original overlap graph. -/
theorem forest_retraction [Nonempty V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ T : SimpleGraph V, G ≤ T ∧ T.IsTree ∧ ∃ r : Δ V → Δ V, Continuous r ∧
      (∀ x, Carried T (r x)) ∧ ∀ x, Carried G x → r x = x := by
  obtain ⟨T,hGT,-,hT⟩ := (connected_top (V:=V)).exists_isTree_le_of_le_of_isAcyclic
    (H:=G) le_top hG
  have ⟨r,hr,hc,hfix⟩ := tree_retraction T hT
  exact ⟨T,hGT,hT,r,hr,hc,fun x hx => hfix x (fun {_ _} hij hi hj => hGT (hx hij hi hj))⟩


/-- A tree-carried barycentric vector uses at most two tags. -/
theorem exists_two_tags [Nonempty V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {x : Δ V} (hx : Carried G x) : ∃ a b : V, ∀ j, x j ≠ 0 → j = a ∨ j = b := by
  classical
  have ha : ∃ a, x a ≠ 0 := by
    by_contra! hz
    have hs := stdSimplex.sum_eq_one x
    simp [hz] at hs
  obtain ⟨a,ha⟩ := ha
  by_cases hb : ∃ b : V, b ≠ a ∧ x b ≠ 0
  · obtain ⟨b,hba,hb⟩ := hb
    refine ⟨a,b,fun j hj => ?_⟩
    by_contra! hn
    let s : Finset V := {a,b,j}
    have h : G.IsClique (s : Set V) := by
      intro k hk l hl hkl
      have hs (i : V) (hi : i ∈ s) : x i ≠ 0 := by
        simp [s] at hi
        obtain rfl | rfl | rfl := hi <;> assumption
      exact hx hkl (hs _ hk) (hs _ hl)
    apply (hG.cliqueFree (n:=3) le_rfl s)
    exact ⟨h, by simp [s,hba.symm,hn.1.symm,hn.2.symm]⟩
  · exact ⟨a,a,fun j hj => Or.inl (by_contra (fun h => hb ⟨j,h,hj⟩))⟩

/-- `forest_fill` is the patch-filling API: inside a patch one may retract
its arbitrary barycentric partition to one using at most two of the patch's
tags, fixing the old partition wherever its support is carried by `G`. -/
theorem forest_fill [Nonempty V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ r : Δ V → Δ V, Continuous r ∧
      (∀ x, ∃ a b : V, ∀ j, r x j ≠ 0 → j = a ∨ j = b) ∧
      ∀ x, Carried G x → r x = x := by
  obtain ⟨T,-,hT,r,hr,hc,hf⟩ := forest_retraction G hG
  exact ⟨r,hr,fun x => exists_two_tags hT.isAcyclic (hc x),hf⟩

end
end HN.ForestFill
