import FormalConjecturesUtil

/-!
# Splitting finite point–hyperplane incidences

We move only constant terms. For fixed normals, each subfamily with a non-surjective
normal map rules out just one **proper linear subspace** of the space of constants.
Avoiding these subspaces makes every subfamily that actually meets transverse; in
particular at most `d` indexed forms vanish anywhere, even counting repeated input rows.

`exists_pair_perturbation_with_simplex` is the bounded version: the two copies have the
signs specified by `PairPerturbation.signs`, and the `d+1` extra simplex walls participate
in the *same* transversality guarantee. `chamberAt_with_simplex` identifies the resulting
chambers inside the simplex as intersections with the original strict sign chambers.
-/

namespace Erdos1083.DualSimplex10.Upstream.Cut20

open Set Function
open scoped BigOperators


abbrev E (d : ℕ) := Fin d → ℝ


abbrev Form (d : ℕ) := E d × ℝ

variable {d : ℕ} {ι κ : Type*}


def eval (f : Form d) (x : E d) : ℝ := dotProduct f.1 x + f.2






noncomputable def normalMap (a : ι → E d) (s : Finset ι) : E d →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi fun i : s => dotProductBilin ℝ ℝ (a i)



def Transverse (F : ι → Form d) : Prop :=
  ∀ (x : E d) (s : Finset ι), (∀ i ∈ s, eval (F i) x = 0) →
    Surjective (normalMap (fun i => (F i).1) s)

























theorem dense_transverse_offsets [Finite ι] (a : ι → E d) :
    Dense {b : ι → ℝ | Transverse (fun i => (a i, b i))} := by
  classical
  let _ := Fintype.ofFinite ι
  let J := {s : Finset ι // ¬ Surjective (normalMap a s)}
  let res (j : J) := LinearMap.funLeft ℝ ℝ (Subtype.val : j.val → ι)
  let bad (j : J) := (LinearMap.range (normalMap a j.val)).comap (res j)
  have proper (j : J) : bad j ≠ ⊤ := by
    intro he
    apply j.property
    intro v
    obtain ⟨b, hb⟩ := LinearMap.funLeft_surjective_of_injective ℝ ℝ _
      (Subtype.val_injective (p := fun i => i ∈ j.val)) v
    have hm : b ∈ bad j := he ▸ Submodule.mem_top
    change res j b ∈ LinearMap.range (normalMap a j.val) at hm
    exact hb ▸ hm
  let good (j : J) := (bad j : Set (ι → ℝ))ᶜ
  have hopen (j : J) : IsOpen (good j) := (bad j).closed_of_finiteDimensional.isOpen_compl
  have hdense (j : J) : Dense (good j) := by
    apply interior_eq_empty_iff_dense_compl.mp
    apply Set.not_nonempty_iff_eq_empty.mp
    exact fun hn => proper j ((bad j).eq_top_of_nonempty_interior' hn)
  apply (dense_iInter_of_isOpen hopen hdense).mono
  intro b hb x s hx
  by_contra h
  let j : J := ⟨s, h⟩
  apply (Set.mem_iInter.mp hb j : b ∉ bad j)
  refine ⟨-x, ?_⟩
  funext i
  change dotProduct (a i.val) (-x) = b i.val
  rw [dotProduct_neg]
  exact neg_eq_of_add_eq_zero_right (hx i.val i.property)


theorem exists_transverse_offsets [Finite ι] (a : ι → E d) (U : ι → Set ℝ)
    (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) :
    ∃ b : ι → ℝ, (∀ i, b i ∈ U i) ∧ Transverse (fun i => (a i, b i)) := by
  classical
  choose u hu using hn
  obtain ⟨b, hb, hU⟩ := (dense_transverse_offsets a).exists_mem_open
    (isOpen_set_pi Set.finite_univ (fun i _ => ho i)) ⟨u, fun i _ => hu i⟩
  exact ⟨b, fun i => hU i trivial, hb⟩




structure PairPerturbation (X : Finset (E d)) (y : ι → Form d) (ε : ℝ)
    (p : ι × Bool → Form d) : Prop where
  normal : ∀ i k, (p (i, k)).1 = (y i).1
  offsets : ∀ i, (p (i, false)).2 ∈ Ioo ((y i).2 - ε) (y i).2 ∧
    (p (i, true)).2 ∈ Ioo (y i).2 ((y i).2 + ε)
  negative : ∀ x ∈ X, ∀ i, eval (y i) x < 0 → ∀ k, eval (p (i, k)) x < 0
  positive : ∀ x ∈ X, ∀ i, 0 < eval (y i) x → ∀ k, 0 < eval (p (i, k)) x

variable {X : Finset (E d)} {y : ι → Form d} {ε : ℝ} {p : ι × Bool → Form d}



theorem PairPerturbation.straddles_of_zero (h : PairPerturbation X y ε p) (i : ι) (x : E d)
    (hz : eval (y i) x = 0) : eval (p (i, false)) x < 0 ∧ 0 < eval (p (i, true)) x := by
  simpa only [eval, h.normal, ← hz, add_lt_add_iff_left] using
    And.intro (h.offsets i).1.2 (h.offsets i).2.1



theorem PairPerturbation.signs (h : PairPerturbation X y ε p) {x : E d} (hx : x ∈ X) (i : ι) :
    (∀ k, eval (p (i, k)) x ≠ 0) ∧
    (eval (p (i, false)) x * eval (p (i, true)) x < 0 ↔ eval (y i) x = 0) ∧
    (0 < eval (p (i, false)) x * eval (p (i, true)) x ↔ eval (y i) x ≠ 0) := by
  rcases lt_trichotomy (eval (y i) x) 0 with hn | hz | hp
  · have hh := h.negative x hx i hn
    have hm := mul_pos_of_neg_of_neg (hh false) (hh true)
    exact ⟨fun k => (hh k).ne, by simp [hn.ne, hm.not_gt], by simp [hn.ne, hm]⟩
  · obtain ⟨hl, hu⟩ := h.straddles_of_zero i x hz
    have hm := mul_neg_of_neg_of_pos hl hu
    exact ⟨fun k => by cases k; exact hl.ne; exact hu.ne', by simp [hz, hm],
      by simp [hz, hm.not_gt]⟩
  · have hh := h.positive x hx i hp
    have hm := mul_pos (hh false) (hh true)
    exact ⟨fun k => (hh k).ne', by simp [hp.ne', hm.not_gt], by simp [hp.ne', hm]⟩


private theorem exists_pair_windows [Finite ι] (X : Finset (E d)) (y : ι → Form d) {ε : ℝ}
    (hε : 0 < ε) : ∃ U : ι × Bool → Set ℝ, (∀ j, IsOpen (U j)) ∧
      (∀ j, (U j).Nonempty) ∧ ∀ b : ι × Bool → ℝ, (∀ j, b j ∈ U j) →
        PairPerturbation X y ε (fun j => ((y j.1).1, b j)) := by
  classical
  let J := {j : ι × X // eval (y j.1) j.2 ≠ 0}
  obtain ⟨δ, hδ, hgap⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : J => (0 : ℝ))
    (y := fun j : J => |eval (y j.val.1) j.val.2|) fun j => abs_pos.mpr j.property
  let r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  have hrε : r ≤ ε := min_le_right ..
  have hsmall (i : ι) (x : E d) (hx : x ∈ X) (hn : eval (y i) x ≠ 0) :
      r < |eval (y i) x| := by
    apply (min_le_left δ ε).trans_lt
    simpa only [zero_add] using hgap ⟨(i, ⟨x, hx⟩), hn⟩
  let U (j : ι × Bool) := if j.2 then Ioo (y j.1).2 ((y j.1).2 + r)
                           else Ioo ((y j.1).2 - r) (y j.1).2
  refine ⟨U, ?_, ?_, ?_⟩
  · rintro ⟨i, k⟩; cases k <;> exact isOpen_Ioo
  · rintro ⟨i, k⟩; cases k
    · exact exists_between (show (y i).2 - r < (y i).2 by linarith)
    · exact exists_between (show (y i).2 < (y i).2 + r by linarith)
  · intro b hb
    have hl (i) : b (i, false) ∈ Ioo ((y i).2 - r) (y i).2 := hb (i, false)
    have hu (i) : b (i, true) ∈ Ioo (y i).2 ((y i).2 + r) := hb (i, true)
    have near (i) (k : Bool) : b (i, k) ∈ Ioo ((y i).2 - r) ((y i).2 + r) := by
      cases k
      · exact ⟨(hl i).1, (hl i).2.trans (lt_add_of_pos_right _ hr)⟩
      · exact ⟨(sub_lt_self _ hr).trans (hu i).1, (hu i).2⟩
    refine ⟨fun _ _ => rfl, fun i => ⟨⟨?_, (hl i).2⟩, (hu i).1, ?_⟩, ?_, ?_⟩
    · exact lt_of_le_of_lt (sub_le_sub_left hrε _) (hl i).1
    · exact (hu i).2.trans_le (add_le_add_right hrε _)
    · intro x hx i hn k
      have hg := hsmall i x hx hn.ne
      rw [abs_of_neg hn] at hg
      dsimp only [eval] at hg ⊢
      linarith [(near i k).2]
    · intro x hx i hp k
      have hg := hsmall i x hx hp.ne'
      rw [abs_of_pos hp] at hg
      dsimp only [eval] at hg ⊢
      linarith [(near i k).1]










theorem exists_pair_perturbation_with [Finite ι] [Finite κ] (X : Finset (E d))
    (y : ι → Form d) {ε : ℝ} (hε : 0 < ε) (a : κ → E d) (U : κ → Set ℝ)
    (ho : ∀ j, IsOpen (U j)) (hn : ∀ j, (U j).Nonempty) :
    ∃ (p : ι × Bool → Form d) (c : κ → ℝ), PairPerturbation X y ε p ∧
      (∀ j, c j ∈ U j) ∧ Transverse (Sum.elim p (fun j => (a j, c j))) := by
  obtain ⟨V, hVo, hVn, hV⟩ := exists_pair_windows X y hε
  let A := Sum.elim (fun j : ι × Bool => (y j.1).1) a
  obtain ⟨b, hb, hT⟩ := exists_transverse_offsets A (Sum.elim V U)
    (Sum.rec hVo ho) (Sum.rec hVn hn)
  let p (j : ι × Bool) : Form d := ((y j.1).1, b (.inl j))
  let c (j : κ) := b (.inr j)
  refine ⟨p, c, hV _ (fun j => hb (.inl j)), fun j => hb (.inr j), ?_⟩
  have he : Sum.elim p (fun j => (a j, c j)) = fun j => (A j, b j) := by
    funext j; cases j <;> rfl
  rwa [he]



abbrev Wall (d : ℕ) := Option (Fin d)


def simplexNormal : Wall d → E d
  | none => fun _ => -1
  | some j => Pi.single j 1


def simplexForm (c : Wall d → ℝ) (w : Wall d) : Form d := (simplexNormal w, c w)

@[simp] theorem eval_simplexForm_some (c : Wall d → ℝ) (j : Fin d) (x : E d) :
    eval (simplexForm c (some j)) x = x j + c (some j) := by
  simp [eval, simplexForm, simplexNormal]

@[simp] theorem eval_simplexForm_none (c : Wall d → ℝ) (x : E d) :
    eval (simplexForm c none) x = c none - ∑ j, x j := by
  simp [eval, simplexForm, simplexNormal, dotProduct, sub_eq_add_neg, add_comm]


def openSimplex (c : Wall d → ℝ) : Set (E d) := {x | ∀ w, 0 < eval (simplexForm c w) x}


def closedSimplex (c : Wall d → ℝ) : Set (E d) := {x | ∀ w, 0 ≤ eval (simplexForm c w) x}





theorem openSimplex_subset_closedSimplex (c : Wall d → ℝ) : openSimplex c ⊆ closedSimplex c :=
  fun _ hx w => (hx w).le



theorem isBounded_closedSimplex (c : Wall d → ℝ) : Bornology.IsBounded (closedSimplex c) := by
  let l (j : Fin d) := -c (some j)
  let u (j : Fin d) := c none + ∑ i, c (some i) - c (some j)
  refine (Metric.isBounded_Icc l u).subset ?_
  intro x hx
  have hlo (i : Fin d) : 0 ≤ x i + c (some i) := by
    simpa only [eval_simplexForm_some] using hx (some i)
  have hsum : 0 ≤ c none - ∑ i, x i := by simpa only [eval_simplexForm_none] using hx none
  refine ⟨fun j => ?_, fun j => ?_⟩
  · dsimp only [l]; linarith [hlo j]
  · have h := Finset.single_le_sum (s := Finset.univ) (fun i _ => hlo i) (Finset.mem_univ j)
    rw [Finset.sum_add_distrib] at h
    dsimp only [u]; linarith








def chamberAt (F : κ → Form d) (x : E d) : Set (E d) :=
  {z | ∀ j, 0 < eval (F j) x * eval (F j) z}

theorem mem_chamberAt_self_iff (F : κ → Form d) (x : E d) :
    x ∈ chamberAt F x ↔ ∀ j, eval (F j) x ≠ 0 := by simp [chamberAt, mul_self_pos]















theorem chamberAt_with_simplex (F : κ → Form d) (c : Wall d → ℝ) {x : E d}
    (hx : x ∈ openSimplex c) :
    chamberAt (Sum.elim F (simplexForm c)) x = chamberAt F x ∩ openSimplex c := by
  ext z
  constructor
  · intro hz
    exact ⟨fun i => hz (.inl i), fun w => (mul_pos_iff_of_pos_left (hx w)).mp (hz (.inr w))⟩
  · rintro ⟨hz, hw⟩ (i | w)
    · exact hz i
    · exact mul_pos (hx w) (hw w)



theorem isBounded_chamberAt_with_simplex (F : κ → Form d) (c : Wall d → ℝ) {x : E d}
    (hx : x ∈ openSimplex c) : Bornology.IsBounded (chamberAt (Sum.elim F (simplexForm c)) x) := by
  rw [chamberAt_with_simplex F c hx]
  exact (isBounded_closedSimplex c).subset
    (inter_subset_right.trans (openSimplex_subset_closedSimplex c))





theorem exists_pair_perturbation_with_simplex [Finite ι] (X : Finset (E d)) (y : ι → Form d)
    {ε : ℝ} (hε : 0 < ε) : ∃ (p : ι × Bool → Form d) (c : Wall d → ℝ),
      PairPerturbation X y ε p ∧ Transverse (Sum.elim p (simplexForm c)) ∧
      (0 : E d) ∈ openSimplex c ∧ (X : Set (E d)) ⊆ openSimplex c ∧
      ∀ x ∈ X, x ∈ chamberAt (Sum.elim p (simplexForm c)) x ∧
        Bornology.IsBounded (chamberAt (Sum.elim p (simplexForm c)) x) := by
  classical
  let L (w : Wall d) := ∑ x ∈ X, |dotProduct (simplexNormal w) x|
  obtain ⟨p, c, hp, hc, hT⟩ := exists_pair_perturbation_with X y hε simplexNormal
    (fun w => Ioi (L w)) (fun _ => isOpen_Ioi) (fun w => exists_gt (L w))
  have horig : (0 : E d) ∈ openSimplex c := by
    intro w
    have hL : 0 ≤ L w := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simpa [eval, simplexForm] using hL.trans_lt (hc w)
  have hX : (X : Set (E d)) ⊆ openSimplex c := by
    intro x hx w
    have hle : |dotProduct (simplexNormal w) x| ≤ L w :=
      Finset.single_le_sum (fun z _ => abs_nonneg (dotProduct (simplexNormal w) z)) hx
    have hlt := (neg_le_abs _).trans_lt (hle.trans_lt (hc w))
    change 0 < dotProduct (simplexNormal w) x + c w
    linarith
  refine ⟨p, c, hp, hT, horig, hX, fun x hx => ⟨?_, isBounded_chamberAt_with_simplex p c (hX hx)⟩⟩
  rw [chamberAt_with_simplex p c (hX hx)]
  exact ⟨(mem_chamberAt_self_iff p x).mpr (fun j => (hp.signs hx j.1).1 j.2), hX hx⟩

end Erdos1083.DualSimplex10.Upstream.Cut20
