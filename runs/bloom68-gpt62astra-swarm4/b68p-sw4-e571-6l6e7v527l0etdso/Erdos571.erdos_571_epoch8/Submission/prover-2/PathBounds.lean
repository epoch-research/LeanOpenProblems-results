import Submission.PathDefs

/-! Degree bounds for counting oriented simple paths in the coordinate model. -/

namespace Erdos571.PathCount

open Finset Function SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Consecutive vertices of a simple path form another simple path. -/
theorem segment_mem_paths {j : ℕ} {p : Tuple V j} (hp : p ∈ paths G j)
    {s l : ℕ} (h : s + l ≤ j) : segment p s l h ∈ paths G l := by
  obtain ⟨hw, hi⟩ := mem_paths.mp hp
  refine mem_paths.mpr ⟨fun i ↦ hw ⟨s + i.val, by omega⟩, ?_⟩
  intro i k e
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (hi e)))

private theorem cons_mem_paths {j : ℕ} {p : Tuple V j} (hp : p ∈ paths G j)
    {x : V} (hx : G.Adj x (p 0)) (hf : x ∉ Set.range p) :
    (Fin.cons x p : Tuple V (j + 1)) ∈ paths G (j + 1) := by
  obtain ⟨hw, hi⟩ := mem_paths.mp hp
  refine mem_paths.mpr ⟨?_, Fin.cons_injective_of_injective hf hi⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using hx
  | succ i => simpa only [Fin.castSucc_succ, Fin.cons_succ] using hw i

variable [DecidableRel G.Adj]

private theorem card_paths_succ_ge {d j : ℕ} (hd : d + (j + 1) ≤ G.minDegree) :
    (paths G j).card * d ≤ (paths G (j + 1)).card := by
  classical
  let C (p : Tuple V j) := G.neighborFinset (p 0) \ univ.image p
  have hC (p : Tuple V j) : d ≤ (C p).card := by
    apply le_trans _ (le_card_sdiff _ _)
    rw [G.card_neighborFinset_eq_degree]
    have hdeg := G.minDegree_le_degree (p 0)
    have him : (univ.image p).card ≤ j + 1 := by
      simpa only [card_univ, Fintype.card_fin] using (card_image_le (s := univ) (f := p))
    omega
  calc
    _ = ∑ _ ∈ paths G j, d := by simp
    _ ≤ ((paths G j).sigma C).card := by
      rw [card_sigma]
      exact sum_le_sum fun p _ ↦ hC p
    _ ≤ _ := by
      apply card_le_card_of_injOn
        (fun a : (Σ _ : Tuple V j, V) ↦ (Fin.cons a.2 a.1 : Tuple V (j + 1)))
      · rintro ⟨p, x⟩ h
        obtain ⟨hp, hx⟩ := mem_sigma.mp h
        obtain ⟨hadj, hnew⟩ := mem_sdiff.mp hx
        apply cons_mem_paths hp ((G.mem_neighborFinset _ _).mp hadj).symm
        rintro ⟨i, ei⟩
        exact hnew (mem_image.mpr ⟨i, mem_univ i, ei⟩)
      · rintro ⟨p, x⟩ _ ⟨q, y⟩ _ h
        obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp h
        rfl

/-- Starting at an arbitrary vertex, each successive step has at least `d` fresh choices. -/
theorem card_paths_ge {d j : ℕ} (hδ : d + j ≤ G.minDegree) :
    Fintype.card V * d ^ j ≤ (paths G j).card := by
  induction j with
  | zero =>
    have h : paths G 0 = univ := eq_univ_of_forall fun p ↦
      mem_paths.mpr ⟨fun i ↦ i.elim0, injective_of_subsingleton (α := Fin 1) p⟩
    simp [h, Tuple]
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right d (ih (by omega))).trans (card_paths_succ_ge hδ)

omit [Fintype V] [DecidableRel G.Adj] in
/-- At a known vertex, its neighbor is determined by a local injective label. -/
private theorem neighbor_eq_of_label_eq {D : ℕ} (label : ∀ u : V, G.neighborSet u ↪ Fin D)
    {u v x y : V} {hux : G.Adj u x} {hvy : G.Adj v y} (huv : u = v)
    (he : label u ⟨x, hux⟩ = label v ⟨y, hvy⟩) : x = y := by
  subst v
  exact congrArg Subtype.val ((label u).injective he)

open scoped Classical in
/-- With a consecutive segment prescribed, only the `j - l` outward steps have to be chosen. -/
theorem card_paths_with_segment_le {D : ℕ} (s l j : ℕ) (h : s + l ≤ j) (q : Tuple V l)
    (hΔ : G.maxDegree ≤ D) :
    ((paths G j).filter (fun p ↦ segment p s l h = q)).card ≤ D ^ (j - l) := by
  classical
  let A := (paths G j).filter (fun p ↦ segment p s l h = q)
  have walk (p : A) : IsWalk G p.1 := (mem_paths.mp (mem_filter.mp p.2).1).1
  have fixed (p : A) : segment p.1 s l h = q := (mem_filter.mp p.2).2
  let label (u : V) : G.neighborSet u ↪ Fin D :=
    Classical.choice (Embedding.nonempty_of_card_le (by
      simpa only [G.card_neighborSet_eq_degree, Fintype.card_fin] using
        (G.degree_le_maxDegree u).trans hΔ))
  -- On the left, label edges backwards from position s. On the right, label them forwards.
  let leftCode (p : A) (i : Fin s) : Fin D :=
    let k : Fin j := ⟨i.val, by omega⟩
    label _ ⟨_, (walk p k).symm⟩
  let rightCode (p : A) (i : Fin (j - (s + l))) : Fin D :=
    let k : Fin j := ⟨s + l + i.val, by omega⟩
    label _ ⟨_, walk p k⟩
  let code (p : A) := (leftCode p, rightCode p)
  have inj : Injective code := by
    intro p r he
    have hl : leftCode p = leftCode r := congrArg Prod.fst he
    have hr : rightCode p = rightCode r := congrArg Prod.snd he
    let EqAt (k : ℕ) := ∀ hk : k < j + 1, p.1 ⟨k, hk⟩ = r.1 ⟨k, hk⟩
    have mid (i : Fin (l + 1)) : EqAt (s + i.val) :=
      fun _ ↦ congrFun ((fixed p).trans (fixed r).symm) i
    have leftAt (k : ℕ) (hk : k ≤ s) : EqAt k := by
      induction hk using Nat.decreasingInduction with
      | self => exact mid 0
      | of_succ k hk ih =>
        intro hkj
        exact neighbor_eq_of_label_eq label (ih (by omega)) (congrFun hl ⟨k, hk⟩)
    have rightAt (t : ℕ) : EqAt (s + l + t) := by
      induction t with
      | zero => exact mid (Fin.last l)
      | succ t ih =>
        intro hkj
        exact neighbor_eq_of_label_eq label (ih (by omega)) (congrFun hr ⟨t, by omega⟩)
    apply Subtype.ext
    funext ⟨k, hk⟩
    suffices hAt : EqAt k from hAt hk
    by_cases hs : k ≤ s
    · exact leftAt k hs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : s ≤ k)
    by_cases ht : t ≤ l
    · exact mid ⟨t, by omega⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (by omega : l ≤ t)
    simpa only [Nat.add_assoc] using rightAt u
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← pow_add, show s + (j - (s + l)) = j - l by omega] using
    Fintype.card_le_of_injective code inj

open scoped Classical in
/-- A prescribed starting vertex is a prescribed segment of length zero. -/
theorem card_start_le {j D : ℕ} (x : V) (hΔ : G.maxDegree ≤ D) :
    ((paths G j).filter (fun p ↦ p 0 = x)).card ≤ D ^ j := by
  have hb := card_paths_with_segment_le (G := G) 0 0 j (by simp) (fun _ ↦ x) hΔ
  rw [Nat.sub_zero] at hb
  refine le_trans (card_le_card ?_) hb
  intro p hp
  obtain ⟨hp, hx⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp, funext fun i ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  exact hx

end Erdos571.PathCount
