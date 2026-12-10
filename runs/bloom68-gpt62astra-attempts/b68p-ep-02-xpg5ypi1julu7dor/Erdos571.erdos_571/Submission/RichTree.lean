import Submission.Common

/-! Bounded-degree prefix counting and injective realization of a finite rooted tree.
We count all continuations (walks), an upper bound for the simple-path trie.  A viable
prefix can always take a viable step outside an arbitrary forbidden set of size `B`.
Thus allowing walks in the count causes no collisions in the resulting embedding. -/

namespace E571.RichTree
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) (Y : Finset V) (B : ℕ)

def Viable : ℕ → V → Prop
  | 0, x => x ∈ Y
  | n+1, x => ∀ Z : Finset V, Z.card ≤ B → ∃ y ∉ Z, G.Adj x y ∧ Viable n y

variable [Fintype V] [DecidableRel G.Adj]

open scoped Classical in
private noncomputable def walks : ℕ → V → Finset (List V)
  | 0, x => if x ∈ Y then {[x]} else ∅
  | n+1, x => (G.neighborFinset x).biUnion fun y ↦ (walks n y).image (List.cons x)

private theorem mem_walks {x y : V} (hy : y ∈ Y) {p : List V} {n : ℕ}
    (hl : p.length = n+1) (hc : p.IsChain G.Adj) (he : Ends p x y) : p ∈ walks G Y n x := by
  classical
  induction n generalizing x p with
  | zero =>
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨rfl,rfl⟩ : z = x ∧ z = y := by simpa [Ends] using he
    simp [walks, hy]
  | succ n ih =>
    cases p with
    | nil => simp at hl
    | cons a p =>
      cases p with
      | nil => simp at hl
      | cons b p =>
        have ha : a = x := by simpa using he.1
        subst a
        have h := List.isChain_cons_cons.mp hc
        apply mem_biUnion.mpr
        refine ⟨b, (G.mem_neighborFinset x b).2 h.1, mem_image_of_mem _ (ih ?_ h.2 ⟨rfl, he.2⟩)⟩
        simpa using hl

private theorem walk_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) (n : ℕ) (x : V) :
    (walks G Y n x).card ≤ D^n := by
  classical
  induction n generalizing x with
  | zero => simp only [walks, pow_zero]; split <;> simp
  | succ n ih =>
    rw [walks, Nat.pow_succ']
    apply (card_biUnion_le_card_mul _ _ (D^n) fun y _ ↦ card_image_le.trans (ih y)).trans
    exact Nat.mul_le_mul_right _ ((G.card_neighborFinset_eq_degree x).le.trans (hd x))

private theorem nonviable_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) (n : ℕ) (x : V)
    (hn : ¬Viable G Y B n x) : (walks G Y n x).card ≤ n*B*D^(n-1) := by
  classical
  induction n generalizing x with
  | zero => simp [walks, show x ∉ Y from hn]
  | succ n ih =>
    change ¬∀ Z : Finset V, Z.card ≤ B → ∃ y ∉ Z, G.Adj x y ∧ Viable G Y B n y at hn
    push Not at hn
    obtain ⟨Z,hZ,hbad⟩ := hn
    let N := G.neighborFinset x
    have hcN : N.card ≤ D := (G.card_neighborFinset_eq_degree x).le.trans (hd x)
    let A := n*B*D^(n-1)
    have hb (z) (hz : z ∈ N) : ((walks G Y n z).image (List.cons x)).card ≤
        (if z ∈ Z then D^n else 0) + A := by
      apply card_image_le.trans
      split_ifs with h
      · exact (walk_bound G Y hd n z).trans (Nat.le_add_right ..)
      · simpa [A] using ih z (hbad z h ((G.mem_neighborFinset x z).1 hz))
    have hA : D*A = n*B*D^n := by cases n <;> simp [A, pow_succ]; ring
    calc
      (walks G Y (n+1) x).card ≤ ∑ z ∈ N, ((walks G Y n z).image (List.cons x)).card := card_biUnion_le
      _ ≤ ∑ z ∈ N, ((if z ∈ Z then D^n else 0) + A) := sum_le_sum hb
      _ = (N.filter (· ∈ Z)).card * D^n + N.card*A := by
        rw [sum_add_distrib, ← sum_filter]; simp
      _ ≤ B * D^n + D*A := by
        have hh : N.filter (· ∈ Z) ⊆ Z := fun z h ↦ (mem_filter.1 h).2
        exact Nat.add_le_add (Nat.mul_le_mul_right _ ((card_le_card hh).trans hZ))
          (Nat.mul_le_mul_right _ hcN)
      _ = (n+1)*B*D^(n+1-1) := by rw [hA]; simp; ring

/-- Distinct terminal fibers add, so the path count in `Rich` forces a viable root. -/
theorem root_viable {j D M : ℕ} {x : V} (hd : ∀ v, G.degree v ≤ D)
    (hr : ∀ y ∈ Y, Rich G j M x y) (hcount : j*B*D^(j-1) < Y.card*M) :
    Viable G Y B j x := by
  classical
  let P (y : V) := (paths G j).filter fun p ↦ Ends p x y
  have hp : (Y : Set V).PairwiseDisjoint P := by
    intro y hy z hz hne
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    exact hne (Option.some.inj ((mem_filter.mp h₁).2.2.symm.trans (mem_filter.mp h₂).2.2))
  have hs : Y.biUnion P ⊆ walks G Y j x := by
    intro p h
    obtain ⟨y,hy,hp⟩ := mem_biUnion.mp h
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have hpath : PathOn G j p := (mem_filter.mp (show p ∈ paths G j from hm)).2
    exact mem_walks G Y hy hpath.1 hpath.2.2 he
  have hsize : Y.card*M ≤ (Y.biUnion P).card := by
    rw [card_biUnion hp]
    exact card_nsmul_le_sum _ _ _ fun y hy ↦ (hr y hy).2.1
  by_contra h
  exact (not_lt_of_ge (nonviable_bound G Y B hd j x h))
    (hcount.trans_le (hsize.trans (card_le_card hs)))

omit [Fintype V] [DecidableRel G.Adj] in
/-- Tree vertices are processed parent before child. The forbidden set may include the
root label (we impose avoidance only on non-root vertices). Every vertex at depth `j`
has its label in `Y`, by viability at height zero. -/
theorem embed {T : Type} [Fintype T] (root : T) (par : T → T) (dep : T → ℕ)
    {j : ℕ} (hroot : dep root = 0) (hpar : ∀ t, t ≠ root → dep (par t)+1 = dep t)
    (hdep : ∀ t, dep t ≤ j) (Z : Finset V) (hs : Z.card + Fintype.card T ≤ B)
    (x : V) (hx : Viable G Y B j x) :
    ∃ f : T ↪ V, f root = x ∧ (∀ t, t ≠ root → f t ∉ Z ∧ G.Adj (f (par t)) (f t)) ∧
      ∀ t, dep t = j → f t ∈ Y := by
  classical
  have aux (S : Finset T) (hr : root ∈ S) (hc : ∀ t ∈ S, t ≠ root → par t ∈ S) :
      ∃ f : T → V, Set.InjOn f S ∧ f root = x ∧
        (∀ t ∈ S, t ≠ root → f t ∉ Z ∧ G.Adj (f (par t)) (f t)) ∧
        ∀ t ∈ S, Viable G Y B (j-dep t) (f t) := by
    induction S using Finset.strongInductionOn with | _ S ih
    by_cases h : S = {root}
    · subst S
      exact ⟨fun _ ↦ x, by simp, rfl, by simp, by simpa [hroot] using hx⟩
    have hother : ∃ z ∈ S, z ≠ root := by
      by_contra! hh
      exact h (Finset.ext fun t ↦ by simpa using
        (show t ∈ S ↔ t = root from ⟨hh t, fun ht ↦ ht ▸ hr⟩))
    obtain ⟨a,ha,hmax⟩ := exists_max_image S dep ⟨root,hr⟩
    have har : a ≠ root := by
      obtain ⟨z,hz,hzr⟩ := hother
      have := hpar z hzr
      have := hmax z hz
      rintro rfl; omega
    let S' := S.erase a
    have hpa (t) (ht : t ∈ S) (htr : t ≠ root) : par t ≠ a := by
      have h₁ := hpar t htr; have h₂ := hmax t ht; intro he; rw [he] at h₁; omega
    have hpaS (t) (ht : t ∈ S) (htr : t ≠ root) : par t ∈ S' :=
      mem_erase.mpr ⟨hpa t ht htr, hc t ht htr⟩
    obtain ⟨f,hf,hfr,hfpar,hfv⟩ := ih S' (erase_ssubset ha) (mem_erase.mpr ⟨har.symm,hr⟩)
      fun t ht ↦ hpaS t (mem_of_mem_erase ht)
    have hv := hfv (par a) (hpaS a ha har)
    have he : j-dep (par a) = (j-dep a)+1 := by have := hpar a har; have := hdep a; omega
    rw [he] at hv
    have hbound : (Z ∪ S'.image f).card ≤ B := (card_union_le ..).trans
      ((Nat.add_le_add_left (card_image_le.trans (card_le_univ S')) _).trans hs)
    obtain ⟨y,hy,hxy,hvy⟩ := hv _ hbound
    have hyZ : y ∉ Z := fun h ↦ hy (mem_union_left _ h)
    have hyf (t) (ht : t ∈ S') : y ≠ f t := fun e ↦ hy (mem_union_right _
      (e ▸ mem_image_of_mem f ht))
    let g := Function.update f a y
    have ga : g a = y := Function.update_self ..
    have go {t} (h : t ≠ a) : g t = f t := Function.update_of_ne h ..
    refine ⟨g, ?_, (go har.symm).trans hfr, ?_, ?_⟩
    · intro t ht u hu heq
      by_cases ht' : t = a <;> by_cases hu' : u = a
      · exact ht'.trans hu'.symm
      · subst t; rw [ga,go hu'] at heq; exact (hyf u (mem_erase.mpr ⟨hu',hu⟩) heq).elim
      · subst u; rw [go ht',ga] at heq; exact (hyf t (mem_erase.mpr ⟨ht',ht⟩) heq.symm).elim
      · rw [go ht',go hu'] at heq
        exact hf (mem_erase.mpr ⟨ht',ht⟩) (mem_erase.mpr ⟨hu',hu⟩) heq
    · intro t ht htr
      rw [go (hpa t ht htr)]
      by_cases ht' : t = a
      · subst t; rw [ga]; exact ⟨hyZ,hxy⟩
      · rw [go ht']; exact hfpar _ (mem_erase.mpr ⟨ht',ht⟩) htr
    · intro t ht
      by_cases ht' : t = a
      · subst t; rw [ga]; exact hvy
      · rw [go ht']; exact hfv _ (mem_erase.mpr ⟨ht',ht⟩)
  obtain ⟨f,hf,hr,hp,hv⟩ := aux univ (mem_univ _) fun _ _ _ ↦ mem_univ _
  refine ⟨⟨f,fun _ _ ↦ hf (mem_univ _) (mem_univ _)⟩,hr,fun t ↦ hp t (mem_univ _),?_⟩
  intro t ht
  have := hv t (mem_univ _)
  rwa [ht,Nat.sub_self] at this

end E571.RichTree
