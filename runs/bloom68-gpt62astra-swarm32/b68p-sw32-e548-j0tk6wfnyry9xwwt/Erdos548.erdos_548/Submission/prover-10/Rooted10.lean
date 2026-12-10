import Submission.EdgeSplit10

/-! # A local rank bound for rooted copies of a tree

The statements about the rank test on a finite ground set are isolated in `LossKernel`.
-/

namespace Erdos548.RankTree10
open SimpleGraph Finset
open scoped BigOperators

/-- The laws needed of the failure probability of a monotone subset test. -/
structure LossKernel (W : Type*) [DecidableEq W] where
  loss : Finset W → (Finset W → Prop) → ℚ
  anti {X : Finset W} {P Q : Finset W → Prop} :
    (∀ S ⊆ X, P S → Q S) → loss X Q ≤ loss X P
  zero {X : Finset W} {P : Finset W → Prop} : (∀ S ⊆ X, P S) → loss X P = 0
  one {X : Finset W} {P : Finset W → Prop} : (∀ S ⊆ X, ¬P S) → loss X P = 1
  subadd {X : Finset W} {P Q R : Finset W → Prop} : Monotone P → Monotone Q → Monotone R →
    (∀ S ⊆ X, ∀ U V : Finset W, U ⊆ S → V ⊆ S → Disjoint U V → P U → Q V → R S) →
    loss X R ≤ loss X P + loss X Q
  pivotal (X : Finset W) {P : Finset W → Prop} : Monotone P →
    ∑ v ∈ X, (loss (X.erase v) P - loss (X.erase v) (fun S => P (insert v S))) ≤ 1

variable {V W : Type*} [DecidableEq W] [Fintype W]
variable (L : LossKernel W) (G : SimpleGraph W)

/-- The parent dart ends at `u`, with its preceding vertex `v` reserved. -/
def ground (u v : W) := ((univ : Finset W).erase u).erase v

noncomputable def localMass (P : W → Finset W → Prop) : ℚ := by
  classical exact ∑ u : W, ∑ v ∈ G.neighborFinset u, L.loss (ground u v) (P u)

/-- A rooted copy, with the non-root vertices restricted to `S`. -/
def Fits (T : SimpleGraph V) (r : V) (u : W) (S : Finset W) : Prop :=
  ∃ f : T.Copy G, f r = u ∧ ∀ x, x ≠ r → f x ∈ S

/-- A copy of the branch to be attached to a fresh root at `u`. -/
def Planted (T : SimpleGraph V) (r : V) (u : W) (S : Finset W) : Prop :=
  ∃ f : T.Copy G, G.Adj u (f r) ∧ ∀ x, f x ∈ S

omit [DecidableEq W] [Fintype W] in
lemma fits_mono {T : SimpleGraph V} {r : V} {u : W} : Monotone (Fits G T r u) := by
  rintro s t h ⟨f, hr, hs⟩
  exact ⟨f, hr, fun x hx => h (hs x hx)⟩

omit [DecidableEq W] [Fintype W] in
lemma planted_mono {T : SimpleGraph V} {r : V} {u : W} : Monotone (Planted G T r u) := by
  rintro s t h ⟨f, hr, hs⟩
  exact ⟨f, hr, fun x => h (hs x)⟩

lemma erase_symm (u v : W) : ground u v = ground v u := by
  ext x; simp only [ground, mem_erase, mem_univ, and_true]; tauto

omit [DecidableEq W] in
lemma reverse_sum (F : W → W → ℚ) [DecidableRel G.Adj] :
    (∑ u : W, ∑ v ∈ G.neighborFinset u, F u v) =
    ∑ u : W, ∑ v ∈ G.neighborFinset u, F v u := by
  simp_rw [G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  by_cases h : G.Adj b a
  · simp [h, h.symm]
  · have h' : ¬ G.Adj a b := fun hab => h hab.symm
    simp [h, h']

/-- Adding a single parent to a rooted branch costs at most one unit per host vertex. -/
lemma localMass_planted (T : SimpleGraph V) (r : V) :
    localMass L G (Planted G T r) ≤ Fintype.card W + localMass L G (Fits G T r) := by
  classical
  let P := Planted G T r
  let B := Fits G T r
  have hp (u v : W) (huv : G.Adj u v) : L.loss (ground u v) (fun S => P u (insert v S)) ≤
      L.loss (ground u v) (B v) := by
    apply L.anti
    rintro S - ⟨f, hr, hf⟩
    refine ⟨f, hr ▸ huv, fun x => ?_⟩
    by_cases hx : x = r
    · simp [hx, hr]
    · exact mem_insert_of_mem (hf x hx)
  let δ (u v : W) := L.loss (ground u v) (P u) - L.loss (ground u v) (fun S => P u (insert v S))
  have hd (u : W) : ∑ v ∈ G.neighborFinset u, δ u v ≤ 1 := by
    calc
      _ ≤ ∑ v ∈ univ.erase u, δ u v := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro v hv; simp only [mem_erase, mem_univ, and_true]; exact ((G.mem_neighborFinset _ _).mp hv).ne.symm
        · intro v hv _; apply sub_nonneg.mpr; exact L.anti (fun S _ h => planted_mono G (subset_insert v S) h)
      _ ≤ _ := L.pivotal _ (planted_mono G)
  have hu (u : W) : ∑ v ∈ G.neighborFinset u, L.loss (ground u v) (P u) ≤
      1 + ∑ v ∈ G.neighborFinset u, L.loss (ground u v) (B v) := by
    calc
      _ ≤ ∑ v ∈ G.neighborFinset u, (δ u v + L.loss (ground u v) (B v)) := by
        apply sum_le_sum; intro v hv; dsimp [δ]; linarith [hp u v ((G.mem_neighborFinset _ _).mp hv)]
      _ ≤ _ := by rw [sum_add_distrib]; gcongr; exact hd u
  change (∑ u, ∑ v ∈ G.neighborFinset u, L.loss (ground u v) (P u)) ≤ _
  calc
    _ ≤ ∑ u, (1 + ∑ v ∈ G.neighborFinset u, L.loss (ground u v) (B v)) := sum_le_sum (fun u _ => hu u)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      congr 1
      rw [reverse_sum G (fun u v => L.loss (ground u v) (B v))]
      apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
      exact congrArg (fun g => L.loss g (B u)) (erase_symm v u)

omit [DecidableEq W] [Fintype W] in
/-- Glue a rooted realization in `U` to a planted realization in `D` on the other
side of a tree-edge cut. The glued roots are connected by a host edge. -/
lemma fits_split {T : SimpleGraph V} {r c : V} (A : Set V) (hr : r ∈ A) (hc : c ∉ A)
    (cut : ∀ {x y : V}, x ∈ A → y ∉ A → T.Adj x y → x = r ∧ y = c)
    {u : W} {S U D : Finset W} (hU : U ⊆ S) (hD : D ⊆ S) (hu : u ∉ S)
    (hdj : Disjoint U D)
    (hA : Fits G (T.induce A) ⟨r,hr⟩ u U) (hB : Planted G (T.induce Aᶜ) ⟨c,hc⟩ u D) :
    Fits G T r u S := by
  classical
  obtain ⟨f, hfr, hf⟩ := hA
  obtain ⟨g, hgc, hg⟩ := hB
  let F (v : V) : W := if h : v ∈ A then f ⟨v,h⟩ else g ⟨v,h⟩
  have hdis (x : A) (y : ↥Aᶜ) : f x ≠ g y := by
    by_cases e : x = ⟨r,hr⟩
    · rw [e, hfr]; exact fun h => hu (h ▸ hD (hg y))
    · exact fun h => Finset.disjoint_left.mp hdj (hf x e) (h ▸ hg y)
  have hFinj : Function.Injective F := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact congrArg Subtype.val (f.injective (by simpa [F,hx,hy] using hxy))
    · exact (hdis ⟨x,hx⟩ ⟨y,hy⟩ (by simpa [F,hx,hy] using hxy)).elim
    · exact (hdis ⟨y,hy⟩ ⟨x,hx⟩ (by simpa [F,hx,hy] using hxy.symm)).elim
    · exact congrArg Subtype.val (g.injective (by simpa [F,hx,hy] using hxy))
  have hFadj {x y : V} (hxy : T.Adj x y) : G.Adj (F x) (F y) := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simpa [F,hx,hy] using f.toHom.map_adj (show (T.induce A).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
    · obtain ⟨rfl,rfl⟩ := cut hx hy hxy
      simpa [F,hx,hy,hfr] using hgc
    · obtain ⟨rfl,rfl⟩ := cut hy hx hxy.symm
      simpa [F,hx,hy,hfr] using hgc.symm
    · simpa [F,hx,hy] using g.toHom.map_adj (show (T.induce Aᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
  let f' : T.Copy G := ⟨⟨F, hFadj⟩, hFinj⟩
  refine ⟨f', by simpa [f',F,hr] using hfr, fun x hxr => ?_⟩
  change F x ∈ S
  by_cases hx : x ∈ A
  · simpa [F,hx] using hU (hf ⟨x,hx⟩ (fun e => hxr (congrArg Subtype.val e)))
  · simpa [F,hx] using hD (hg ⟨x,hx⟩)

set_option maxHeartbeats 2500000 in
/-- The rooted failure sum is at most one host-vertex unit per edge. -/
theorem rooted_bound {V : Type*} [Fintype V] (T : SimpleGraph V) (ht : T.IsTree) (r : V) :
    localMass L G (Fits G T r) ≤ (Fintype.card V - 1 : ℚ) * Fintype.card W := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl h =>
    have hf (u : W) (S : Finset W) : Fits G T r u S := by
      let f : T →g G := ⟨fun _ => u, fun {x y} h => False.elim (h.ne (Subsingleton.elim ..))⟩
      exact ⟨⟨f,fun _ _ _ => Subsingleton.elim ..⟩, rfl, fun x h => (h (Subsingleton.elim ..)).elim⟩
    have h1 : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨r, fun _ => Subsingleton.elim ..⟩
    simp [localMass,L.zero (P := Fits G T r _) (fun S _ => hf _ S),h1]
  | inr h =>
    obtain ⟨t, htr⟩ := exists_ne r
    obtain ⟨c, hrc⟩ := (ht.connected r t).nonempty_neighborSet_left htr.symm
    obtain ⟨A, hr, hc, htA, htB, hcut⟩ := EdgeSplit10.tree_edge_split ht hrc
    let R := Fits G (T.induce A) (⟨r,hr⟩ : A)
    let B := Fits G (T.induce Aᶜ) (⟨c,hc⟩ : ↥Aᶜ)
    let A' := Planted G (T.induce Aᶜ) (⟨c,hc⟩ : ↥Aᶜ)
    have ha := rooted_bound (T.induce A) htA (⟨r,hr⟩ : A)
    have hb := rooted_bound (T.induce Aᶜ) htB (⟨c,hc⟩ : ↥Aᶜ)
    have hp : localMass L G A' ≤ Fintype.card W + localMass L G B := localMass_planted L G ..
    have h1 : localMass L G (Fits G T r) ≤ localMass L G R + localMass L G A' := by
      unfold localMass
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro u _; rw [← sum_add_distrib]; apply sum_le_sum
      intro v _
      apply L.subadd (fits_mono G) (planted_mono G) (fits_mono G)
      intro S hS U D hU hD hdj hA hB
      refine fits_split G A hr hc hcut hU hD ?_ hdj hA hB
      exact fun he => (Finset.mem_erase.mp (Finset.mem_erase.mp (hS he)).2).1 rfl
    change localMass L G R ≤ _ at ha
    change localMass L G B ≤ _ at hb
    have hcards : Fintype.card A + Fintype.card ↥Aᶜ = Fintype.card V := by
      change Fintype.card {x : V // x ∈ A} + Fintype.card {x : V // ¬x ∈ A} = _
      rw [Fintype.card_subtype_compl]
      have := Fintype.card_subtype_le (fun x : V => x ∈ A)
      omega
    have hcardq : (Fintype.card A : ℚ) + Fintype.card ↥Aᶜ = Fintype.card V := by exact_mod_cast hcards
    calc
      _ ≤ localMass L G R + localMass L G A' := h1
      _ ≤ (Fintype.card A - 1 : ℚ) * Fintype.card W +
            (Fintype.card W + (Fintype.card ↥Aᶜ - 1 : ℚ) * Fintype.card W) :=
        add_le_add ha (hp.trans <| add_le_add_right hb _)
      _ = _ := by rw [← hcardq]; ring
termination_by Fintype.card V
decreasing_by
  all_goals
    classical
    first | exact Fintype.card_subtype_lt (x := c) hc
          | exact Fintype.card_subtype_lt (x := r) (show ¬r ∈ Aᶜ from not_not.mpr hr)

end Erdos548.RankTree10
