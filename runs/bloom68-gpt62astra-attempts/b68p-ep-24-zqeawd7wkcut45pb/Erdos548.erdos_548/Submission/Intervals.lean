import Mathlib
/-!
# The Erdős–Sós bound via rooted interval counts

For each directed host edge `(u,v)`, pin the root of a tree at `u`, permute the
remaining vertices, and try to embed its nonroot vertices among those preceding
`v`. Sum the number of failures over all directed edges to obtain `score`.

* `branch_score`: joining two rooted branches costs at most the sum of their
  scores. The two embeddings use disjoint witnesses in a marker prefix;
  `branch_mass` proves the counting inequality for such witnesses.
* `stem_score`: adding an edge to a new root costs at most `unitCost V`, namely
  `n * (n - 1)!`. One can charge each failed marker after the first neighbor
  in the deck to a failed subtree test at the preceding neighbor.
* `forest_bound_aux`: splitting at an edge incident to the root and applying
  the two inequalities bounds the score by `(t - 1) * unitCost V` for a rooted
  tree (in fact forest) on `t` vertices.

If a tree is missing, remove a leaf and pin its parent. Every directed edge
fails the pruned test, since its reserved marker would restore the leaf.
Counting these failures gives `forbidden_bound` and `erdos_sos_strict`.
-/
namespace Interval548
open Finset
variable {α : Type*} [DecidableEq α]
noncomputable section
-- The integer mass of a set family: (card U)! times its layer sum.
def cell (U X : Finset α) : ℕ := X.card.factorial * (U \ X).card.factorial
def mass (U : Finset α) (f : Finset α → ℕ) : ℕ := ∑ X ∈ U.powerset, cell U X * f X
lemma mass_add (U : Finset α) (f g : Finset α → ℕ) :
    mass U (fun X ↦ f X + g X) = mass U f + mass U g := by simp [mass, Nat.mul_add, sum_add_distrib]
lemma mass_complement (U : Finset α) (f : Finset α → ℕ) :
    mass U (fun X ↦ f (U \ X)) = mass U f := by
  classical
  apply sum_nbij' (U \ ·) (U \ ·)
  · intro X _; exact mem_powerset.mpr sdiff_subset
  · intro X _; exact mem_powerset.mpr sdiff_subset
  · intro X h; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · intro X h; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · intro X h; simp [cell, Finset.sdiff_sdiff_eq_self (mem_powerset.mp h), Nat.mul_comm]
lemma cell_sdiff_erase (U X : Finset α) (a : α) :
    (U.erase a) \ X = (U \ X).erase a := by ext b; simp; tauto
-- Delete the last non-marker card, or account for the final gap.
lemma erase_mass_sum (U : Finset α) (f : Finset α → ℕ) :
    (∑ a ∈ U, mass (U.erase a) f) + U.card.factorial * f U = mass U f := by
  classical
  unfold mass
  have swap : (∑ a ∈ U, ∑ X ∈ (U.erase a).powerset, cell (U.erase a) X * f X) =
      ∑ X ∈ U.powerset, ∑ a ∈ U \ X, cell (U.erase a) X * f X := by
    apply sum_comm'
    intro a X
    simp only [mem_powerset, subset_erase, mem_sdiff]
    tauto
  rw [swap, ← sum_erase_add U.powerset (fun X ↦ cell U X * f X) (mem_powerset.mpr (Subset.refl U))]
  rw [← sum_erase_add U.powerset (fun X ↦ ∑ a ∈ U \ X, cell (U.erase a) X * f X) (mem_powerset.mpr (Subset.refl U))]
  simp only [sdiff_self, sum_empty, add_zero, cell, bot_eq_empty, card_empty, Nat.factorial_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro X hX
  obtain ⟨h,hi⟩ := mem_erase.mp hX
  have hh : (U \ X).Nonempty := by
    by_contra! hh
    exact h (Subset.antisymm (mem_powerset.mp hi) (Finset.sdiff_eq_empty_iff_subset.mp hh))
  have hc : 0 < (U \ X).card := card_pos.mpr hh
  have step (a : α) (ha : a ∈ U \ X) : ((U.erase a) \ X).card = (U \ X).card - 1 := by
    rw [cell_sdiff_erase U X a, card_erase_of_mem ha]
  calc
    _ = ∑ _a ∈ U \ X, X.card.factorial * ((U \ X).card-1).factorial * f X :=
      sum_congr rfl fun a ha ↦ by rw [step a ha]
    _ = _ := by
      simp only [sum_const, smul_eq_mul]
      have hh' := Nat.factorial_succ ((U \ X).card-1)
      rw [Nat.sub_add_cancel hc] at hh'
      rw [hh']; ring
-- Failure indicator; the hypotheses below only require the natural one-way gluing implication.
def fail (P : Prop) : ℕ := by classical exact if P then 0 else 1
lemma branch_mass (A B C : Finset α → Prop)
    (glue : ∀ X Y, X ⊆ Y → A X → B (Y \ X) → C Y) (U : Finset α) :
    mass U (fun X ↦ fail (C X)) ≤ mass U (fun X ↦ fail (A X)) + mass U (fun X ↦ fail (B X)) := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases h : C U
    · rw [← erase_mass_sum _ (fun X ↦ fail (C X)), ← erase_mass_sum _ (fun X ↦ fail (A X)),
        ← erase_mass_sum _ (fun X ↦ fail (B X))]
      simp only [fail, if_pos h, mul_zero, add_zero]
      have hl := sum_le_sum (fun a ha ↦ ih (U.erase a) (erase_ssubset ha))
      rw [sum_add_distrib] at hl
      unfold fail at hl
      omega
    · rw [← mass_complement U (fun X ↦ fail (B X)), ← mass_add]
      apply sum_le_sum
      intro X hx
      apply Nat.mul_le_mul_left
      have hz := glue X U (mem_powerset.mp hx)
      by_cases ha : A X <;> by_cases hb : B (U \ X) <;> by_cases hc : C X <;> simp_all [fail]
-- The sum over marker labels in a deck B.  g is allowed to depend on the marker.
def scan (B : Finset α) (g : α → Finset α → ℕ) : ℕ := ∑ a ∈ B, mass (B.erase a) (g a)
lemma erasures (B : Finset α) (a x : α) : (B.erase a).erase x = (B.erase x).erase a := by
  ext b; simp; tauto
lemma scan_rec (B : Finset α) (g : α → Finset α → ℕ) :
    (∑ x ∈ B, (scan (B.erase x) g + (B.erase x).card.factorial * g x (B.erase x))) = scan B g := by
  rw [sum_add_distrib]
  unfold scan
  have swap : (∑ x ∈ B, ∑ a ∈ B.erase x, mass ((B.erase x).erase a) (g a)) =
      ∑ a ∈ B, ∑ x ∈ B.erase a, mass ((B.erase a).erase x) (g a) := by
    calc _ = ∑ a ∈ B, ∑ x ∈ B.erase a, mass ((B.erase x).erase a) (g a) := by
           apply sum_comm'; intro x a; simp; grind
         _ = _ := by apply sum_congr rfl; intro a _; apply sum_congr rfl; intro x _; rw [erasures B x a]
  rw [swap, ← sum_add_distrib]; exact sum_congr rfl fun a _ ↦ erase_mass_sum (B.erase a) (g a)
lemma sum_erase_fac (B : Finset α) : (∑ a ∈ B, (B.erase a).card.factorial) ≤ B.card.factorial := by
  by_cases h : B.Nonempty
  · have hp := card_pos.mpr h
    calc
      _ = ∑ _a ∈ B, (B.card-1).factorial := sum_congr rfl fun a ha ↦ by rw [card_erase_of_mem ha]
      _ = B.card.factorial := by
        simp only [sum_const, smul_eq_mul]; have hx := Nat.factorial_succ (B.card - 1)
        rwa [Nat.sub_add_cancel hp, eq_comm] at hx
      _ ≤ _ := le_rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
def win (P : Prop) : ℕ := by classical exact if P then 1 else 0
def obs (N : α → Prop) (P : α → Finset α → Prop) (a : α) (X : Finset α) : ℕ := by
  classical exact if N a then fail (P a X) else 0
-- If P(B) fails, no adjacent child can succeed on any prefix. Otherwise split off
-- the last card. Its failure indicator and the smaller deck's success allowance
-- sum to at most one, giving just one permutation factorial in total.
lemma stem_charge (N : α → Prop) (P : Finset α → Prop) (Q : α → Finset α → Prop)
    (mQ : ∀ a, Monotone (Q a))
    (glue : ∀ x (B : Finset α), x ∈ B → N x → Q x (B.erase x) → P B) (B : Finset α) :
    scan B (obs N (fun _ ↦ P)) ≤ B.card.factorial * win (P B) + scan B (obs N Q) := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases h : P B
    · simp only [win, if_pos h, mul_one]
      rw [← scan_rec B (obs N (fun _ ↦ P)), ← scan_rec B (obs N Q)]
      calc
        _ ≤ ∑ x ∈ B, ((B.erase x).card.factorial +
            (scan (B.erase x) (obs N Q) + (B.erase x).card.factorial * obs N Q x (B.erase x))) := by
          apply sum_le_sum; intro x hx
          have hi := ih (B.erase x) (erase_ssubset hx)
          by_cases hp : P (B.erase x) <;> by_cases hn : N x <;> simp_all only [win, obs, fail,
            if_true, if_false, mul_one, mul_zero, add_zero, zero_add] <;> omega
        _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add_right (sum_erase_fac B) _
    · simp only [win, if_neg h, mul_zero, zero_add]; apply sum_le_sum; intro a ha
      apply sum_le_sum; intro X hX; apply Nat.mul_le_mul_left
      by_cases hn : N a
      · have hh : ¬ Q a X := fun hq ↦ h (glue a B ha hn (mQ a (mem_powerset.mp hX) hq))
        by_cases hp : P X <;> simp [obs, fail, hn, hh, hp]
      · simp [obs, hn]
lemma mass_one (U : Finset α) : mass U (fun _ ↦ 1) = (U.card + 1).factorial := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    rw [← erase_mass_sum]; simp only [mul_one]; rw [Nat.factorial_succ]
    have h : (∑ a ∈ U, mass (U.erase a) (fun _ ↦ 1)) = ∑ _a ∈ U, U.card.factorial := by
      apply sum_congr rfl; intro a ha
      rw [ih _ (erase_ssubset ha), card_erase_of_mem ha, Nat.sub_add_cancel (card_pos.mpr ⟨_,ha⟩)]
    rw [h, sum_const, smul_eq_mul]; ring
lemma mass_congr_on {U : Finset α} {f g : Finset α → ℕ} (h : ∀ X ⊆ U, f X = g X) : mass U f = mass U g := by
  apply sum_congr rfl; intro X hX; rw [h X (mem_powerset.mp hX)]
lemma branch_mass_local (A B C : Finset α → Prop) (U : Finset α)
    (glue : ∀ X Y, Y ⊆ U → X ⊆ Y → A X → B (Y \ X) → C Y) :
    mass U (fun X ↦ fail (C X)) ≤ mass U (fun X ↦ fail (A X)) + mass U (fun X ↦ fail (B X)) := by
  classical
  let C' := fun X ↦ (¬ X ⊆ U) ∨ C X
  have e : mass U (fun X ↦ fail (C X)) = mass U (fun X ↦ fail (C' X)) := by
    apply mass_congr_on; intro X h; simp [C',h]
  rw [e]; apply branch_mass; intro X Y h ha hb
  by_cases hy : Y ⊆ U
  · exact Or.inr (glue X Y hy h ha hb)
  · exact Or.inl hy
variable [Fintype α]
attribute [local instance] Classical.propDecidable
open SimpleGraph
abbrev pool (u v : α) := ((univ : Finset α).erase u).erase v
def row (G : SimpleGraph α) (u : α) (P : α → Finset α → Prop) := scan (univ.erase u) (obs (G.Adj u) P)
def score (G : SimpleGraph α) (P : α → Finset α → Prop) := ∑ u, row G u (fun _ ↦ P u)
abbrev unitCost (α : Type*) [Fintype α] := Fintype.card α * (Fintype.card α-1).factorial
lemma row_eq (G : SimpleGraph α) (u : α) (P : α → Finset α → Prop) : row G u P =
    ∑ v, if G.Adj u v then mass (pool u v) (fun X ↦ fail (P v X)) else 0 := by
  classical
  unfold row scan; rw [sum_erase _ (f := fun v ↦ mass (pool u v) (obs (G.Adj u) P v)) (by simp [mass, obs])]
  apply sum_congr rfl; intro v _; by_cases h : G.Adj u v <;> simp [obs, h, mass]
lemma transpose (G : SimpleGraph α) (P : α → Finset α → Prop) : (∑ u, row G u P) = score G P := by
  classical
  simp only [score, row_eq]; rw [sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  rw [G.adj_comm v u, pool, erasures]
lemma branch_score (G : SimpleGraph α) (P Q R : α → Finset α → Prop)
    (glue : ∀ u X Y, u ∉ Y → X ⊆ Y → P u X → Q u (Y \ X) → R u Y) : score G R ≤ score G P + score G Q := by
  classical
  simp only [score, row_eq, ← sum_add_distrib]; apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
  by_cases h : G.Adj u v <;> simp only [h, if_true, if_false, add_zero, le_refl]
  apply branch_mass_local; intro X Y hy hxy
  exact glue u X Y (fun hm ↦ notMem_erase u univ (erase_subset _ _ (hy hm))) hxy

def newRoot (G : SimpleGraph α) (Q : α → Finset α → Prop) (u : α) (X : Finset α) :=
  ∃ w ∈ X, G.Adj u w ∧ Q w (X.erase w)
lemma stem_score (G : SimpleGraph α) (Q : α → Finset α → Prop) (mQ : ∀ w, Monotone (Q w)) :
    score G (newRoot G Q) ≤ unitCost α + score G Q := by
  classical
  calc
    _ ≤ ∑ u, (((univ.erase u : Finset α).card).factorial + row G u Q) := by
      apply sum_le_sum; intro u _
      have h := stem_charge (G.Adj u) (newRoot G Q u) Q mQ (fun x B hx hn hq ↦ ⟨x,hx,hn,hq⟩) (univ.erase u)
      by_cases hp : newRoot G Q u (univ.erase u) <;> simp only [win, hp, if_true, if_false, mul_zero, mul_one, zero_add] at h <;> unfold row at * <;> omega
    _ = _ := by rw [sum_add_distrib, transpose]; simp [unitCost, card_erase_of_mem]
end
end Interval548
open SimpleGraph Finset
namespace Interval548
noncomputable section
variable {W V : Type*}
-- Keep the embedding as an explicit function, so the gluing is non-induced.
def Place (T : SimpleGraph W) (r : W) (G : SimpleGraph V) (u : V) (X : Finset V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ (∀ ⦃a b⦄, T.Adj a b → G.Adj (f a) (f b)) ∧
    f r = u ∧ ∀ a, a ≠ r → f a ∈ X
lemma mono_place (T : SimpleGraph W) (r : W) (G : SimpleGraph V) (u : V) : Monotone (Place T r G u) := by
  intro X Y h ⟨f,fi,fa,fr,fs⟩; exact ⟨f,fi,fa,fr,fun a ha ↦ h (fs a ha)⟩
lemma cut_exists (T : SimpleGraph W) (ht : T.IsAcyclic) (r : W) (hn : ∃ x : W, x ≠ r) :
    ∃ (A : Set W) (s : W), r ∈ A ∧ s ∉ A ∧
      ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x = r ∧ y = s := by
  classical
  by_cases h : ∃ s, T.Adj r s
  · obtain ⟨s,hs⟩ := h
    let J := T.deleteEdges {s(r,s)}
    let A : Set W := {x | J.Reachable r x}
    have hr : r ∈ A := Reachable.refl r
    have hn : s ∉ A := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht hs)
    refine ⟨A,s,hr,hn,?_⟩; intro x hx y hy ha
    have he : s(x,y) = s(r,s) := by
      by_contra hne
      have h' : J.Adj x y := deleteEdges_adj.mpr ⟨ha,by simpa using hne⟩
      exact hy ((show J.Reachable r x from hx).trans h'.reachable)
    rcases Sym2.eq_iff.mp he with h|⟨rfl,rfl⟩; exact h; exact False.elim (hy hr)
  · obtain ⟨s,hs⟩ := hn
    exact ⟨{r},s,by simp,by simpa using hs,by rintro x (rfl : x = r) y _ h'; exact (h ⟨y,h'⟩).elim⟩

-- Glue along the unique possible crossing edge.  The witness sets are disjoint;
-- the branch root w is in Y\X and banned in its own branch's remaining labels.
lemma glue_parts [DecidableEq V] (T : SimpleGraph W) (r s : W) (G : SimpleGraph V)
    (A : Set W) (hr : r ∈ A) (hs : s ∉ A)
    (cross : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x = r ∧ y = s)
    (u : V) (X Y : Finset V) (hu : u ∉ Y) (hxy : X ⊆ Y)
    (hL : Place (T.induce A) ⟨r,hr⟩ G u X)
    (hR : ∃ w ∈ Y \ X, G.Adj u w ∧ Place (T.induce Aᶜ) ⟨s,hs⟩ G w ((Y \ X).erase w)) :
    Place T r G u Y := by
  classical
  obtain ⟨f,fi,fa,fr,fs⟩ := hL; obtain ⟨w,hw,ha,g,gi,ga,gr,gs⟩ := hR
  have Rrange (x : ↑Aᶜ) : g x ∈ Y \ X := by
    by_cases h : x = ⟨s,hs⟩
    · simpa [h,gr] using hw
    · exact erase_subset _ _ (gs x h)
  have sep (x : A) (y : ↑Aᶜ) : f x ≠ g y := by
    intro eq
    have hy := mem_sdiff.mp (Rrange y)
    by_cases h : x = ⟨r,hr⟩
    · rw [h,fr] at eq; exact hu (eq ▸ hy.1)
    · exact hy.2 (eq ▸ fs x h)
  let F (x : W) := if h : x ∈ A then f ⟨x,h⟩ else g ⟨x,h⟩
  have left (x : W) (hx : x ∈ A) : F x = f ⟨x,hx⟩ := dif_pos hx
  have right (x : W) (hx : x ∉ A) : F x = g ⟨x,hx⟩ := dif_neg hx
  refine ⟨F,?_,?_,(left r hr).trans fr,?_⟩
  · intro x y e; by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [left _ hx,left _ hy] at e; exact congrArg Subtype.val (fi e)
    · rw [left _ hx,right _ hy] at e; exact (sep _ _ e).elim
    · rw [right _ hx,left _ hy] at e; exact (sep _ _ e.symm).elim
    · rw [right _ hx,right _ hy] at e; exact congrArg Subtype.val (gi e)
  · intro x y exy; by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [left _ hx,left _ hy]; exact fa (by exact exy)
    · obtain ⟨rfl,rfl⟩ := cross _ hx _ hy exy; rwa [left _ hx,right _ hy,fr,gr]
    · obtain ⟨rfl,rfl⟩ := cross _ hy _ hx exy.symm; rw [right _ hx,left _ hy,fr,gr]; exact ha.symm
    · rw [right _ hx,right _ hy]; exact ga (by exact exy)
  · intro x hx; by_cases h : x ∈ A
    · rw [left _ h]; exact hxy (fs ⟨x,h⟩ (fun e ↦ hx (congrArg Subtype.val e)))
    · rw [right _ h]; exact (mem_sdiff.mp (Rrange ⟨x,h⟩)).1
end
end Interval548

universe u v
namespace Interval548
open Finset SimpleGraph
noncomputable section
lemma place_triv {W V : Type*} (T : SimpleGraph W) (r : W) (h : ∀ x, x = r)
    (G : SimpleGraph V) (u : V) (X : Finset V) : Place T r G u X := by
  exact ⟨fun _ ↦ u, fun {a b} _ ↦ (h a).trans (h b).symm, fun {a b} hab ↦
    (hab.ne ((h a).trans (h b).symm)).elim, rfl, fun a ha ↦ (ha (h a)).elim⟩
variable {V : Type u} [DecidableEq V] [Fintype V]
attribute [local instance] Classical.propDecidable
-- Cut any incident root edge. If the forest root is isolated, partition it off
-- and impose one virtual stem (a sufficient, not necessary, gluing condition).
lemma forest_bound_aux (G : SimpleGraph V) (t : ℕ) :
    ∀ (W : Type v) [Fintype W] (T : SimpleGraph W) (r : W), Fintype.card W = t → T.IsAcyclic →
      score G (Place T r G) ≤ (t-1) * unitCost V := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro W _ T r hw ht
    by_cases hn : ∃ x : W, x ≠ r
    · obtain ⟨A,s,hr,hs,hcut⟩ := cut_exists T ht r hn
      let a := Fintype.card A
      let b := Fintype.card ↑Aᶜ
      have hsum : a + b = t := by
        calc a + b = Fintype.card (↑A ⊕ ↑Aᶜ) := Fintype.card_sum.symm
             _ = Fintype.card W := Fintype.card_congr (Equiv.sumCompl (·∈A))
             _ = _ := hw
      have h1 : 0<a := Fintype.card_pos_iff.mpr ⟨⟨r,hr⟩⟩
      have h2 : 0<b := Fintype.card_pos_iff.mpr ⟨⟨s,hs⟩⟩
      let P := Place (T.induce A) ⟨r,hr⟩ G
      let Q := Place (T.induce Aᶜ) ⟨s,hs⟩ G
      have lp : score G P ≤ (a-1)*unitCost V := ih a (by omega) A _ _ rfl (ht.induce A)
      have rp : score G Q ≤ (b-1)*unitCost V := ih b (by omega) ↑Aᶜ _ _ rfl (ht.induce Aᶜ)
      have hstem := stem_score G Q (mono_place _ _ G)
      have hsplit := branch_score G P (newRoot G Q) (Place T r G) (glue_parts T r s G A hr hs hcut)
      have hcount : t-1 = (a-1)+1+(b-1) := by omega
      calc _ ≤ _ := hsplit
           _ ≤ (a-1)*unitCost V + (unitCost V + (b-1)*unitCost V) := by omega
           _ = _ := by rw [hcount]; ring
    · push Not at hn
      have hall := place_triv T r hn G
      simp [score,row_eq,mass,fail,hall]

lemma all_bad_score (G : SimpleGraph V) (P : V → Finset V → Prop) (hn : 2 ≤ Fintype.card V)
    (bad : ∀ u v, G.Adj u v → ∀ X ⊆ pool u v, ¬P u X) :
    score G P = (2 * G.edgeFinset.card) * (Fintype.card V-1).factorial := by
  classical
  simp only [score, row_eq]
  rw [← G.sum_degrees_eq_twice_card_edges, sum_mul]
  apply sum_congr rfl; intro u _
  calc _ = ∑ v : V, if v ∈ G.neighborFinset u then (Fintype.card V-1).factorial else 0 := by
         apply sum_congr rfl; intro v _; simp only [G.mem_neighborFinset]; split_ifs with h
         · have hc : (pool u v).card+1 = Fintype.card V-1 := by
             simp only [pool,card_erase_of_mem (show v ∈ (univ : Finset V).erase u by simp [h.ne.symm]),
               card_erase_of_mem (mem_univ u), card_univ]; omega
           rw [mass_congr_on (g := fun _ ↦ 1) (fun X hX ↦ by simp [fail,bad u v h X hX]),mass_one,hc]
         · rfl
       _ = _ := by rw [sum_ite_mem]; simp
end
end Interval548

namespace Interval548
open Finset SimpleGraph
noncomputable section
variable {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem forbidden_bound [Nontrivial W] (T : SimpleGraph W) (G : SimpleGraph V) (ht : T.IsTree)
    (hn : 2 ≤ Fintype.card V) (missing : ¬T.IsContained G) :
    2 * G.edgeFinset.card ≤ (Fintype.card W-2)*Fintype.card V := by
  classical
  obtain ⟨z,hz⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨r,adj,onlyr⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
  let A : Set W := {z}
  have hr : r ∉ A := adj.ne.symm
  have hz' : z ∈ A := rfl
  have hcut : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x = z ∧ y = r := by
    rintro x (rfl : x = z) y _ h; exact ⟨rfl,onlyr y h⟩
  let Q := Place (T.induce Aᶜ) ⟨r,hr⟩ G
  have bad (u v : V) (h : G.Adj u v) (X : Finset V) (hx : X ⊆ pool u v) : ¬Q u X := by
    intro occ
    let Y : Finset V := univ.erase v
    have good : Place T z G v Y := by
      apply glue_parts T z r G A hz' hr hcut v ∅ Y (notMem_erase _ _) (empty_subset _)
      · exact place_triv _ _ (fun x ↦ Subtype.ext (show x.val = z from x.property)) G v ∅
      · simp only [sdiff_empty]; refine ⟨u,by simp [Y,h.ne],h.symm,?_⟩
        apply mono_place _ _ G u _ occ
        simpa [Y,pool,erasures univ u v] using hx
    obtain ⟨f,fi,fa,_,_⟩ := good
    exact missing ⟨⟨⟨f,@fa⟩,fi⟩⟩
  have e := all_bad_score G Q hn bad
  have hc : Fintype.card ↑Aᶜ = Fintype.card W - 1 := by
    change Fintype.card {x : W // ¬x=z} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  have b := forest_bound_aux G _ ↑Aᶜ (T.induce Aᶜ) ⟨r,hr⟩ hc (ht.isAcyclic.induce Aᶜ)
  change score G Q ≤ _ at b
  rw [e] at b
  apply Nat.le_of_mul_le_mul_right (c:=(Fintype.card V-1).factorial) _ (Nat.factorial_pos _)
  simpa only [unitCost,Nat.sub_sub,Nat.mul_assoc] using b

/-- The strict edge-count form of the Erdős–Sós bound. -/
theorem erdos_sos_strict (n k : ℕ) (hk : k+1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k:ℚ)-1)/2*n < (G.edgeSet.ncard:ℚ)) (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) :
    T.IsContained G := by
  classical
  by_cases h : k=0
  · subst k; have hsub : Subsingleton (Fin (0+1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hs : Subsingleton (SimpleGraph (Fin (0+1))) := SimpleGraph.subsingleton_iff.mpr hsub
    rw [show T=⊥ from hs.elim _ _, bot_isContained_iff_card_le]; simpa using hk
  · have : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    by_contra hh
    have b := forbidden_bound T G hT (by simp; omega) hh
    simp only [Fintype.card_fin] at b
    have q : (2:ℚ)*G.edgeFinset.card ≤ (((k+1-2:ℕ):ℚ))*n := by exact_mod_cast b
    have e : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    have hkq' : (k+1-2:ℕ)+1=k := by omega
    have hkq : (((k+1-2:ℕ):ℚ))+1=(k:ℚ) := by exact_mod_cast hkq'
    rw [e] at H; nlinarith

end
end Interval548
