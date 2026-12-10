import Submission.RichMark14

/-! # Greedy placement of independently avoidable marked incidences

After choosing the unary leader palettes, we may place the (finitely many) matching
incidences one at a time. A uniform finite forbidden-set budget is enough. -/

namespace Erdos713.Mark
open SimpleGraph Finset Function

universe u v w
variable {U : Type u} {I : Type v} {V : Type w} {G : SimpleGraph V} {d m : ℕ}

lemma PagePalette.card_foot_le {x y : V} (P : PagePalette G m x y) : P.foot.card ≤ 2*m+2 := by
  classical
  have h₁ := card_insert_le x (insert y (univ.map P.slots))
  have h₂ := card_insert_le y (univ.map P.slots)
  simp only [card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h₂
  dsimp only [foot]; omega

/-- One matching incidence with its two double-witness arms directed toward fixed leaders `A`.
The two palettes on any one side may intersect anywhere. -/
structure IncPalette (G : SimpleGraph V) (m : ℕ) (A : Bool → V) where
  anchor : Bool → V
  witness : Bool → Bool → V
  pal : ∀ s z, PagePalette G m (anchor s) (witness s z)
  link : ∀ s z, G.Adj (A s) (witness s z)
  matching : G.Adj (anchor false) (anchor true)
  sib : ∀ s, witness s false ≠ witness s true
  cross : ∀ z z', Disjoint (pal false z).foot (pal true z').foot

variable {A : Bool → V}

/-- All labels consumed by the incidence except its prescribed leaders. -/
noncomputable def IncPalette.foot (P : IncPalette G m A) : Finset V := by
  classical exact (univ : Finset (Bool × Bool)).biUnion fun e ↦ (P.pal e.1 e.2).foot

theorem IncPalette.le_foot (P : IncPalette G m A) (s z : Bool) : (P.pal s z).foot ⊆ P.foot := by
  classical exact subset_biUnion_of_mem (fun e : Bool × Bool ↦ (P.pal e.1 e.2).foot) (mem_univ (s,z))

theorem IncPalette.card_foot_le (P : IncPalette G m A) : P.foot.card ≤ 4*(2*m+2) := by
  classical
  calc
    P.foot.card ≤ ∑ e : Bool × Bool, (P.pal e.1 e.2).foot.card := card_biUnion_le
    _ ≤ ∑ _ : Bool × Bool, (2*m+2) := sum_le_sum fun _ _ ↦ PagePalette.card_foot_le _
    _ = 4*(2*m+2) := by simp

/-- Each local plan avoids every forbidden set of the stated size; hence choose them
jointly disjoint and avoiding `K`. No independence or probability formalism is needed. -/
private theorem choose_avoiding_plans [Fintype I] {B : I → Type*} (K : Finset V) (b : ℕ)
    (f : (i : I) → B i → Finset V) (hc : ∀ i p, (f i p).card ≤ b)
    (oracle : ∀ i (T : Finset V), T.card ≤ K.card + Fintype.card I * b →
      ∃ p : B i, Disjoint (f i p) T) :
    ∃ plan : (i : I) → B i, (∀ i, Disjoint (f i (plan i)) K) ∧
      Pairwise fun i j ↦ Disjoint (f i (plan i)) (f j (plan j)) := by
  classical
  have work (S : Finset I) : ∃ p : (i : I) → B i, (∀ i ∈ S, Disjoint (f i (p i)) K) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i (p i)) (f j (p j)) := by
    induction S using Finset.induction_on with
    | empty =>
      choose p _ using fun i ↦ oracle i ∅ (by simp)
      exact ⟨p, by simp, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨p,hp,hp'⟩ := ih
      let F := S.biUnion fun j ↦ f j (p j)
      let T := K ∪ F
      have hT : T.card ≤ K.card + Fintype.card I * b := by
        calc
          T.card ≤ K.card + F.card := card_union_le ..
          _ ≤ K.card + ∑ j ∈ S, (f j (p j)).card := Nat.add_le_add_left card_biUnion_le _
          _ ≤ K.card + ∑ _j ∈ S, b := Nat.add_le_add_left (sum_le_sum fun j _ ↦ hc j _) _
          _ = K.card + S.card * b := by simp
          _ ≤ _ := by gcongr; exact card_le_univ S
      obtain ⟨p₀,hp₀⟩ := oracle i T hT
      have Ksub : K ⊆ T := subset_union_left
      have Fsub (j : I) (hj : j ∈ S) : f j (p j) ⊆ T := (subset_biUnion_of_mem (fun k ↦ f k (p k)) hj).trans subset_union_right
      refine ⟨update p i p₀, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simpa using hp₀.mono_right Ksub
        · simpa [ne_of_mem_of_not_mem hj hi] using hp j hj
      · intro j hj k hk hne
        rcases mem_insert.mp hj with rfl|hj <;> rcases mem_insert.mp hk with rfl|hk
        · exact (hne rfl).elim
        · simpa [hne.symm] using hp₀.mono_right (Fsub k hk)
        · simpa [hne] using (hp₀.mono_right (Fsub j ‹j ∈ S›)).symm
        · simpa [ne_of_mem_of_not_mem hj hi, ne_of_mem_of_not_mem hk hi] using hp' j hj k hk hne
  obtain ⟨p,hK,hpair⟩ := work univ
  exact ⟨p, fun i ↦ hK i (mem_univ _), fun i j h ↦ hpair i (mem_univ _) j (mem_univ _) h⟩

/-- Finite endpoint of rich-spine transfer: the unary palettes are disjoint; each incidence
can avoid any prescribed bounded forbidden set. The conclusion is an *ordinary* copy in `G`. -/
theorem of_incidence_oracles [Fintype U] [Fintype I] (ends : I → Bool → U) (hs : 2*d+3 ≤ m)
    (head tip : U → V) (unary : ∀ u, PagePalette G m (head u) (tip u))
    (sepU : Pairwise fun u v ↦ Disjoint (unary u).foot (unary v).foot)
    (oracle : ∀ (i : I) (T : Finset V), T.card ≤ (Fintype.card U + 4*Fintype.card I)*(2*m+2) →
      ∃ P : IncPalette G m (fun s ↦ head (ends i s)), Disjoint P.foot T) : H ends d ⊑ G := by
  classical
  let K : Finset V := univ.biUnion fun u ↦ (unary u).foot
  have Ksub (u : U) : (unary u).foot ⊆ K := subset_biUnion_of_mem (fun v ↦ (unary v).foot) (mem_univ u)
  have hK : K.card ≤ Fintype.card U*(2*m+2) := by
    calc
      K.card ≤ ∑ u, (unary u).foot.card := card_biUnion_le
      _ ≤ ∑ _ : U, (2*m+2) := sum_le_sum fun _ _ ↦ PagePalette.card_foot_le _
      _ = _ := by simp
  obtain ⟨p,hp,hpair⟩ := choose_avoiding_plans K (4*(2*m+2))
    (fun (i : I) (P : IncPalette G m (fun s ↦ head (ends i s))) ↦ P.foot)
    (fun _ P ↦ P.card_foot_le) (fun i T ht ↦ oracle i T (by
      calc
        T.card ≤ _ := ht
        _ ≤ Fintype.card U*(2*m+2) + Fintype.card I*(4*(2*m+2)) := by gcongr
        _ = _ := by ring))
  let a : Core U I → V
    | .head u => head u
    | .tip u => tip u
    | .anchor i s => (p i).anchor s
    | .wit i s z => (p i).witness s z
  let P : ∀ c : Center U I, PagePalette G m (a c.root) (a c.tip)
    | .unary u => unary u
    | .binary i s z => (p i).pal s z
  apply of_clean_palettes a P ends hs (fun i ↦ (p i).link) (fun i ↦ (p i).matching) _ (fun i ↦ (p i).sib)
  intro c c' hc
  cases c with
  | unary u =>
    cases c' with
    | unary u' => exact sepU (fun h ↦ hc (h ▸ rfl))
    | binary i s z => exact ((hp i).mono ((p i).le_foot s z) (Ksub u)).symm
  | binary i s z =>
    cases c' with
    | unary u => exact (hp i).mono ((p i).le_foot s z) (Ksub u)
    | binary j t w =>
      by_cases hij : i = j
      · subst j
        cases s <;> cases t
        all_goals
          first
          | exact (hc rfl).elim
          | exact (p i).cross z w
          | exact ((p i).cross w z).symm
      · exact (hpair hij).mono ((p i).le_foot s z) ((p j).le_foot t w)

end Erdos713.Mark
