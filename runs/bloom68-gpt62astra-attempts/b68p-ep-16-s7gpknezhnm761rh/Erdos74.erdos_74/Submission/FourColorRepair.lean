import Mathlib

/-!
# Four-color repair from local edge-bipartization bounds

We work with a finite set of constraints `(x, y)` asking that the colors of `x` and `y`
differ. The defect of a bit coloring is the number of unsatisfied constraints.

* On a neighborhood of bounded radius about a bounded number of centers, defect at
  least `t` is witnessed by a set of at most `bound t` constraints (`improve`, by
  contraposition). This uses a branching search over possible edge deletions.
* If there are no such witnesses, a coloring with `t` defects can be repaired locally
  using two additional colors (`repair`). Induct on `t`, repairing a better coloring
  inside a neighborhood of the defective edges and splicing along a clear layer.
-/

set_option linter.unusedSectionVars false

namespace Erdos74.Repair

universe u
variable {V : Type u}
abbrev Edges (V : Type u) := Finset (V × V)
variable [DecidableEq V]

def ends (E : Edges V) : Finset V := E.image Prod.fst ∪ E.image Prod.snd

def Proper {α : Type*} (c : V → α) (E : Edges V) := ∀ e ∈ E, c e.1 ≠ c e.2

def bad (c : V → Bool) (E : Edges V) : Edges V := E.filter (fun e ↦ c e.1 = c e.2)

theorem ends_mem {E : Edges V} {e} (he : e ∈ E) : e.1 ∈ ends E ∧ e.2 ∈ ends E :=
  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
   Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩

theorem card_ends (E : Edges V) : (ends E).card ≤ 2 * E.card :=
  (Finset.card_union_le _ _).trans (by simpa [two_mul] using
    (Nat.add_le_add (Finset.card_image_le (f := Prod.fst) (s := E))
      (Finset.card_image_le (f := Prod.snd) (s := E))))

theorem proper_mono {α : Type*} {E F : Edges V} {c : V → α} (hc : Proper c E) (h : F ⊆ E) : Proper c F :=
  fun e he ↦ hc e (h he)

theorem bad_mono {E F : Edges V} {c : V → Bool} (h : E ⊆ F) : bad c E ⊆ bad c F :=
  fun _ he ↦ Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

/-- Neighborhood of a center set at radius `r`, with undirected traversals. -/
def Near (E : Edges V) (T : Finset V) : ℕ → V → Prop
  | 0, x => x ∈ T
  | r+1, x => Near E T r x ∨ ∃ e ∈ E, (x = e.2 ∧ Near E T r e.1) ∨ (x = e.1 ∧ Near E T r e.2)

theorem near_up {E : Edges V} {T : Finset V} {r x} : Near E T r x → Near E T (r+1) x := Or.inl

theorem near_mono {E : Edges V} {T : Finset V} {r s x} (hrs : r ≤ s) (h : Near E T r x) : Near E T s x := by
  induction hrs with
  | refl => exact h
  | step _ ih => exact near_up ih

theorem near_self {E : Edges V} {T : Finset V} {x r} (h : x ∈ T) : Near E T r x := near_mono (Nat.zero_le _) h

theorem near_snd {E : Edges V} {T : Finset V} {e r} (h : e ∈ E) (hn : Near E T r e.1) : Near E T (r+1) e.2 :=
  Or.inr ⟨e, h, Or.inl ⟨rfl, hn⟩⟩

theorem near_fst {E : Edges V} {T : Finset V} {e r} (h : e ∈ E) (hn : Near E T r e.2) : Near E T (r+1) e.1 :=
  Or.inr ⟨e, h, Or.inr ⟨rfl, hn⟩⟩

/-- When an edge is removed, its endpoints become new centers. -/
theorem near_delete (E D : Edges V) (T : Finset V) (r) {x} (h : Near E T r x) :
    Near (E \ D) (T ∪ ends D) r x := by
  induction r generalizing x with
  | zero => exact Finset.mem_union_left _ h
  | succ r ih =>
    rcases h with h | ⟨e, he, (⟨rfl, hx⟩ | ⟨rfl, hx⟩)⟩
    · exact near_up (ih h)
    · by_cases hd : e ∈ D
      · exact near_self (Finset.mem_union_right _ (ends_mem hd).2)
      · exact near_snd (Finset.mem_sdiff.mpr ⟨he,hd⟩) (ih hx)
    · by_cases hd : e ∈ D
      · exact near_self (Finset.mem_union_right _ (ends_mem hd).1)
      · exact near_fst (Finset.mem_sdiff.mpr ⟨he,hd⟩) (ih hx)

/-- A parity certificate that a vertex's bit is determined by its center. -/
structure Pin (E : Edges V) (T : Finset V) (r : ℕ) (x : V) where
  root : ↥T
  decode : Bool → Bool
  Q : Edges V
  sub : Q ⊆ E
  size : Q.card ≤ r
  force : ∀ c : V → Bool, Proper c Q → c x = decode (c root.val)

private def pin_up {E : Edges V} {T : Finset V} {r x} (p : Pin E T r x) : Pin E T (r+1) x :=
  {p with size := p.size.trans (Nat.le_succ _)}

private def pin_step {E : Edges V} {T : Finset V} {r x y e} (p : Pin E T r x) (he : e∈E)
    (hxy : ∀ c : V → Bool, c e.1 ≠ c e.2 → c y ≠ c x) : Pin E T (r+1) y where
  root := p.root
  decode := fun b ↦ !(p.decode b)
  Q := insert e p.Q
  sub := Finset.insert_subset he p.sub
  size := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right p.size _)
  force := by
    intro c hc
    have h1 := hxy c (hc e (Finset.mem_insert_self _ _))
    have h2 := p.force c (proper_mono hc (Finset.subset_insert _ _))
    simpa [h2] using Bool.eq_not_of_ne h1

theorem pin_exists (E : Edges V) (T : Finset V) (r) {x} (h : Near E T r x) : Nonempty (Pin E T r x) := by
  induction r generalizing x with
  | zero => exact ⟨⟨⟨x,h⟩, id, ∅, Finset.empty_subset _, by simp, fun _ _ ↦ rfl⟩⟩
  | succ r ih =>
    rcases h with h | ⟨e,he,(⟨rfl,hx⟩ | ⟨rfl,hx⟩)⟩
    · exact ⟨pin_up (ih h).some⟩
    · exact ⟨pin_step (ih hx).some he (fun _ hn ↦ Ne.symm hn)⟩
    · exact ⟨pin_step (ih hx).some he (fun _ hn ↦ hn)⟩

/-- A bounded-radius non-bipartite graph has a bounded certificate: for each coloring
of its centers select an edge contradicting the predicted coloring and its two pin paths. -/
theorem short_obstruction (E : Edges V) (T : Finset V) (r : ℕ)
    (hr : ∀ e ∈ E, Near E T r e.1 ∧ Near E T r e.2)
    (hn : ∀ c : V → Bool, ¬ Proper c E) :
    ∃ Q : Edges V, Q ⊆ E ∧ Q.card ≤ 2 ^ T.card * (2*r+1) ∧ ∀ c : V → Bool, ¬ Proper c Q := by
  classical
  let pin (x : V) (h : Near E T r x) := (pin_exists E T r h).some
  let predict (b : ↥T → Bool) (x : V) : Bool := if h : Near E T r x then (pin x h).decode (b (pin x h).root) else false
  have fails (b : ↥T → Bool) : ∃ e ∈ E, predict b e.1 = predict b e.2 := by
    have h := hn (predict b)
    simpa [Proper] using h
  choose e hem heq using fails
  let p (b : ↥T → Bool) := pin (e b).1 (hr _ (hem b)).1
  let q (b : ↥T → Bool) := pin (e b).2 (hr _ (hem b)).2
  let block (b : ↥T → Bool) : Edges V := insert (e b) ((p b).Q ∪ (q b).Q)
  have hsub b : block b ⊆ E := Finset.insert_subset (hem b) (Finset.union_subset (p b).sub (q b).sub)
  have hsize b : (block b).card ≤ 2*r+1 := by
    have := (Finset.card_insert_le (e b) ((p b).Q ∪ (q b).Q)).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add (p b).size (q b).size)) 1)
    simpa [block,two_mul] using this
  refine ⟨Finset.univ.biUnion block, ?_, ?_, ?_⟩
  · intro a ha; obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp ha; exact hsub b hb
  · simpa using Finset.card_biUnion_le_card_mul Finset.univ block (2*r+1) (fun b _ ↦ hsize b)
  · intro c hc
    let b : ↥T → Bool := fun z ↦ c z.val
    have hok : Proper c (block b) := proper_mono hc (Finset.subset_biUnion_of_mem block (Finset.mem_univ b))
    have hxp := (p b).force c (proper_mono hok ((Finset.subset_union_left.trans (Finset.subset_insert _ _))))
    have hxq := (q b).force c (proper_mono hok ((Finset.subset_union_right.trans (Finset.subset_insert _ _))))
    have h := heq b
    simp only [predict,dif_pos (hr _ (hem b)).1,dif_pos (hr _ (hem b)).2] at h
    exact hok (e b) (Finset.mem_insert_self _ _) (hxp.trans (h.trans hxq.symm))

/-- Total number of possible constraints in a search tree. -/
def treeSize (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => M + M * treeSize M k

/-- Branch on which edge of a small obstruction is defective. Along each branch,
that edge is excluded from subsequent obstructions, so the defects are distinct. -/
theorem tree_obstruction (E : Edges V) (M t : ℕ)
    (h : ∀ D : Edges V, D.card < t → ∃ Q : Edges V, Q ⊆ E \ D ∧ Q.card ≤ M ∧ ∀ c : V → Bool, ¬ Proper c Q) :
    ∀ (k : ℕ) (D : Edges V), D.card + k ≤ t →
      ∃ F : Edges V, F ⊆ E \ D ∧ F.card ≤ treeSize M k ∧ ∀ c : V → Bool, k ≤ (bad c F).card := by
  classical
  intro k; induction k with
  | zero => intro D _; exact ⟨∅,Finset.empty_subset _,by simp [treeSize],fun _ ↦ Nat.zero_le _⟩
  | succ k ih =>
    intro D hD
    obtain ⟨Q,hQ,hsize,hnot⟩ := h D (by omega)
    have find (e : ↥Q) := ih (insert e.val D) (by have := Finset.card_insert_le e.val D; omega)
    choose F hsub hbound hcnt using find
    let S := Q ∪ Q.attach.biUnion F
    have subF (e : ↥Q) : F e ⊆ S := (Finset.subset_biUnion_of_mem F (Q.mem_attach e)).trans Finset.subset_union_right
    refine ⟨S, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hQ ha
      obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨haE,haD⟩ := Finset.mem_sdiff.mp (hsub e he)
      exact Finset.mem_sdiff.mpr ⟨haE, fun h1 ↦ haD (Finset.mem_insert_of_mem h1)⟩
    · calc S.card ≤ Q.card + (Q.attach.biUnion F).card := Finset.card_union_le _ _
           _ ≤ M + M * treeSize M k := Nat.add_le_add hsize ((Finset.card_biUnion_le_card_mul _ _ _ (fun e _ ↦ hbound e)).trans (by simpa using Nat.mul_le_mul_right (treeSize M k) hsize))
    · intro c
      obtain ⟨e0,he0,heq⟩ : ∃ e ∈ Q, c e.1 = c e.2 := by simpa [Proper] using hnot c
      let e : ↥Q := ⟨e0,he0⟩
      have heF : e0 ∉ bad c (F e) := fun hd ↦ (Finset.mem_sdiff.mp (hsub e (Finset.mem_filter.mp hd).1)).2 (Finset.mem_insert_self _ _)
      have heS : e0 ∈ bad c S := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ he0,heq⟩
      calc k+1 ≤ (bad c (F e)).card + 1 := Nat.add_le_add_right (hcnt e c) 1
           _ = (insert e0 (bad c (F e))).card := (Finset.card_insert_of_notMem heF).symm
           _ ≤ (bad c S).card := Finset.card_le_card (Finset.insert_subset heS (bad_mono (subF e)))

/-- Constants for the collar thickness and the size of its obstruction. -/
def rad : ℕ → ℕ
  | 0 => 0
  | t+1 => (2*(t+1)+1) * (2*rad t+1)

private theorem rad_step (t : ℕ) : rad t ≤ rad (t+1) := by simp [rad]; nlinarith

theorem rad_mono : Monotone rad := monotone_nat_of_le_succ rad_step

def branch (t : ℕ) := 2^(4*t) * (2 * rad t + 1)
def bound (t : ℕ) := treeSize (branch t) t

/-- Every sufficiently small constraint set has a bit coloring with fewer than `t`
monochromatic edges. The cutoff `bound t` will accommodate the entire search tree. -/
def Law (E : Edges V) : Prop := ∀ (t : ℕ), 0 < t → ∀ F ⊆ E, F.card ≤ bound t →
  ∃ c : V → Bool, (bad c F).card < t

theorem law_mono {E F : Edges V} (h : Law E) (hs : F ⊆ E) : Law F :=
  fun t ht A hA hn ↦ h t ht A (hA.trans hs) hn

/-- A collar covered by at most `2*t` balls admits a bit coloring with defect below
`t`: otherwise `tree_obstruction` would contradict `Law` on a bounded subset. -/
theorem improve (E : Edges V) (T : Finset V) (t : ℕ) (ht : 0<t)
    (hLaw : Law E) (hT : T.card ≤ 2*t)
    (hr : ∀ e∈E, Near E T (rad t) e.1 ∧ Near E T (rad t) e.2) :
    ∃ c : V → Bool, (bad c E).card < t := by
  classical
  by_contra! hbad
  have root (D : Edges V) (hD : D.card<t) :
      ∃ Q : Edges V, Q ⊆ E \ D ∧ Q.card ≤ branch t ∧ ∀ c : V → Bool, ¬ Proper c Q := by
    have hcent : (T ∪ ends D).card ≤ 4*t := by have := Finset.card_union_le T (ends D); have := card_ends D; omega
    have hn (c : V → Bool) (hc : Proper c (E \ D)) : False := by
      have mono : bad c E ⊆ D := by
        intro e he; obtain ⟨hem,heq⟩ := Finset.mem_filter.mp he; by_contra hd; exact hc e (Finset.mem_sdiff.mpr ⟨hem,hd⟩) heq
      have := Finset.card_le_card mono; exact (not_lt_of_ge (hbad c)) (this.trans_lt hD)
    obtain ⟨Q,hQ,hs,hnot⟩ := short_obstruction (E \ D) (T ∪ ends D) (rad t) (by
      intro e he; obtain ⟨h1,h2⟩ := hr _ (Finset.mem_sdiff.mp he).1
      exact ⟨near_delete E D T _ h1, near_delete E D T _ h2⟩) hn
    exact ⟨Q,hQ,hs.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcent)),hnot⟩
  obtain ⟨F,hF,hs,hcnt⟩ := tree_obstruction E (branch t) t root t ∅ (by simp)
  obtain ⟨c,hc⟩ := hLaw t ht F (by simpa using hF) hs
  exact (hcnt c).not_gt hc

noncomputable def collar (E : Edges V) (T : Finset V) (R : ℕ) : Edges V := by
  classical exact E.filter (fun e ↦ Near E T R e.1 ∧ Near E T R e.2)

private theorem mem_collar {E : Edges V} {T R e} :
    e ∈ collar E T R ↔ e∈E ∧ (Near E T R e.1 ∧ Near E T R e.2) := by classical exact Finset.mem_filter

private theorem near_collar {E : Edges V} {T r R x} (h : Near E T r x) (hle : r≤R) :
    Near (collar E T R) T r x := by
  induction r generalizing x with
  | zero => exact h
  | succ r ih =>
    rcases h with h | ⟨e,he,(⟨rfl,hx⟩ | ⟨rfl,hx⟩)⟩
    · exact near_up (ih h (by omega))
    · exact near_snd (mem_collar.mpr ⟨he,near_mono (by omega) hx,near_mono hle (near_snd he hx)⟩) (ih hx (by omega))
    · exact near_fst (mem_collar.mpr ⟨he,near_mono hle (near_fst he hx),near_mono (by omega) hx⟩) (ih hx (by omega))

noncomputable def layer (E : Edges V) (T : Finset V) (x : V) : ℕ := by
  classical exact if h : ∃ r, Near E T r x then Nat.find h else 0

private theorem layer_le {E : Edges V} {T r x} (h : Near E T r x) : layer E T x ≤ r := by
  classical simpa [layer, show ∃ s, Near E T s x from ⟨r,h⟩] using Nat.find_min' (p := fun s ↦ Near E T s x) ⟨r,h⟩ h

private theorem at_layer {E : Edges V} {T x} (h : ∃ r, Near E T r x) : Near E T (layer E T x) x := by
  classical simpa [layer,h] using Nat.find_spec h

private theorem layer_step {E : Edges V} {T : Finset V} (e : V × V) (he : e∈E) :
    layer E T e.1 ≤ layer E T e.2 + 1 ∧ layer E T e.2 ≤ layer E T e.1 + 1 := by
  classical
  by_cases hu : ∃ r, Near E T r e.1
  · obtain ⟨r,hr⟩ := hu
    exact ⟨layer_le (near_fst he (at_layer ⟨r+1,near_snd he hr⟩)), layer_le (near_snd he (at_layer ⟨r,hr⟩))⟩
  · have hv : ¬ ∃ r, Near E T r e.2 := fun ⟨r,h⟩ ↦ hu ⟨r+1,near_fst he h⟩
    simp [layer,hu,hv]

private theorem near_layers {F E : Edges V} {T S : Finset V} {r x} (hsub : F ⊆ E) (h : Near F S r x) :
    ∃ z ∈ S, layer E T x ≤ layer E T z + r ∧ layer E T z ≤ layer E T x + r := by
  induction r generalizing x with
  | zero => exact ⟨x,h,by omega,by omega⟩
  | succ r ih =>
    rcases h with h | ⟨e,he,(⟨rfl,hx⟩ | ⟨rfl,hx⟩)⟩
    · obtain ⟨z,hz,h1,h2⟩ := ih h; exact ⟨z,hz,by omega,by omega⟩
    · obtain ⟨z,hz,h1,h2⟩ := ih hx; obtain ⟨h3,h4⟩ := layer_step (T:=T) e (hsub he)
      exact ⟨z,hz,by omega,by omega⟩
    · obtain ⟨z,hz,h1,h2⟩ := ih hx; obtain ⟨h3,h4⟩ := layer_step (T:=T) e (hsub he)
      exact ⟨z,hz,by omega,by omega⟩

private def switch (a : Bool × Bool) : Bool × Bool := (!a.1, a.2)

private theorem switch_inj : Function.Injective switch := by
  apply Function.LeftInverse.injective (g:=switch); intro a; simp [switch]

/-- Repair a cut with `t` defective edges, changing colors only in a bounded
neighborhood of their endpoints. In that neighborhood we may use two extra colors. -/
theorem repair (t : ℕ) : ∀ (E : Edges V) (c : V → Bool), (bad c E).card = t → Law E →
    ∃ p : V → Bool × Bool, Proper p E ∧ ∀ x, ¬ Near E (ends (bad c E)) (rad t) x → p x = (false,c x) := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro E c hcnt hLaw
    cases t with
    | zero =>
      refine ⟨fun x ↦ (false,c x),?_,fun _ _ ↦ rfl⟩
      intro e he hsame
      have hb : e ∈ bad c E := Finset.mem_filter.mpr ⟨he,congrArg Prod.snd hsame⟩
      have := Finset.card_pos.mpr ⟨e,hb⟩; omega
    | succ k =>
      let T := ends (bad c E)
      let R := rad (k+1)
      let J := collar E T R
      have hJE : J ⊆ E := fun _ he ↦ (mem_collar.mp he).1
      have hJ := law_mono hLaw hJE
      obtain ⟨d,hd⟩ := improve J T (k+1) (by omega) hJ
        (by simpa [T,hcnt] using card_ends (bad c E)) (by
          intro e he; obtain ⟨hx,hy⟩ := (mem_collar.mp he).2
          exact ⟨near_collar hx (le_refl _),near_collar hy (le_refl _)⟩)
      let s := (bad d J).card
      let S := ends (bad d J)
      have hsk : s ≤ k := Nat.le_of_lt_succ hd
      have hrs := rad_mono hsk
      obtain ⟨p,hp,hfix⟩ := ih s hd J d rfl hJ
      -- Each defect endpoint of `d` rules out one block of layers. Take the
      -- middle layer of an empty block, beyond reach of the recursive changes.
      let L := 2*rad k+1
      let levels := S.image (fun x ↦ layer E T x / L)
      have hsize : levels.card ≤ 2*s := Finset.card_image_le.trans (card_ends _)
      obtain ⟨i,him,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:=levels) (t:=Finset.range (2*(k+1)+1)) (by rw [Finset.card_range]; omega)
      have hi' := Finset.mem_range.mp him
      let j := i*L + rad k
      have hjR : j ≤ R := by
        calc j ≤ (i+1)*L := by dsimp [j]; rw [Nat.succ_mul]; dsimp [L]; omega
             _ ≤ (2*(k+1)+1)*L := Nat.mul_le_mul_right L hi'
      have clear (x : V) (hx : layer E T x = j) : ¬ Near J S (rad s) x := by
        intro h
        obtain ⟨z,hz,h1,h2⟩ := near_layers (T:=T) hJE h
        have hzdiv : layer E T z / L = i := by
          apply Nat.div_eq_of_lt_le
          · dsimp [j] at hx; omega
          · rw [Nat.succ_mul]; dsimp [j] at hx; dsimp [L] at *; omega
        apply hi; exact Finset.mem_image.mpr ⟨z,hz,hzdiv⟩
      have boundary {x y : V} (hx : Near E T j x) (hy : ¬ Near E T j y)
          (hstep : ∀ r, Near E T r x → Near E T (r+1) y) : layer E T x = j := by
        apply le_antisymm (layer_le hx); by_contra! hlt
        exact hy (near_mono hlt (hstep _ (at_layer ⟨j,hx⟩)))
      -- Across this layer the inner coloring uses the other pair of colors.
      let color (x : V) := if Near E T j x then switch (p x) else (false,c x)
      refine ⟨color,?_,?_⟩
      · intro e he
        by_cases hx : Near E T j e.1 <;> by_cases hy : Near E T j e.2
        · have heJ : e∈J := mem_collar.mpr ⟨he,near_mono hjR hx,near_mono hjR hy⟩
          simpa [color,hx,hy] using (fun h ↦ hp _ heJ (switch_inj h) : switch (p e.1) ≠ switch (p e.2))
        · have hfix' := hfix _ (clear _ (boundary hx hy (fun _ ↦ near_snd he)))
          simp [color,hx,hy,hfix',switch]
        · have hfix' := hfix _ (clear _ (boundary hy hx (fun _ ↦ near_fst he)))
          simp [color,hx,hy,hfix',switch]
        · have hne : c e.1 ≠ c e.2 := fun h ↦ hx (near_self (ends_mem (Finset.mem_filter.mpr ⟨he,h⟩ : e ∈ bad c E)).1)
          simp [color,hx,hy,hne]
      · intro x hn
        have hx : ¬ Near E T j x := fun h ↦ hn (near_mono hjR h)
        simp [color,hx]

theorem four_of_law (E : Edges V) (h : Law E) : ∃ p : V → Bool × Bool, Proper p E := by
  obtain ⟨p,hp,_⟩ := repair _ E (fun _ ↦ false) rfl h
  exact ⟨p,hp⟩

end Erdos74.Repair
