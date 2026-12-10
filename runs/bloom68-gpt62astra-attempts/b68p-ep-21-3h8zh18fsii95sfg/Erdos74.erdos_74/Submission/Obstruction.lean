import Mathlib

/-!
# A slowly growing obstruction to local bipartiteness

We work on finite sets of edge indices with a map to pairs of endpoints. A bad
edge is one whose endpoints have the same color in a binary vertex coloring.
`Thin` bounds the minimum number of bad edges on all sufficiently small sets.

* `small_repair` uses a bounded witness tree to decrease the defect budget when
  the edge endpoints lie near a bounded number of centers.
* `palette_induction` turns this decrease into a proper four-coloring.
* `obstruction` is a positive function tending to infinity which stays below `p`
  on the vertex counts needed to test thinness for `p > 1`.
-/

open Filter

namespace Obstruct74
open Finset
open scoped Classical
noncomputable section
variable {V I : Type*}

/-- An edge indexed by `i : I` has endpoints `(N i).1` and `(N i).2`. -/
abbrev Net (I V : Type*) := I → V × V

def ends (N : Net I V) (E : Finset I) : Finset V :=
  E.image (fun e ↦ (N e).1) ∪ E.image (fun e ↦ (N e).2)

def bad (N : Net I V) (c : V → Bool) (E : Finset I) : Finset I :=
  E.filter (fun e ↦ c (N e).1 = c (N e).2)

def Proper {α : Type*} (N : Net I V) (E : Finset I) (c : V → α) : Prop :=
  ∀ e ∈ E, c (N e).1 ≠ c (N e).2

def Link (N : Net I V) (e : I) (v w : V) : Prop :=
  N e = (v,w) ∨ N e = (w,v)

lemma Link.symm {N : Net I V} {e v w} (h : Link N e v w) : Link N e w v := Or.symm h

lemma fst_end (N : Net I V) {E : Finset I} {e : I} (he : e ∈ E) : (N e).1 ∈ ends N E :=
  mem_union_left _ (mem_image_of_mem _ he)
lemma snd_end (N : Net I V) {E : Finset I} {e : I} (he : e ∈ E) : (N e).2 ∈ ends N E :=
  mem_union_right _ (mem_image_of_mem _ he)
lemma card_ends_le (N : Net I V) (E : Finset I) : (ends N E).card ≤ 2 * E.card := by
  unfold ends
  grw [card_union_le, card_image_le, card_image_le]; omega
lemma Link.mem_right {N : Net I V} {E : Finset I} {e v w} (h : Link N e v w) (he : e ∈ E) : w ∈ ends N E := by
  rcases h with h|h
  · simpa [h] using snd_end N he
  · simpa [h] using fst_end N he

/-- Reachability from the centers `S` in at most the given number of steps. -/
inductive Near (N : Net I V) (E : Finset I) (S : Finset V) : ℕ → V → Prop
| root {n v} (h : v ∈ S) : Near N E S n v
| step {n e v w} (he : e ∈ E) (hvw : Link N e v w) (h : Near N E S n v) : Near N E S (n+1) w

variable {N : Net I V} {E D : Finset I} {S : Finset V} {n r : ℕ} {v : V}
lemma Near.mono_rad (h : Near N E S n v) (hr : n ≤ r) : Near N E S r v := by
  induction h generalizing r with
  | root hv => exact .root hv
  | step he l _ ih =>
    cases r with
    | zero => omega
    | succ r => exact .step he l (ih (by omega))

lemma Near.delete (h : Near N E S n v) (D : Finset I) : Near N (E \ D) (S ∪ ends N D) n v := by
  induction h with
  | root hv => exact .root (mem_union_left _ hv)
  | @step n e v w he l h ih =>
    by_cases hd : e ∈ D
    · exact .root (mem_union_right _ (l.mem_right hd))
    · exact .step (mem_sdiff.mpr ⟨he, hd⟩) l ih

/-- Bad-edge budgets and witness edge count. -/
def radius : ℕ → ℕ
| 0 => 0
| k+1 => 2*k*(2 * radius k + 1) + radius k

def limit (p : ℕ) := 2^(4*p) * (2 * radius p + 1)
def size (L : ℕ) : ℕ → ℕ
| 0 => 0
| t+1 => L + L * size L t

def cap (p : ℕ) := size (limit p) p

/-- Every small enough edge set has a binary coloring with fewer than `p` defects.
For `p = 1` the small-radius repair will instead use looplessness. -/
def Thin (N : Net I V) (E : Finset I) : Prop :=
  (∀ e ∈ E, (N e).1 ≠ (N e).2) ∧
  ∀ (p : ℕ), 1 < p → ∀ Z ⊆ E, Z.card ≤ cap p → ∃ c, (bad N c Z).card < p

lemma Thin.mono {A : Finset I} (h : Thin N E) (hA : A ⊆ E) : Thin N A :=
  ⟨fun e he ↦ h.1 e (hA he), fun p hp Z hZ ↦ h.2 p hp Z (Subset.trans hZ hA)⟩

end
end Obstruct74

namespace Obstruct74
open Finset
open scoped Classical
noncomputable section
variable {V I : Type*} {N : Net I V} {E D : Finset I} {S : Finset V} {n : ℕ} {v : V}

/-- A short path to a center determines the endpoint color in any proper binary coloring. -/
lemma Near.certificate (h : Near N E S n v) :
    ∃ u ∈ S, ∃ Q ⊆ E, Q.card ≤ n ∧ ∃ b : Bool → Bool, ∀ c : V → Bool, Proper N Q c → c v = b (c u) := by
  induction h with
  | root hv => exact ⟨_, hv, ∅, empty_subset _, by simp, id, fun _ _ ↦ rfl⟩
  | @step n e x y he l h ih =>
    obtain ⟨u, hu, Q, hQ, hn, b, hb⟩ := ih
    refine ⟨u, hu, insert e Q, insert_subset he hQ, (card_insert_le e Q).trans (by omega),
      fun a ↦ !(b a), ?_⟩
    intro c hc
    have hne := hc e (mem_insert_self _ _)
    have hxy : c x ≠ c y := by rcases l with l|l <;> simp_all [ne_comm]
    change c y = !(b (c u))
    rw [← hb c (fun z hz ↦ hc z (mem_insert_of_mem hz))]
    cases hx : c x <;> cases hy : c y <;> simp_all

/-- A graph covered by `m` radius-`R` balls has a bounded obstruction to bipartiteness. -/
lemma bounded_nonbip {R : ℕ} (hd : ∀ v ∈ ends N E, Near N E S R v)
    (hb : ∀ c : V → Bool, ∃ e ∈ E, c (N e).1 = c (N e).2) :
    ∃ X ⊆ E, X.card ≤ 2^S.card * (2*R+1) ∧ ∀ c : V → Bool, ∃ e ∈ X, c (N e).1 = c (N e).2 := by
  choose u hu Q hQ hQc trans htrans using fun x (hx : x ∈ ends N E) ↦ (hd x hx).certificate
  let predict (a : S → Bool) (x : V) : Bool :=
    if hx : x ∈ ends N E then trans x hx (a ⟨u x hx, hu x hx⟩) else false
  choose e he heq using fun a : S → Bool ↦ hb (predict a)
  let A (a : S → Bool) := insert (e a) (Q _ (fst_end N (he a)) ∪ Q _ (snd_end N (he a)))
  refine ⟨univ.biUnion A, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
    have hh : A a ⊆ E := insert_subset (he a) (union_subset (hQ _ _) (hQ _ _))
    exact hh ha
  · have hh (a : S → Bool) : (A a).card ≤ 2*R+1 := by
      dsimp [A]; grw [card_insert_le, card_union_le, hQc, hQc]; omega
    simpa using card_biUnion_le_card_mul univ A _ (fun a _ ↦ hh a)
  · intro c
    by_contra! h
    let a : S → Bool := fun s ↦ c s
    have hA : Proper N (A a) c := fun i hi ↦ h i (mem_biUnion.mpr ⟨a, mem_univ _, hi⟩)
    have eqx (x : V) (hx : x ∈ ends N E) (hqx : Q x hx ⊆ A a) : c x = predict a x := by
      simpa [predict, hx, a] using htrans x hx c (fun i hi ↦ hA i (hqx hi))
    have h1 := eqx _ (fst_end N (he a)) (Subset.trans subset_union_left (subset_insert ..))
    have h2 := eqx _ (snd_end N (he a)) (Subset.trans subset_union_right (subset_insert ..))
    exact (hA (e a) (mem_insert_self ..)) (h1.trans ((heq a).trans h2.symm))

/-- Branch on an edge of a small obstruction after each candidate deletion. -/
lemma branch {p L : ℕ}
    (h : ∀ D ⊆ E, D.card < p → ∃ X ⊆ E \ D, X.card ≤ L ∧
             ∀ c : V → Bool, ∃ e ∈ X, c (N e).1 = c (N e).2) :
    ∀ t (D : Finset I), D ⊆ E → D.card+t ≤ p → ∃ Z ⊆ E \ D,
      Z.card ≤ size L t ∧ ∀ c, t ≤ (bad N c Z).card := by
  intro t
  induction t with
  | zero => intro D _ _; exact ⟨∅, empty_subset _, by simp [size], fun _ ↦ Nat.zero_le _⟩
  | succ t ih =>
    intro D hd hp
    obtain ⟨X,hX,hL,hbad⟩ := h D hd (by omega)
    have aux (e : X) := ih (insert (e : I) D) (insert_subset (mem_sdiff.mp (hX e.2)).1 hd)
      (by have := card_insert_le (e : I) D; omega)
    choose W hW hsize hmany using aux
    let Z := X ∪ univ.biUnion W
    have hWZ (e : X) : W e ⊆ Z := fun i hi ↦ mem_union_right _ (mem_biUnion.mpr ⟨e, mem_univ _, hi⟩)
    refine ⟨Z, union_subset hX ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨e,_,he⟩ := mem_biUnion.mp hi
      have h' := mem_sdiff.mp (hW e he)
      exact mem_sdiff.mpr ⟨h'.1, fun hh ↦ h'.2 (mem_insert_of_mem hh)⟩
    · have bound := card_biUnion_le_card_mul univ W _ (fun e _ ↦ hsize e)
      simp at bound
      dsimp [Z, size]; grw [card_union_le, bound, hL]
    · intro c
      obtain ⟨e, he, hc⟩ := hbad c
      let i : X := ⟨e,he⟩
      have hnot : e ∉ bad N c (W i) := by
        intro h'
        exact (mem_sdiff.mp (hW i (mem_filter.mp h').1)).2 (mem_insert_self ..)
      have hin : insert e (bad N c (W i)) ⊆ bad N c Z := by
        apply insert_subset
        · exact mem_filter.mpr ⟨mem_union_left _ he, hc⟩
        · exact filter_subset_filter _ (hWZ i)
      have hcard := card_le_card hin
      rw [card_insert_of_notMem hnot] at hcard
      have := hmany i c; omega

/-- In a thin graph covered by `2*p` balls of radius `radius p`, the defect is less than `p`.
Otherwise, even after fewer than `p` deletions we get a bounded nonbipartite witness.
Branching on its edges gives an obstruction to thinness. -/
lemma small_repair {p : ℕ} (hp : 0 < p) (hthin : Thin N E) (hS : S.card ≤ 2*p)
    (hdom : ∀ v ∈ ends N E, Near N E S (radius p) v) :
    ∃ c, (bad N c E).card < p := by
  by_cases hp2 : 1 < p
  swap
  · have e1 : p = 1 := by omega
    subst p
    have sub (v) (hv : v ∈ ends N E) : v ∈ S := by
      have h : Near N E S 0 v := hdom v hv
      cases h with | root h => exact h
    rcases E.eq_empty_or_nonempty with h|⟨e,he⟩
    · subst E; exact ⟨fun _ ↦ false, by simp [bad]⟩
    let a := (N e).1
    let b := (N e).2
    have hab : a ≠ b := hthin.1 e he
    have hs : ({a,b} : Finset V) ⊆ S := insert_subset (sub _ (fst_end N he)) (singleton_subset_iff.mpr (sub _ (snd_end N he)))
    have eq : S = {a,b} := (eq_of_subset_of_card_le hs (by simpa [hab] using hS)).symm
    let c (x : V) : Bool := decide (x=a)
    refine ⟨c, ?_⟩
    suffices hem : bad N c E = ∅ by simp [hem]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    have no := hthin.1 i hi
    have h1 := sub _ (fst_end N hi); have h2 := sub _ (snd_end N hi)
    rw [eq,mem_insert,mem_singleton] at h1 h2
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp_all [c]
  by_contra! hno
  have node (D : Finset I) (_ : D ⊆ E) (hD : D.card < p) :
      ∃ X ⊆ E \ D, X.card ≤ limit p ∧ ∀ c : V → Bool, ∃ e ∈ X, c (N e).1 = c (N e).2 := by
    have hdom' (v) (hv : v ∈ ends N (E \ D)) : Near N (E \ D) (S ∪ ends N D) (radius p) v := by
      apply Near.delete
      apply hdom
      simpa [ends] using (show v ∈ ends N E from
        union_subset_union (image_subset_image sdiff_subset) (image_subset_image sdiff_subset) hv)
    have hnon (c : V → Bool) : ∃ e ∈ E \ D, c (N e).1 = c (N e).2 := by
      by_contra! h
      have sub : bad N c E ⊆ D := by
        intro e he
        obtain ⟨he,hb⟩ := mem_filter.mp he
        exact by_contra fun hh ↦ h e (mem_sdiff.mpr ⟨he,hh⟩) hb
      have := card_le_card sub; have := hno c; omega
    obtain ⟨X,hX,hs,hb⟩ := bounded_nonbip hdom' hnon
    refine ⟨X,hX,hs.trans ?_,hb⟩
    have hc : (S ∪ ends N D).card ≤ 4*p := by grw [card_union_le, card_ends_le]; omega
    unfold limit; gcongr; norm_num
  obtain ⟨Z,hZ,hs,hb⟩ := branch node p ∅ (empty_subset _) (by simp)
  obtain ⟨c,hc⟩ := hthin.2 p hp2 Z (by simpa using hZ) hs
  exact (Nat.not_le_of_gt hc) (hb c)
end
end Obstruct74

namespace Obstruct74
open Finset
open scoped Classical
noncomputable section
variable {V I : Type*} {N : Net I V} {E : Finset I} {S : Finset V}

/-- Use a truncated distance to avoid issues for disconnected vertices. -/
private lemma depthEx (N : Net I V) (E : Finset I) (S : Finset V) (R : ℕ) (v : V) :
    ∃ n, Near N E S n v ∨ R < n := ⟨R+1, Or.inr (by omega)⟩
private def dep (N : Net I V) (E : Finset I) (S : Finset V) (R : ℕ) (v : V) := Nat.find (depthEx N E S R v)
private lemma dep_le {n R v} (h : Near N E S n v) : dep N E S R v ≤ n := Nat.find_min' _ (.inl h)
private lemma near_of_dep {n R v} (h : dep N E S R v ≤ n) (hr : n ≤ R) : Near N E S n v := by
  rcases Nat.find_spec (depthEx N E S R v) with h'|h'
  · exact h'.mono_rad h
  · change R < dep N E S R v at h'; omega
private lemma dep_lip {R e v w} (he : e ∈ E) (l : Link N e v w) : dep N E S R w ≤ dep N E S R v + 1 := by
  by_cases h : dep N E S R v ≤ R
  · exact dep_le (.step he l (near_of_dep (le_refl _) h))
  · have : dep N E S R w ≤ R+1 := Nat.find_min' _ (.inr (by omega))
    omega

lemma restrict_near {R n v} (h : Near N E S n v) (hr : n ≤ R) :
    Near N (E.filter (fun i ↦ dep N E S R (N i).1 ≤ R ∧ dep N E S R (N i).2 ≤ R)) S n v := by
  induction h with
  | root hv => exact .root hv
  | @step n e x y he l hn ih =>
    have hx := @dep_le _ _ N E S n R x hn
    have hy := @dep_le _ _ N E S (n+1) R y (.step he l hn)
    have ha : dep N E S R (N e).1 ≤ R ∧ dep N E S R (N e).2 ≤ R := by
      rcases l with h|h <;> simp [h] <;> omega
    exact .step (mem_filter.mpr ⟨he,ha⟩) l (ih (by omega))

lemma near_lip {A : Finset I} {T : Finset V} {n x} {d : V → ℕ}
    (lip : ∀ e ∈ A, ∀ x y, Link N e x y → d y ≤ d x + 1)
    (h : Near N A T n x) : ∃ z ∈ T, d z ≤ d x + n ∧ d x ≤ d z + n := by
  induction h with
  | root hz => exact ⟨_, hz, by omega, by omega⟩
  | step he l h ih =>
    obtain ⟨z,hz,h1,h2⟩ := ih
    have := lip _ he _ _ l; have := lip _ he _ _ l.symm
    exact ⟨z,hz,by omega,by omega⟩

/-- Repair a binary coloring using four colors, keeping it unchanged outside the
`radius k`-neighborhood of the original defects. In this neighborhood `shrink` reduces
the defect budget. After induction, one distance layer still uses only the first
palette. A palette swap inside this layer separates it from the exterior. -/
lemma palette_induction
    (shrink : ∀ (E : Finset I) (S : Finset V) (p : ℕ), 0 < p → Thin N E → S.card ≤ 2*p →
        (∀ v ∈ ends N E, Near N E S (radius p) v) → ∃ c, (bad N c E).card < p) :
    ∀ k (E : Finset I), Thin N E → ∀ b : V → Bool, (bad N b E).card ≤ k →
       ∃ d : V → Bool × Bool, Proper N E d ∧
         ∀ v, ¬ Near N E (ends N (bad N b E)) (radius k) v → d v = (false, b v) := by
  intro k
  induction k with
  | zero =>
    intro E _ b hb
    refine ⟨fun v ↦ (false,b v), ?_, fun _ _ ↦ rfl⟩
    intro e he
    simp only [ne_eq, Prod.mk.injEq, true_and]
    intro h
    have : e ∈ bad N b E := mem_filter.mpr ⟨he,h⟩
    have := card_pos.mpr ⟨_,this⟩; omega
  | succ k ih =>
    intro E hthin b hb
    let S := ends N (bad N b E)
    let R := radius (k+1)
    let d := dep N E S R
    let H := E.filter fun i ↦ d (N i).1 ≤ R ∧ d (N i).2 ≤ R
    have hHE : H ⊆ E := filter_subset ..
    have hS : S.card ≤ 2*(k+1) := (card_ends_le ..).trans (by omega)
    have hdom (x) (hx : x ∈ ends N H) : Near N H S R x := by
      apply restrict_near _ (le_refl _)
      apply near_of_dep _ (le_refl _)
      rcases mem_union.mp hx with h|h
      · obtain ⟨e,he,rfl⟩ := mem_image.mp h; exact (mem_filter.mp he).2.1
      · obtain ⟨e,he,rfl⟩ := mem_image.mp h; exact (mem_filter.mp he).2.2
    obtain ⟨b',hb'⟩ := shrink H S (k+1) (by omega) (hthin.mono hHE) hS hdom
    obtain ⟨c,hc,hfar⟩ := ih H (hthin.mono hHE) b' (by omega)
    let T := ends N (bad N b' H)
    let r := radius k
    let width := 2*r+1
    let forbid := T.image (fun z ↦ d z / width)
    have hf : forbid.card ≤ 2*k := card_image_le.trans ((card_ends_le ..).trans (by omega))
    obtain ⟨i,hi,hfree⟩ := exists_mem_notMem_of_card_lt_card (s:=forbid) (t:=range (2*k+1)) (by simpa using Nat.lt_succ_of_le hf)
    have hi' : i ≤ 2*k := by simpa using hi
    let t := i*width + r
    have ht : t ≤ R := by
      change i*width+r ≤ 2*k*width+r
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hi') _
    have lip (e : I) (he : e ∈ E) (x y : V) (l : Link N e x y) : d y ≤ d x + 1 := dep_lip he l
    have shell (x : V) (hx : d x = t) : (c x).1 = false := by
      have notNear : ¬Near N H T r x := by
        intro close
        obtain ⟨z,hz,h1,h2⟩ := near_lip (fun e he ↦ lip e (hHE he)) close
        rw [hx] at h1 h2
        have eqdiv : d z / width = i := Nat.div_eq_of_lt_le (by dsimp [t] at h2; omega)
          (by rw [Nat.add_mul, one_mul]; dsimp [t] at h1; dsimp [width] at *; omega)
        exact hfree (mem_image.mpr ⟨z,hz,eqdiv⟩)
      rw [hfar x notNear]
    let paint (x : V) : Bool × Bool := if d x ≤ t then (!(c x).1, (c x).2) else (false,b x)
    refine ⟨paint, ?_, ?_⟩
    · intro e he
      let x := (N e).1; let y := (N e).2
      have hxy : Link N e x y := Or.inl rfl
      have hx := lip e he _ _ hxy; have hy := lip e he _ _ hxy.symm
      change paint x ≠ paint y
      by_cases h1 : d x ≤ t <;> by_cases h2 : d y ≤ t
      · have hei : e ∈ H := mem_filter.mpr ⟨he,h1.trans ht,h2.trans ht⟩
        have := hc e hei
        simpa [paint,h1,h2,Prod.ext_iff, x, y] using this
      · have eq := shell x (by omega); simp [paint,h1,h2,eq]
      · have eq := shell y (by omega); simp [paint,h1,h2,eq]
      · have hne : b x ≠ b y := by
          intro hh
          have hm : e ∈ bad N b E := mem_filter.mpr ⟨he,hh⟩
          have h0 : d x ≤ 0 := dep_le (Near.root (fst_end N hm))
          omega
        simpa [paint,h1,h2] using hne
    · intro x hx
      have h' : ¬d x ≤ t := fun hh ↦ hx (near_of_dep hh ht |>.mono_rad ht)
      simp [paint,h']

end
end Obstruct74

namespace Obstruct74
open Finset Filter
open scoped Classical
noncomputable section

private lemma width_bound (k : ℕ) : 2 * radius k + 1 ≤ 2^(2*k^2) := by
  induction k with
  | zero => norm_num [radius]
  | succ k ih =>
    have hfac : 4*k+1 ≤ 2^(4*k+2) :=
      (show 4*k+1 ≤ 4*k+2 by omega).trans Nat.lt_two_pow_self.le
    calc
      2 * radius (k.succ) + 1 = (4*k+1)*(2 * radius k + 1) := by simp only [radius]; ring
      _ ≤ 2^(4*k+2) * 2^(2*k^2) := Nat.mul_le_mul hfac ih
      _ = _ := by rw [← pow_add]; congr 1; ring

private lemma size_bound {L : ℕ} (hL : 0 < L) (t : ℕ) : size L t ≤ (2*L)^t := by
  induction t with
  | zero => simp [size]
  | succ t ih =>
    have hbig : 1 ≤ (2*L)^t := one_le_pow₀ (by omega)
    calc
      size L (t+1) = L + L * size L t := rfl
      _ ≤ L*(2*L)^t + L*(2*L)^t := Nat.add_le_add (Nat.le_mul_of_pos_right _ hbig) (Nat.mul_le_mul_left _ ih)
      _ = _ := by rw [pow_succ]; ring

lemma cap_bound {p : ℕ} (hp : 0 < p) : 2*cap p ≤ 2^(8*p^3) := by
  have hp2 : p ≤ p^2 := Nat.le_self_pow (by decide) p
  have hp3 : p ≤ p^3 := Nat.le_self_pow (by decide) p
  have hL : limit p ≤ 2^(6*p^2) := calc
    _ ≤ 2^(4*p) * 2^(2*p^2) := Nat.mul_le_mul_left _ (width_bound _)
    _ = 2^(4*p+2*p^2) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h2L : 2 * limit p ≤ 2^(6*p^2+1) := by rw [pow_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_right 2 hL
  have hpos : 0 < limit p := by unfold limit; positivity
  calc
    2*cap p ≤ 2*(2*limit p)^p := Nat.mul_le_mul_left _ (size_bound hpos _)
    _ ≤ 2*(2^(6*p^2+1))^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2L p)
    _ = 2^((6*p^2+1)*p+1) := by rw [← pow_mul, pow_succ (2 : ℕ) ((6*p^2+1)*p), mul_comm 2]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- The threshold for allowing a `k+1`st edge deletion. -/
def thresh (k : ℕ) := 2^(8*(k+1)^3)
private lemma exists_thresh (n : ℕ) : ∃ k, n ≤ thresh k := by
  refine ⟨n, Nat.lt_two_pow_self.le.trans ?_⟩
  unfold thresh
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.le_self_pow (n:=3) (by decide) (n+1); omega)
/-- Number of positive `p` such that `2^(8*p^3) < n`. -/
private def raw (n : ℕ) := Nat.find (exists_thresh n)
/-- A positive, slowly divergent obstruction. -/
def obstruction (n : ℕ) := max 1 (raw n)
lemma obstruction_lt {n p : ℕ} (hp : 1<p) (hn : n ≤ 2*cap p) : obstruction n < p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have h : n ≤ thresh k := hn.trans (cap_bound (by omega))
  exact max_lt hp (Nat.lt_succ_of_le (Nat.find_min' _ h))
lemma obstruction_tendsto : Tendsto obstruction atTop atTop := by
  refine tendsto_atTop_atTop.2 (fun b ↦ ⟨(range b).sup thresh + 1, fun n hn ↦ ?_⟩)
  by_contra! h
  have hraw : raw n < b := (le_max_right 1 _).trans_lt h
  have hle : thresh (raw n) ≤ (range b).sup thresh := le_sup (mem_range.mpr hraw)
  have hge : n ≤ thresh (raw n) := Nat.find_spec (exists_thresh n)
  omega
end
end Obstruct74
