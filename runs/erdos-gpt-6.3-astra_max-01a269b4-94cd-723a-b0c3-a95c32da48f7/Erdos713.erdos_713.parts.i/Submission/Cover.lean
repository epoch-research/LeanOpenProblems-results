import Submission.Rainbow

/-!
# Covering bipartite edges by tags at their opposite endpoints

We separate the forbidden sets from the tags within each color class. In a class
with no rainbow cycle, we repeatedly remove edges hit by a single tag at a fixed
endpoint. The degree plus one is a potential bounding the number of times the
same endpoint is used.
-/

namespace EP713
open Finset
open scoped Classical
noncomputable section
namespace Cover

variable {V W E : Type}

section Edges
variable (src : E → Bool → V) (tag : E → Bool → Finset W)

/-- All edges in `S` incident to a particular copy of a vertex. -/
def incident (S : Finset E) (p : Bool × V) : Finset E :=
  S.filter fun e => src e p.1 = p.2

/-- The incident edges covered by placing `w` on the list of `p`. -/
def struck (S : Finset E) (p : Bool × V) (w : W) : Finset E :=
  (incident src S p).filter fun e => w ∈ tag e (!p.1)

/-- Count arcs on a specified side by their underlying edges. -/
lemma arc_count {S T : Finset E} (i : Bool) (A : Finset (↥S × Bool)) (ht : T ⊆ S)
    (ha : ∀ a, a ∈ A ↔ a.2 = i ∧ a.1.val ∈ T) : #A = #T := by
  apply card_bij (fun a _ => a.1.val)
  · exact fun a h => ((ha a).mp h).2
  · intro a ha' b hb' heq
    exact Prod.ext (Subtype.ext heq) (((ha a).mp ha').1.trans ((ha b).mp hb').1.symm)
  · intro e he
    exact ⟨(⟨e, ht he⟩, i), (ha _).mpr ⟨rfl, he⟩, rfl⟩

/-- If no single tag covers a large share of a star, the two orientations
of each edge give the arc system needed by `rainbow_cycle`. -/
lemma heavy_or_cycle [Fintype V] {S : Finset E} (hS : S.Nonempty)
    {m b : ℕ} (hm : 2 ≤ m) [NeZero (2*m)] (hb : ∀ e i, (tag e i).card ≤ b)
    {ε : ℝ} (hε : 0 < ε)
    (hsmall : (100 * (m : ℝ)^4 * (b+1 : ℝ)^2 * ε)^m * (2 * Fintype.card V) < 1) :
    (∃ p w, ε * #(incident src S p) < (#(struck src tag S p w) : ℝ)) ∨
    ∃ (a : Fin (2*m) → E) (i : Fin (2*m) → Bool), (∀ j, a j ∈ S) ∧
      (∀ j, (!(i j)) = i (j+1)) ∧ (∀ j, src (a j) (!(i j)) = src (a (j+1)) (i (j+1))) ∧
      (∀ j k, j ≠ k → Disjoint (tag (a j) (i j)) (tag (a k) (i k))) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  let s : ↥S × Bool → Bool × V := fun a => (a.2, src a.1.val a.2)
  let rev : ↥S × Bool → ↥S × Bool := fun a => (a.1, !a.2)
  let labels : ↥S × Bool → Finset W := fun a => tag a.1.val a.2
  have hrev : Function.Involutive rev := fun a => by simp [rev]
  obtain ⟨e,he⟩ := hS
  let : Nonempty (↥S × Bool) := ⟨(⟨e,he⟩,false)⟩
  have hsm : (100 * (m : ℝ)^4 * (b+1 : ℝ)^2 * ε)^m * Fintype.card (Bool × V) < 1 := by
    simpa only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] using hsmall
  apply Exists.elim (rainbow_cycle s rev hrev labels m b hm (fun a => hb _ _) ε hε ?_ hsm)
  · rintro f ⟨hf,hd⟩
    exact ⟨fun j => (f j).1.val, fun j => (f j).2, fun j => (f j).1.property,
      fun j => congrArg Prod.fst (hf j), fun j => congrArg Prod.snd (hf j), hd⟩
  · rintro ⟨i,v⟩ w
    have hc : (#(struck src tag S (i,v) w) : ℝ) ≤ ε * #(incident src S (i,v)) :=
      le_of_not_gt fun h => hn ⟨(i,v), w, h⟩
    refine le_trans (le_of_eq ?_) (le_trans hc (le_of_eq ?_))
    · apply congrArg (fun n : ℕ => (n : ℝ))
      apply arc_count i _ ((filter_subset _ _).trans (filter_subset _ _))
      rintro ⟨⟨e,he⟩,j⟩
      simp [s, labels, rev, he, and_assoc]
      rintro rfl; rfl
    · symm
      apply congrArg (fun n : ℕ => ε * (n : ℝ))
      apply arc_count i _ (filter_subset _ _)
      rintro ⟨⟨e,he⟩,j⟩
      simp [s, he]
      rintro rfl; rfl

/-- A removal of `k` edges allows the addition of one tag to a list. -/
lemma potential_step {ε : ℝ} {k d : ℕ} (hε : 0 < ε) (hkd : k ≤ d)
    (hk : ε * d < k) : ((↑(d - k) : ℝ) + 1) * (1 + ε) ≤ d + 1 := by
  have hpos : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hk₁ : 1 ≤ (k : ℝ) := by
    have : 0 < k := by exact_mod_cast hpos
    exact_mod_cast Nat.succ_le_of_lt this
  rw [Nat.cast_sub hkd]
  linarith only [hk, mul_nonneg (sub_nonneg.mpr hk₁) hε.le]

/-- Cover a whole class if every nonempty remainder contains a heavy tag.
The two copies of a vertex are charged separately. -/
lemma greedy {C : Finset E} {ε : ℝ} (hε : 0 < ε)
    (hlarge : ∀ S ⊆ C, S.Nonempty → ∃ p w,
      ε * #(incident src S p) < (#(struck src tag S p w) : ℝ)) :
    ∃ f : Bool × V → Finset W,
      (∀ p, (1+ε)^(f p).card ≤ (#(incident src C p) : ℝ) + 1) ∧
      ∀ e ∈ C, ∃ i, ¬ Disjoint (f (i, src e i)) (tag e (!i)) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hC : C.Nonempty
    · obtain ⟨p, w, hw⟩ := hlarge C Subset.rfl hC
      let H := struck src tag C p w
      have hpos : 0 < (#H : ℝ) := lt_of_le_of_lt (by positivity) hw
      have hH : H.Nonempty := card_pos.mp (by exact_mod_cast hpos)
      have hi : H ⊆ incident src C p := filter_subset _ _
      have hs : H ⊆ C := hi.trans (filter_subset _ _)
      obtain ⟨g, hg, hcov⟩ := ih (C \ H) (sdiff_ssubset hs hH)
        (fun S hS => hlarge S (hS.trans sdiff_subset))
      let f := fun q => if q = p then insert w (g q) else g q
      refine ⟨f, ?_, ?_⟩
      · intro q
        by_cases hq : q = p
        · subst q
          have hrem : incident src (C \ H) p = incident src C p \ H := by
            ext e
            simp only [incident, mem_filter, mem_sdiff]
            exact and_right_comm
          simp only [f, if_true]
          calc
            _ ≤ (1+ε)^((g p).card + 1) :=
              pow_le_pow_right₀ (by linarith) (card_insert_le _ _)
            _ = (1+ε)^(g p).card * (1+ε) := pow_succ _ _
            _ ≤ ((#(incident src (C \ H) p) : ℝ) + 1) * (1+ε) :=
              mul_le_mul_of_nonneg_right (hg p) (by positivity)
            _ ≤ _ := by
              rw [hrem, card_sdiff_of_subset hi]
              exact potential_step hε (card_le_card hi) hw
        · simp only [f, if_neg hq]
          apply (hg q).trans
          exact add_le_add_left (Nat.cast_le.mpr
            (card_le_card (filter_subset_filter _ sdiff_subset))) _
      · intro e he
        by_cases heH : e ∈ H
        · obtain ⟨hinc,hmem⟩ := mem_filter.mp heH
          have hep : src e p.1 = p.2 := (mem_filter.mp hinc).2
          refine ⟨p.1, not_disjoint_iff.mpr ⟨w, ?_, hmem⟩⟩
          simp [f, hep]
        · obtain ⟨i,hi⟩ := hcov e (mem_sdiff.mpr ⟨he,heH⟩)
          refine ⟨i, fun hd => hi (disjoint_of_subset_left ?_ hd)⟩
          dsimp [f]
          split
          · exact subset_insert _ _
          · exact Subset.rfl
    · refine ⟨fun _ => ∅, fun p => ?_, fun e he => (hC ⟨e,he⟩).elim⟩
      simp

/-- Bernoulli's inequality bounds the cost of each doubling of the potential. -/
lemma potential_bound {r h n k : ℕ} (hr : 1 < r) (hk : k < 2^h)
    (hn : (1+(r : ℝ)⁻¹)^n ≤ k + 1) : n ≤ (h+1)*(r+1) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hε : 0 < (r : ℝ)⁻¹ := inv_pos.mpr hr'
  have hh : (2 : ℝ) ≤ (1+(r : ℝ)⁻¹)^r := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ (r : ℝ)⁻¹) r)
    rw [mul_inv_cancel₀ hr'.ne']
    norm_num
  apply le_trans (b := h*r) _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  apply (pow_le_pow_iff_right₀ (by linarith : 1 < 1+(r : ℝ)⁻¹)).mp
  rw [pow_mul']
  apply hn.trans
  apply le_trans _ (pow_le_pow_left₀ (by norm_num) hh h)
  exact_mod_cast Nat.succ_le_of_lt hk

/-- A cover for any one rainbow-cycle-free class of edges. -/
lemma cover_class [Fintype V] [Fintype E] (C : Finset E)
    {m b h r : ℕ} (hm : 2 ≤ m) [NeZero (2*m)] (hr : 1 < r) (hh : Fintype.card E < 2^h)
    (hb : ∀ e i, (tag e i).card ≤ b)
    (hsmall : (100 * (m : ℝ)^4 * (b+1 : ℝ)^2 * (r:ℝ)⁻¹)^m * (2 * Fintype.card V) < 1)
    (hno : ∀ (a : Fin (2*m) → E) (i : Fin (2*m) → Bool), (∀ j, a j ∈ C) →
      (∀ j, (!(i j)) = i (j+1)) → (∀ j, src (a j) (!(i j)) = src (a (j+1)) (i (j+1))) →
      (∀ j k, j ≠ k → Disjoint (tag (a j) (i j)) (tag (a k) (i k))) → False) :
    ∃ f : V → Finset W, (∀ v, (f v).card ≤ (h+1)*(r+1)*2) ∧
      ∀ e ∈ C, ∃ i, ¬ Disjoint (f (src e i)) (tag e (!i)) := by
  have hε : 0 < (r : ℝ)⁻¹ := by positivity
  have hlarge : ∀ S ⊆ C, S.Nonempty → ∃ p w,
      (r : ℝ)⁻¹ * #(incident src S p) < (#(struck src tag S p w) : ℝ) := by
    intro S hS hn
    apply (heavy_or_cycle src tag hn hm hb hε hsmall).resolve_right
    rintro ⟨a,i,ha,hi,hs,hd⟩
    exact hno a i (fun j => hS (ha j)) hi hs hd
  obtain ⟨g,hg,hcov⟩ := greedy src tag hε hlarge
  have hg' (p) : #(g p) ≤ (h+1)*(r+1) :=
    potential_bound hr (lt_of_le_of_lt (card_le_univ (incident src C p)) hh) (hg p)
  refine ⟨fun v => g (false,v) ∪ g (true,v), fun v => ?_, ?_⟩
  · rw [mul_two]
    exact (card_union_le _ _).trans (Nat.add_le_add (hg' _) (hg' _))
  · intro e he
    obtain ⟨i,hi⟩ := hcov e he
    refine ⟨i, fun hd => hi (disjoint_of_subset_left ?_ hd)⟩
    cases i
    · exact subset_union_left
    · exact subset_union_right

end Edges

section Separation

/-- A bit and its desired value. With `none` we test the constant false bit,
so we can also accept everything or reject everything. -/
abbrev Test (d : ℕ) := Bool × Option (Fin d)

/-- One test for each pair of a tag slot and a forbidden slot. -/
abbrev Color (d a b : ℕ) := Fin a × Fin b → Test d

lemma color_card (d a b : ℕ) : Fintype.card (Color d a b) = (2*(d+1))^(a*b) := by
  simp only [Color, Test, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_option]

variable {d a b : ℕ} (bits : W ↪ (Fin d → Bool))

def passes (t : Test d) (x : W) : Prop :=
  (match t.2 with | none => false | some k => bits x k) = t.1

/-- A tag is accepted by the color if it passes every test in some row. -/
def accepts (c : Color d a b) (x : W) : Prop :=
  ∃ i, ∀ j, passes bits (c (i,j)) x

/-- Separate the (at most one) tag in a row from the (at most one) forbidden
label in a column. Unused slots impose no conditions. -/
lemma slot_test {X Y : Finset W} (hsep : Disjoint Y X)
    (row : ↥X ↪ Fin a) (col : ↥Y ↪ Fin b) (i : Fin a) (j : Fin b) :
    ∃ t : Test d, (∀ x : ↥X, row x = i → passes bits t x.val) ∧
      (∀ y : ↥Y, col y = j → ¬ passes bits t y.val) := by
  by_cases hx : ∃ x, row x = i
  · obtain ⟨x,rfl⟩ := hx
    by_cases hy : ∃ y, col y = j
    · obtain ⟨y,rfl⟩ := hy
      have hxy : bits y.val ≠ bits x.val := by
        intro heq
        exact disjoint_left.mp hsep y.property ((bits.injective heq).symm ▸ x.property)
      obtain ⟨k,hk⟩ := not_forall.mp (mt funext hxy)
      refine ⟨(bits x.val k, some k), ?_, ?_⟩
      · intro z hz
        rw [row.injective hz]
        rfl
      · intro z hz
        rw [col.injective hz]
        exact hk
    · exact ⟨(false,none), fun _ _ => rfl, fun y hy' => (hy ⟨y,hy'⟩).elim⟩
  · exact ⟨(true,none), fun x hx' => (hx ⟨x,hx'⟩).elim, fun _ _ => Bool.false_ne_true⟩

/-- Assign distinct row and column slots to the members of `X` and `Y`.
A member of `X` passes its entire row; a member of `Y` fails its entire column. -/
lemma separates {X Y : Finset W} (hx : #X ≤ a) (hy : #Y ≤ b) (hsep : Disjoint Y X) :
    ∃ c : Color d a b, (∀ x ∈ X, accepts bits c x) ∧ (∀ y ∈ Y, ¬ accepts bits c y) := by
  obtain ⟨row⟩ : Nonempty (↥X ↪ Fin a) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hx)
  obtain ⟨col⟩ : Nonempty (↥Y ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hy)
  choose t ht₁ ht₂ using slot_test bits hsep row col
  refine ⟨fun p => t p.1 p.2, ?_, ?_⟩
  · intro x hx'
    exact ⟨row ⟨x,hx'⟩, fun j => ht₁ _ j ⟨x,hx'⟩ rfl⟩
  · rintro y hy' ⟨i,hi⟩
    exact ht₂ i _ ⟨y,hy'⟩ rfl (hi _)

/-- Color the edges so that the forbidden set of each edge is disjoint
from the tags of *every* edge in the same color class. -/
lemma coloring [Fintype W] (tag : E → Bool → Finset W) (avoid : E → Finset W)
    {B : ℕ} (hd : Fintype.card W ≤ 2^d) (hb : ∀ e i, (tag e i).card ≤ b)
    (ha : ∀ e, (avoid e).card ≤ B) (hsep : ∀ e i, Disjoint (avoid e) (tag e i)) :
    ∃ c : E → Color d (2*b) B, ∀ e e', c e = c e' → ∀ i, Disjoint (avoid e) (tag e' i) := by
  obtain ⟨f⟩ : Nonempty (W ↪ (Fin d → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hd)
  have htags (e) : #(tag e false ∪ tag e true) ≤ 2*b := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (hb _ _) (hb _ _))
  have hs (e) := separates f (htags e) (ha e)
    (disjoint_union_right.mpr ⟨hsep e false, hsep e true⟩)
  choose c hc₁ hc₂ using hs
  refine ⟨c, ?_⟩
  intro e e' heq i
  apply disjoint_left.mpr
  intro x hx hx'
  apply hc₂ e x hx
  rw [heq]
  apply hc₁ e' x
  cases i
  · exact mem_union_left _ hx'
  · exact mem_union_right _ hx'

end Separation
end Cover
end

/-- Coloring/hitting set lemma, bipartite edges labeled by a subset of W at each orientation.  -/
theorem ep_cover {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
    (src : E → Bool → V) (tag : E → Bool → Finset W) (avoid : E → Finset W)
    (m b B d h r : ℕ) (hm : 2 ≤ m) [NeZero (2*m)]
    (hr : 1 < r) (hd : Fintype.card W ≤ 2^d) (hh : Fintype.card E < 2^h)
    (hb : ∀ e i, (tag e i).card ≤ b)
    (ha : ∀ e, (avoid e).card ≤ B)
    (hsep : ∀ e i, Disjoint (avoid e) (tag e i))
    (hsmall : (100 * (m : ℝ)^4 * (b+1 : ℝ)^2 * (r:ℝ)⁻¹)^m * (2 * Fintype.card V) < 1)
    (hno : ∀ (a : Fin (2*m) → E) (i : Fin (2*m) → Bool),
      (∀ j, (!(i j)) = i (j+1)) → (∀ j, src (a j) (!(i j)) = src (a (j+1)) (i (j+1))) →
      (∀ j k, j ≠ k → Disjoint (tag (a j) (i j)) (tag (a k) (i k))) →
      (∀ j, Disjoint (avoid (a 0)) (tag (a j) (i j))) → False) :
    ∃ f : V → Finset W, (∀ v, (f v).card ≤ (2*(d+1))^(2*b*B+1) * (h+1) * (r+1) * 2) ∧
      ∀ e, ∃ i, ¬ Disjoint (f (src e i)) (tag e (!i)) := by
  obtain ⟨c,hc⟩ := Cover.coloring tag avoid hd hb ha hsep
  let cls (u : Cover.Color d (2*b) B) : Finset E := {e | c e = u}
  have hf (u : Cover.Color d (2*b) B) :
      ∃ f : V → Finset W, (∀ v, (f v).card ≤ (h+1)*(r+1)*2) ∧
        ∀ e ∈ cls u, ∃ i, ¬ Disjoint (f (src e i)) (tag e (!i)) := by
    apply Cover.cover_class src tag (cls u) hm hr hh hb hsmall
    intro a i hmem hi hs hdis
    apply hno a i hi hs hdis
    intro j
    exact hc (a 0) (a j)
      ((mem_filter.mp (hmem 0)).2.trans (mem_filter.mp (hmem j)).2.symm) (i j)
  choose g hcard hcov using hf
  refine ⟨fun v => univ.biUnion (fun u => g u v), ?_, ?_⟩
  · intro v
    calc
      _ ≤ ∑ u, #(g u v) := card_biUnion_le
      _ ≤ ∑ _u : Cover.Color d (2*b) B, (h+1)*(r+1)*2 :=
        sum_le_sum fun u _ => hcard u v
      _ = (2*(d+1))^(2*b*B) * ((h+1)*(r+1)*2) := by
        rw [sum_const, smul_eq_mul, card_univ, Cover.color_card]
      _ ≤ (2*(d+1))^(2*b*B+1) * ((h+1)*(r+1)*2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
      _ = _ := by simp only [mul_assoc]
  · intro e
    have he : e ∈ cls (c e) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    obtain ⟨i,hi⟩ := hcov (c e) e he
    exact ⟨i, fun hd' => hi (disjoint_of_subset_left (subset_biUnion_of_mem
      (fun u => g u (src e i)) (mem_univ (c e))) hd')⟩

end EP713
