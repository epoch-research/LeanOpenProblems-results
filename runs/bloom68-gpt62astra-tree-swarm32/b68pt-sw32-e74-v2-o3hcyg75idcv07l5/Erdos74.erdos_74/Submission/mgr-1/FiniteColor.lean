import Submission.Core
/-! Gluing local two-color palettes across guarded collars. -/
open SimpleGraph
namespace E74.Glue

/-- In a nested sequence of sets, one among the first `T.card + 1` layers misses
all vertices of the finite obstruction `T`. -/
theorem exists_stationary_shell {V : Type*} (T : Finset V) (B : ℕ → Set V)
    (hm : Monotone B) :
    ∃ i ≤ T.card, ∀ t ∈ T, t ∈ B (i+1) → t ∈ B i := by
  classical
  let U (i : ℕ) := T.filter (· ∈ B i)
  have hU : Monotone U := by
    intro i j hij v hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
      hm hij (Finset.mem_filter.mp hv).2⟩
  by_contra! hn
  have hlt (i : ℕ) (hi : i ≤ T.card) : (U i).card < (U (i+1)).card := by
    apply Finset.card_lt_card
    refine ⟨hU (Nat.le_succ _), ?_⟩
    obtain ⟨t, ht, hts, hti⟩ := hn i hi
    exact fun h ↦ hti (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨ht, hts⟩))).2
  have haux (i : ℕ) (hi : i ≤ T.card+1) : i ≤ (U i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk := ih (by omega)
      have h := hlt k (by omega)
      omega
  have ha := haux (T.card+1) le_rfl
  have hb : (U (T.card+1)).card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- Find a ball around `S` containing a protected inner margin of width `m`. -/
theorem exists_empty_margin {V : Type*} (T : Finset V) (B : ℕ → Set V)
    (hm : Monotone B) (m : ℕ) :
    ∃ r, r+m ≤ (T.card+1)*m ∧
      ∀ t ∈ T, t ∈ B (r+m) → t ∈ B r := by
  let C (i : ℕ) := B (i*m)
  obtain ⟨i, hi, he⟩ := exists_stationary_shell T C (fun _ _ hij ↦ hm (Nat.mul_le_mul_right m hij))
  refine ⟨i*m, ?_, ?_⟩
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right m (by omega)
  · simpa [C, Nat.succ_mul] using he
end E74.Glue

namespace E74.Glue
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def supportRadius : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1)*(supportRadius n+1)

private lemma mgrow (S : Finset V) (v : V) :
    v ∈ grow G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by simp [grow]

private lemma ball_mono' (S : Finset V) : Monotone (ball G S) := by
  apply monotone_nat_of_le_succ
  intro i x hx
  exact (mgrow G _ _).2 (Or.inl hx)

private lemma ball_seed' {S S' : Finset V} {r : ℕ} (hs : S' ⊆ ball G S r)
    (i : ℕ) : ball G S' i ⊆ ball G S (r+i) := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    intro v hv
    change v ∈ grow G (ball G S (r+i))
    apply (mgrow G _ _).2
    rcases (mgrow G _ _).1 hv with h|⟨u,hu,hv⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨u, ih hu, hv⟩

/-- Transversal of bad monochromatic edges by choosing a single endpoint per edge. -/
private lemma repair_support (W : Finset V) (k : ℕ) (h : Repair G W k) :
    ∃ (T : Finset V) (q : V → Bool), T.card ≤ k ∧
    ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → x ∉ T → y ∉ T → G.Adj x y → q x ≠ q y := by
  classical
  obtain ⟨E, hE, q, hq⟩ := h
  refine ⟨E.image (fun e => e.out.1), q, (Finset.card_image_le.trans hE), ?_⟩
  intro x y hx hy hxt hyt hadj
  apply hq hx hy hadj
  intro he
  have ho : (s(x,y)).out.1 ∈ E.image (fun e => e.out.1) := Finset.mem_image_of_mem _ he
  rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(x,y)) with hh|hh
  · exact hxt (hh ▸ ho)
  · exact hyt (hh ▸ ho)

/-- If a ball around at most `k+1` centers can be repaired with `k` edges,
then recursively glue alternating two-color palettes to four-color any region.
The original palette is unchanged outside the ball around the given vertex transversal. -/
theorem glue_colors
    (hlocal : ∀ (k : ℕ) (S : Finset V), S.card ≤ k+1 →
      Repair G (ball G S (supportRadius (k+1))) k) :
    ∀ (k : ℕ) (S W : Finset V) (p : V → Bool) (b : Bool), S.card ≤ k →
      (∀ ⦃x y : V⦄, x ∈ W → y ∈ W → x ∉ S → y ∉ S → G.Adj x y → p x ≠ p y) →
      ∃ q : V → Bool × Bool, ProperOn G W q ∧
        ∀ x, x ∉ ball G S (supportRadius k) → q x = (b, p x) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S W p b hs hp
    have hE : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    refine ⟨fun x ↦ (b, p x), ?_, by simp⟩
    intro x y hx hy hxy hcc
    exact hp hx hy (by simp) (by simp) hxy (congrArg Prod.snd hcc)
  | succ k ih =>
    intro S W p b hS hp
    obtain ⟨T, t, hT, ht⟩ := repair_support G _ k (hlocal k S hS)
    let B (i : ℕ) : Set V := (ball G S i : Finset V)
    have hB : Monotone B := fun _ _ he ↦ ball_mono' G S he
    obtain ⟨r, hr, hcol⟩ := exists_empty_margin T B hB (supportRadius k+1)
    let a := r + supportRadius k+1
    have ha : a ≤ supportRadius (k+1) := calc
      _ ≤ (T.card+1)*(supportRadius k+1) := by simpa [a, Nat.add_assoc] using hr
      _ ≤ (k+1)*(supportRadius k+1) := Nat.mul_le_mul_right _ (by omega)
    let X := W ∩ ball G S a
    let U := T ∩ X
    have hU : U.card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans hT
    have hUr : U ⊆ ball G S r := by
      intro v hv
      obtain ⟨hvt, hvw⟩ := Finset.mem_inter.mp hv
      apply hcol v hvt
      simpa [X, a, B, Nat.add_assoc] using (Finset.mem_inter.mp hvw).2
    have ht' : ∀ ⦃x y : V⦄, x ∈ X → y ∈ X → x ∉ U → y ∉ U → G.Adj x y → t x ≠ t y := by
      intro x y hx hy hxu hyu
      apply ht (ball_mono' G S ha (Finset.mem_inter.mp hx).2)
               (ball_mono' G S ha (Finset.mem_inter.mp hy).2)
      · exact fun hh ↦ hxu (Finset.mem_inter.mpr ⟨hh,hx⟩)
      · exact fun hh ↦ hyu (Finset.mem_inter.mpr ⟨hh,hy⟩)
    obtain ⟨q, hq, hqout⟩ := ih U X t (!b) hU ht'
    let c (x : V) := if x ∈ X then q x else (b, p x)
    have hcross {x y : V} (hx : x ∈ X) (hy : y ∈ W) (hy' : y ∉ X) (hxy : G.Adj x y) : c x ≠ c y := by
      have hfar : x ∉ ball G U (supportRadius k) := by
        intro hc
        have hx' := ball_seed' G hUr (supportRadius k) hc
        have hyL : y ∈ ball G S a := (mgrow G _ _).2 (Or.inr ⟨x, hx', hxy⟩)
        exact hy' (Finset.mem_inter.mpr ⟨hy,hyL⟩)
      rw [show c x = q x by simp [c, hx], hqout x hfar, show c y = (b,p y) by simp [c, hy']]
      intro eq
      have ee := congrArg Prod.fst eq
      cases b <;> simp at ee
    refine ⟨c, ?_, ?_⟩
    · intro x y hx hy hxy
      by_cases hxx : x ∈ X <;> by_cases hyy : y ∈ X
      · simpa [c,hxx,hyy] using hq hxx hyy hxy
      · exact hcross hxx hy hyy hxy
      · exact (hcross hyy hx hxx hxy.symm).symm
      · have hsx : x ∉ S := fun h ↦ hxx (Finset.mem_inter.mpr ⟨hx,ball_mono' G S (Nat.zero_le a) h⟩)
        have hsy : y ∉ S := fun h ↦ hyy (Finset.mem_inter.mpr ⟨hy,ball_mono' G S (Nat.zero_le a) h⟩)
        intro hh
        apply hp hx hy hsx hsy hxy
        simpa [c,hxx,hyy] using congrArg Prod.snd hh
    · intro x hx
      have hx' : x ∉ X := fun hh ↦ hx (ball_mono' G S ha (Finset.mem_inter.mp hh).2)
      simp [c,hx']

theorem four_of_patches
    (hlocal : ∀ (k : ℕ) (S : Finset V), S.card ≤ k+1 →
      Repair G (ball G S (supportRadius (k+1))) k) : G.Colorable 4 := by
  classical
  obtain ⟨q,hq,_⟩ := glue_colors G hlocal (Fintype.card V) Finset.univ Finset.univ (fun _ ↦ false) false (by simp) (by simp)
  let col := SimpleGraph.Coloring.mk (G := G) q fun {x y} hxy ↦ hq (Finset.mem_univ _) (Finset.mem_univ _) hxy
  simpa using col.colorable
end E74.Glue

namespace E74
/-- Uniform local repairs on guarded balls imply that the whole graph is four-colorable. -/
theorem finiteColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hrepair : ∀ (k : ℕ) (S : Finset V), S.card ≤ 2*(k+1) →
      Repair G (ball G S (Glue.supportRadius (k+1))) k) : G.Colorable 4 :=
  Glue.four_of_patches G fun k S h ↦ hrepair k S (by omega)
end E74
