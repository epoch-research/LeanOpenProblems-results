import Mathlib

/-! A finite, one-branch version of the cut-density gap. No cycle decomposition
or asymptotic theorem is assumed here. `links S S` counts internal edges twice. -/
namespace PacketCut
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def links (X Y : Finset V) : ℝ := (G.interedges X Y).card

def CutDense (g : ℝ) (S : Finset V) : Prop :=
  ∀ X Y : Finset V, X.Nonempty → Y.Nonempty → Disjoint X Y → X ∪ Y = S →
    g * X.card * Y.card ≤ links G X Y

/-- Score is measured at a *fixed* finest threshold `p`; the boundary at the
current threshold `g`. Both inequalities survive an appropriate child choice. -/
structure Live (W : Finset V) (p a g : ℝ) (S : Finset V) : Prop where
  sub : S ⊆ W
  ne : S.Nonempty
  score : a * S.card + p * (S.card : ℝ)^2 ≤ links G S S
  boundary : 2 * links G S (W \ S) ≤ g * ((W.card : ℝ)^2 - (S.card : ℝ)^2)

omit [DecidableEq V] in
private theorem links_comm (X Y : Finset V) : links G X Y = links G Y X := by
  have := G.symm
  unfold links
  exact_mod_cast Rel.card_interedges_comm (r := G.Adj) X Y

private theorem links_union_left {X Y : Finset V} (Z : Finset V) (h : Disjoint X Y) :
    links G (X ∪ Y) Z = links G X Z + links G Y Z := by
  have eqn : G.interedges (X ∪ Y) Z = G.interedges X Z ∪ G.interedges Y Z := by
    ext e
    simp only [SimpleGraph.mem_interedges_iff, mem_union]
    tauto
  simp [links, eqn, card_union_of_disjoint (G.interedges_disjoint_left h Z)]

private theorem links_union_right (Z : Finset V) {X Y : Finset V} (h : Disjoint X Y) :
    links G Z (X ∪ Y) = links G Z X + links G Z Y := by
  rw [links_comm G Z (X ∪ Y), links_union_left G Z h, links_comm G X Z, links_comm G Y Z]

omit [DecidableEq V] in
private theorem links_mono_left {X S : Finset V} (h : X ⊆ S) (Z : Finset V) :
    links G X Z ≤ links G S Z := by
  unfold links
  exact_mod_cast card_le_card (G.interedges_mono h (Subset.rfl : Z ⊆ Z))

private theorem sub_boundary {W S X Y : Finset V} {g : ℝ} (hg : 0 ≤ g) (hs : S ⊆ W)
    (hd : Disjoint X Y) (hu : X ∪ Y = S)
    (hold : 2 * links G S (W \ S) ≤ g * ((W.card : ℝ)^2 - (S.card : ℝ)^2))
    (hcut : links G X Y ≤ g * X.card * Y.card) :
    2 * links G X (W \ X) ≤ g * ((W.card : ℝ)^2 - (X.card : ℝ)^2) := by
  subst S
  have rest : W \ X = (W \ (X ∪ Y)) ∪ Y := by
    ext v
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hw, hn⟩
      by_cases hy : v ∈ Y
      · exact Or.inr hy
      · exact Or.inl ⟨hw, fun h ↦ h.elim hn hy⟩
    · rintro (⟨hw, hn⟩ | hy)
      · exact ⟨hw, fun hx ↦ hn (Or.inl hx)⟩
      · exact ⟨hs (mem_union_right _ hy), disjoint_left.mp hd.symm hy⟩
  have dr : Disjoint (W \ (X ∪ Y)) Y := disjoint_left.mpr fun _ hv hy ↦
    (mem_sdiff.mp hv).2 (mem_union_right _ hy)
  have cardEq : ((X ∪ Y).card : ℝ) = X.card + Y.card := by rw [card_union_of_disjoint hd]; push_cast; rfl
  have hm := links_mono_left G (subset_union_left : X ⊆ X ∪ Y) (W \ (X ∪ Y))
  rw [cardEq] at hold
  rw [rest, links_union_right G X dr]
  nlinarith only [hm, hcut, hold, mul_nonneg hg (sq_nonneg (Y.card : ℝ))]

/-- Starting anywhere admissible, there is a cut-dense admissible descendant. -/
theorem shrink {W S : Finset V} {p a g : ℝ} (hg : 0 ≤ g) (hgp : g ≤ p)
    (hS : Live G W p a g S) : ∃ T ⊆ S, Live G W p a g T ∧ CutDense G g T := by
  classical
  let pool := S.powerset.filter fun U ↦ Live G W p a g U
  have mempool (U : Finset V) : U ∈ pool ↔ U ⊆ S ∧ Live G W p a g U := by simp [pool]
  obtain ⟨T, ht, hmin⟩ := pool.exists_min_image Finset.card ⟨S,(mempool S).2 ⟨Subset.rfl,hS⟩⟩
  obtain ⟨hts,hT⟩ := (mempool T).1 ht
  refine ⟨T,hts,hT,?_⟩
  intro X Y hx hy hd hu
  by_contra! bad
  have xT : X ⊆ T := hu ▸ subset_union_left
  have yT : Y ⊆ T := hu ▸ subset_union_right
  have cardT : T.card = X.card + Y.card := hu ▸ card_union_of_disjoint hd
  have cardR : (T.card : ℝ) = X.card + Y.card := by exact_mod_cast cardT
  have eT : links G T T = links G X X + links G Y Y + 2 * links G X Y := by
    rw [← hu, links_union_left G _ hd, links_union_right G _ hd, links_union_right G _ hd,
      links_comm G Y X]; ring
  have hin := hT.score
  rw [cardR,eT] at hin
  have price : g * (X.card : ℝ) * Y.card ≤ p * X.card * Y.card := by gcongr
  have one : a * X.card + p * (X.card : ℝ)^2 ≤ links G X X ∨
             a * Y.card + p * (Y.card : ℝ)^2 ≤ links G Y Y := by
    by_contra! both
    nlinarith only [both.1, both.2, bad, price, hin]
  rcases one with h | h
  · have live : Live G W p a g X := ⟨xT.trans hT.sub, hx, h,
      sub_boundary G hg hT.sub hd hu hT.boundary bad.le⟩
    have := hmin X ((mempool X).2 ⟨xT.trans hts,live⟩)
    have := hy.card_pos
    omega
  · have rev : links G Y X ≤ g * Y.card * X.card := by
      rw [links_comm G Y X, mul_right_comm]; exact bad.le
    have live : Live G W p a g Y := ⟨yT.trans hT.sub, hy, h,
      sub_boundary G hg hT.sub hd.symm ((union_comm Y X).trans hu) hT.boundary rev⟩
    have := hmin Y ((mempool Y).2 ⟨yT.trans hts,live⟩)
    have := hx.card_pos
    omega

private theorem relax {W S : Finset V} {p a g g' : ℝ} (h : Live G W p a g S) (hgg' : g ≤ g') :
    Live G W p a g' S := by
  refine ⟨h.sub,h.ne,h.score,h.boundary.trans ?_⟩
  have hs : (S.card : ℝ) ≤ W.card := by exact_mod_cast card_le_card h.sub
  have hs' : (S.card : ℝ)^2 ≤ (W.card : ℝ)^2 := by gcongr
  exact mul_le_mul_of_nonneg_right hgg' (sub_nonneg.mpr hs')

private theorem large {W S : Finset V} {p a g : ℝ} (hp : 0 ≤ p) (h : Live G W p a g S) :
    a ≤ (S.card : ℝ) := by
  have ub : links G S S ≤ (S.card : ℝ) * S.card := by
    unfold links
    exact_mod_cast G.card_interedges_le_mul S S
  have pos : (0 : ℝ) < S.card := by exact_mod_cast h.ne.card_pos
  apply le_of_mul_le_mul_right _ pos
  linarith only [h.score, ub, mul_nonneg hp (sq_nonneg (S.card : ℝ))]

/-- Child has expansion at the finer scale. After buying its cut to its parent's
shell, the entire external bill satisfies the *coarser* bound. -/
def Witness (W : Finset V) (g : ℕ → ℝ) (K a : ℝ) (j : ℕ) : Prop :=
  ∃ B D : Finset V, B ⊆ D ∧ D ⊆ W ∧ B.Nonempty ∧ a ≤ B.card ∧
    (D.card : ℝ) ≤ K * B.card ∧ CutDense G (g (j+1)) B ∧
    2 * links G B (W \ D) ≤ g j * (W.card : ℝ)^2

theorem locate (W : Finset V) (hW : W.Nonempty) (J : ℕ) (p a K : ℝ) (g : ℕ → ℝ)
    (hg : Monotone g) (hg0 : 0 ≤ g 0) (hgp : ∀ i, g i ≤ p) (hK : 0 < K)
    (hdensity : a * W.card + p * (W.card : ℝ)^2 ≤ links G W W)
    (hscale : (W.card : ℝ) < K^J * a) : ∃ j < J, Witness G W g K a j := by
  have gpos (i : ℕ) : 0 ≤ g i := hg0.trans (hg (Nat.zero_le i))
  have hp := hg0.trans (hgp 0)
  have search (k i : ℕ) (S : Finset V) (hS : Live G W p a (g i) S)
      (hs : (S.card : ℝ) < K^k * a) : ∃ j, i ≤ j ∧ j < i+k ∧ Witness G W g K a j := by
    induction k generalizing i S with
    | zero =>
      exact ((not_lt_of_ge (large G hp hS)) (by simpa using hs)).elim
    | succ k ih =>
      obtain ⟨T,ht,hT,dT⟩ := shrink G (gpos (i+1)) (hgp (i+1))
        (relax G hS (hg (Nat.le_succ i)))
      by_cases hstop : (S.card : ℝ) ≤ K * T.card
      · refine ⟨i,le_rfl,by omega,T,S,ht,hS.sub,hT.ne,large G hp hT,hstop,dT,?_⟩
        have hm := links_mono_left G ht (W \ S)
        nlinarith only [hm, hS.boundary, mul_nonneg (gpos i) (sq_nonneg (S.card : ℝ))]
      · have smaller : (T.card : ℝ) < K^k * a := by
          apply lt_of_mul_lt_mul_left (a := K) _ hK.le
          calc
            K * (T.card : ℝ) < S.card := lt_of_not_ge hstop
            _ < K * (K^k * a) := by simpa only [pow_succ, mul_comm (K^k) K, mul_assoc] using hs
        obtain ⟨j,h1,h2,hj⟩ := ih (i+1) T hT smaller
        exact ⟨j,by omega,by omega,hj⟩
  have init : Live G W p a (g 0) W := by
    refine ⟨Subset.rfl,hW,hdensity,?_⟩
    simp [links, SimpleGraph.interedges_def]
  obtain ⟨j,_,hj,done⟩ := search J 0 W init hscale
  exact ⟨j,by simpa using hj,done⟩

/-- Finite power-gap locator, before choosing the number of scales by logarithms.
The density of the child is `u` whereas its post-shell boundary density is at
most `u^16` in the original order. `links` is the actual graph edge count from
one disjoint set to another; no expected or fractional routes occur here. -/
theorem locate_power (W : Finset V) (hW : W.Nonempty) (J : ℕ) (x a K : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hK : 0 < K)
    (hdensity : a * W.card + x * (W.card : ℝ)^2 ≤ links G W W)
    (hscale : (W.card : ℝ) < K^J * a) :
    ∃ (u : ℝ) (B D : Finset V), x ^ ((16 : ℕ)^J) ≤ u ∧ u ≤ x ∧ B ⊆ D ∧ D ⊆ W ∧
      B.Nonempty ∧ a ≤ B.card ∧ (D.card : ℝ) ≤ K * B.card ∧ CutDense G u B ∧
      2 * links G B (W \ D) ≤ u^16 * (W.card : ℝ)^2 := by
  let g (i : ℕ) := x ^ ((16 : ℕ)^(J-i))
  have mono : Monotone g := fun _ _ hij ↦ pow_le_pow_of_le_one hx hx1
    (Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.sub_le_sub_left hij J))
  have maxg (i : ℕ) : g i ≤ x := calc
    _ ≤ x^1 := pow_le_pow_of_le_one hx hx1 (Nat.one_le_pow _ 16 (by decide))
    _ = _ := pow_one x
  obtain ⟨i,hi,B,D,hb,hd,bne,ba,hstop,dense,bill⟩ := locate G W hW J x a K g mono
    (pow_nonneg hx _) maxg hK hdensity hscale
  have gap : g i = g (i+1)^16 := by
    dsimp only [g]
    rw [← pow_mul]
    have he : J-i = (J-(i+1))+1 := by omega
    rw [he, Nat.pow_succ]
  have min_g := mono (Nat.zero_le (i+1))
  exact ⟨g (i+1),B,D,by simpa only [g, Nat.sub_zero] using min_g,maxg _,hb,hd,bne,ba,
    hstop,dense,by rwa [← gap]⟩

/-- The all-cut condition gives the required per-smaller-side edge expansion. -/
theorem CutDense.expands {B X : Finset V} {g : ℝ} (h : CutDense G g B) (hg : 0 ≤ g)
    (hX : X.Nonempty) (hXB : X ⊆ B) (hhalf : 2 * X.card ≤ B.card) :
    (g * B.card / 2) * X.card ≤ links G X (B \ X) := by
  have sc := card_sdiff_of_subset hXB
  have hpos := hX.card_pos
  have sy : (B \ X).Nonempty := card_pos.mp (by omega)
  have hcut := h X (B \ X) hX sy disjoint_sdiff_self_right (union_sdiff_of_subset hXB)
  have hsz : (B.card : ℝ) ≤ 2 * (B \ X).card := by exact_mod_cast (show B.card ≤ 2 * (B \ X).card by omega)
  have hxg : 0 ≤ g * (X.card : ℝ) := mul_nonneg hg (Nat.cast_nonneg _)
  nlinarith only [hcut, mul_le_mul_of_nonneg_left hsz hxg]

end
end PacketCut
