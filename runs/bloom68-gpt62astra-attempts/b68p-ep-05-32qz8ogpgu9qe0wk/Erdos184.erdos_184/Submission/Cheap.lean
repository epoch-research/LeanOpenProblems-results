import Submission.Interfaces

/-! # Rich sets and cheap cycle removal

We count ordered root pairs with replacement: a vertex of degree `d` then
contributes exactly `d²` witnesses, including the diagonal pairs of roots.
-/

namespace EG184
open Finset

private lemma edges_le_cover_degrees (E : ES) (X : Block) (hc : Covers X E) :
    E.card ≤ ∑ x ∈ X, deg E x := by
  let H (x : ℕ) := (nb E x).image (fun y => s(x,y))
  have hsub : E ⊆ X.biUnion H := by
    intro e; induction e using Sym2.ind with | _ u v =>
      intro he
      obtain ⟨x,hx,hxe⟩ := hc _ he
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact mem_biUnion.mpr ⟨_, hx, mem_image.mpr ⟨v, mem_nb.mpr he, rfl⟩⟩
      · exact mem_biUnion.mpr ⟨_, hx, mem_image.mpr ⟨u, mem_nb.mpr (Sym2.eq_swap ▸ he), Sym2.eq_swap⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

/-- For each root pair, delete the first endpoints of its ordered bad pairs.
The undeleted set is rich. Count the deleted-pair witnesses in the other
order: each bad pair has at most `m²` witnesses, regardless of diagonals. -/
private lemma root_moment (E : ES) (X A : Block) (t m : ℕ) (hX : X ⊆ A) (hA : verts E ⊆ A)
    (hsmall : ∀ B ⊆ X, Rich E m B → B.card < t) :
    (∑ x ∈ X, (deg E x)^2) ≤ A.card^2*t + A.card^2*m^2 := by
  classical
  let R := A ×ˢ A
  let sees (z : ℕ × ℕ) (x : ℕ) := z.1 ∈ nb E x ∧ z.2 ∈ nb E x
  let S (z : ℕ × ℕ) := X.filter (sees z)
  let D := (X ×ˢ X).filter fun u => u.1 ≠ u.2 ∧ (nb E u.1 ∩ nb E u.2).card < m
  let both (z u : ℕ × ℕ) := sees z u.1 ∧ sees z u.2
  let P (z : ℕ × ℕ) := D.filter (both z)
  have hlocal (z : ℕ × ℕ) : (S z).card ≤ t + (P z).card := by
    let B := S z \ (P z).image Prod.fst
    have hB : B ⊆ X := sdiff_subset.trans (filter_subset ..)
    have hrich : Rich E m B := by
      intro x hx y hy hne
      by_contra! hbad
      have hxy : (x,y) ∈ D := mem_filter.mpr ⟨mem_product.mpr ⟨hB hx,hB hy⟩,hne,hbad⟩
      have hsees (v : ℕ) (hv : v ∈ B) : sees z v := (mem_filter.mp (mem_sdiff.mp hv).1).2
      have hp : (x,y) ∈ P z := mem_filter.mpr ⟨hxy, hsees x hx, hsees y hy⟩
      exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x,y), hp, rfl⟩)
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add (hsmall B hB hrich).le card_image_le)
  have hroots (x : ℕ) : R.bipartiteBelow sees x = nb E x ×ˢ nb E x := by
    have hn : nb E x ⊆ A := (filter_subset ..).trans hA
    ext z
    constructor
    · intro hz; exact mem_product.mpr (mem_filter.mp hz).2
    · intro hz; obtain ⟨h₁,h₂⟩ := mem_product.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hn h₁, hn h₂⟩, h₁, h₂⟩
  have hmom : (∑ x ∈ X, (deg E x)^2) = ∑ z ∈ R, (S z).card := calc
    _ = ∑ x ∈ X, (R.bipartiteBelow sees x).card := by
      apply sum_congr rfl; intro x _; rw [hroots, card_product, pow_two, deg]
    _ = _ := (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow sees).symm
  have hbadcount (u : ℕ × ℕ) (hu : u ∈ D) : (R.bipartiteBelow both u).card ≤ m^2 := by
    let K := nb E u.1 ∩ nb E u.2
    have hsub : R.bipartiteBelow both u ⊆ K ×ˢ K := by
      intro z hz
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (mem_filter.mp hz).2
      exact mem_product.mpr ⟨mem_inter.mpr ⟨h₁,h₃⟩, mem_inter.mpr ⟨h₂,h₄⟩⟩
    have hk : K.card < m := (mem_filter.mp hu).2.2
    exact (card_le_card hsub).trans (by rw [card_product, pow_two]; exact Nat.mul_le_mul hk.le hk.le)
  have hP : (∑ z ∈ R, (P z).card) ≤ D.card*m^2 := calc
    _ = ∑ u ∈ D, (R.bipartiteBelow both u).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow both
    _ ≤ ∑ _ ∈ D, m^2 := sum_le_sum hbadcount
    _ = _ := by simp
  have hR : R.card = A.card^2 := by rw [pow_two]; exact card_product ..
  have hD : D.card ≤ A.card^2 := calc
    _ ≤ (X ×ˢ X).card := card_le_card (filter_subset ..)
    _ ≤ _ := by rw [card_product, pow_two]; exact Nat.mul_le_mul (card_le_card hX) (card_le_card hX)
  calc
    _ = ∑ z ∈ R, (S z).card := hmom
    _ ≤ ∑ z ∈ R, (t + (P z).card) := sum_le_sum fun z _ => hlocal z
    _ = A.card^2*t + ∑ z ∈ R, (P z).card := by simp [sum_add_distrib, hR]
    _ ≤ _ := Nat.add_le_add_left (hP.trans (Nat.mul_le_mul_right _ hD)) _

/-- Hereditary sparsity from the absence of a large rich set on a cover. -/
theorem richSparse : RichSparse := by
  intro E I A t m _ hA hcov hsmall _ htm
  let X := I ∩ A
  have hX : X ⊆ A := inter_subset_right
  have hc : Covers X E := by
    intro e he; obtain ⟨x, hx, hxe⟩ := hcov e he
    exact ⟨x, mem_inter.mpr ⟨hx, hA (mem_verts.mpr ⟨e,he,hxe⟩)⟩, hxe⟩
  have hmoment := root_moment E X A t m hX hA (fun B hB => hsmall B (hB.trans inter_subset_left))
  calc
    E.card^2 ≤ (∑ x ∈ X, deg E x)^2 := Nat.pow_le_pow_left (edges_le_cover_degrees E X hc) _
    _ ≤ X.card * ∑ x ∈ X, (deg E x)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ A.card * (A.card^2*t + A.card^2*m^2) := Nat.mul_le_mul (card_le_card hX) hmoment
    _ ≤ A.card * (A.card^2*m^2 + A.card^2*m^2) := by gcongr
    _ = 2*(m^2*A.card^3) := by ring
    _ ≤ 16*(m^2*A.card^3) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

/-- A circumference bound of `r²` turns the hereditary bound into a linear
edge estimate. Each part has at most `4r²` vertices, so its edge-to-vertex
ratio is at most `8mr`. -/
private lemma edges_of_barrier (part : CircPartition) (E : ES) (A : Block) (m r : ℕ)
    (hs : Simple E) (hA : verts E ⊆ A) (hr : 2 ≤ r)
    (hher : ∀ F ⊆ E, F.card^2 ≤ 16*m^2*(verts F).card^3)
    (hc : ∀ C ⊆ E, Circ C → C.card ≤ r^2) : E.card ≤ (32*m*A.card)*r := by
  have hr₂ : 2 ≤ r^2 := hr.trans (Nat.le_self_pow (by decide) r)
  obtain ⟨J, hE, _, hmax, hmass⟩ := part E A (r^2) hs hA hr₂ hc
  have hloc (F : ES) (hF : F ∈ J) : F.card ≤ (8*m*r)*(verts F).card := by
    have hFE : F ⊆ E := hE ▸ subset_biUnion_of_mem id hF
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      F.card^2 ≤ 16*m^2*(verts F).card^3 := hher F hFE
      _ = (16*m^2*(verts F).card^2) * (verts F).card := by ring
      _ ≤ (16*m^2*(verts F).card^2) * (4*r^2) := Nat.mul_le_mul_left _ (hmax F hF)
      _ = _ := by ring
  calc
    E.card = (J.biUnion id).card := congrArg Finset.card hE.symm
    _ ≤ ∑ F ∈ J, F.card := card_biUnion_le
    _ ≤ ∑ F ∈ J, (8*m*r)*(verts F).card := sum_le_sum hloc
    _ = (8*m*r)*∑ F ∈ J, (verts F).card := (mul_sum ..).symm
    _ ≤ (8*m*r)*(4*A.card) := Nat.mul_le_mul_left _ hmass
    _ = _ := by ring

/-- Pay only for cycles longer than the current cutoff. -/
private theorem peel_long (E : ES) (L : ℕ) : ∃ F k, Strip E F k ∧
    k*L + F.card ≤ E.card ∧ ∀ C ⊆ F, Circ C → C.card ≤ L := by
  classical
  by_cases hall : ∀ C ⊆ E, Circ C → C.card ≤ L
  · exact ⟨E, 0, Strip.refl E, by simp, hall⟩
  · push Not at hall
    obtain ⟨C, hCE, hc, hlong⟩ := hall
    have hstrip : Strip E (E \ C) 1 := ⟨sdiff_subset, by rw [Finset.sdiff_sdiff_eq_self hCE]; exact Pay.circ hc⟩
    have hsize := card_sdiff_add_card_eq_card hCE
    have hlt : (E \ C).card < E.card := by omega
    obtain ⟨F, k, hF, hk, hbar⟩ := peel_long (E \ C) L
    exact ⟨F, 1+k, hstrip.trans hF, by rw [add_mul, one_mul]; omega, hbar⟩
termination_by E.card

/-- Work down through the cutoffs `(2^i r)²`. If `b = 32 m |A|`, the
incoming edge bound at scale `r` is `2br`, so the new cycles cost at most
`2b/r`. The induction adds this to the budget `4b/(2r)` from larger scales. -/
private theorem dyadic_strip (part : CircPartition) (E : ES) (A : Block) (m : ℕ)
    (hs : Simple E) (hA : verts E ⊆ A) (hher : ∀ F ⊆ E, F.card^2 ≤ 16*m^2*(verts F).card^3)
    (j r : ℕ) (hr : 2 ≤ r) (hstart : E.card ≤ (32*m*A.card)*(2^j*r)) :
    ∃ F k, Strip E F k ∧ k*r ≤ 4*(32*m*A.card) ∧ F.card ≤ (32*m*A.card)*r := by
  let b := 32*m*A.card
  change E.card ≤ b*(2^j*r) at hstart
  change ∃ F k, Strip E F k ∧ k*r ≤ 4*b ∧ F.card ≤ b*r
  induction j generalizing r with
  | zero => exact ⟨E, 0, Strip.refl E, by simp, by simpa using hstart⟩
  | succ j ih =>
    have hup : E.card ≤ b*(2^j*(2*r)) := by simpa only [pow_succ, Nat.mul_assoc] using hstart
    obtain ⟨F, i, hF, hi, hcount⟩ := ih (2*r) (by omega) hup
    obtain ⟨G, k, hG, hk, hbar⟩ := peel_long F (r^2)
    have hGE := hG.1.trans hF.1
    have hGcount := edges_of_barrier part G A m r (hs.mono hGE) ((verts_mono hGE).trans hA) hr
      (fun H hH => hher H (hH.trans hGE)) hbar
    have hphase : (k*r)*r ≤ (2*b)*r := calc
      _ = k*r^2 := by ring
      _ ≤ F.card := by omega
      _ ≤ b*(2*r) := hcount
      _ = _ := by ring
    have hnew := Nat.le_of_mul_le_mul_right hphase (by omega)
    have hold : 2*(i*r) ≤ 4*b := calc
      _ = i*(2*r) := by ring
      _ ≤ _ := hi
    exact ⟨G, i+k, hF.trans hG, by rw [add_mul]; omega, hGcount⟩

/-- Uniformly summable thinning, conditional only on the circumference
partition. The terminal scale `r = 128 m p` leaves ample slack in `p^1000`. -/
theorem cheapCycles_of_partition : CircPartition → CheapCycles := by
  intro part E A p hs hA hp hher
  by_cases hz : A.card = 0
  · have hv : (verts E).card = 0 := by have := card_le_card hA; omega
    have he := hher E (by rfl)
    simp [hv] at he
    exact ⟨E, 0, Strip.refl E, by simp, by simp [he]⟩
  let m := p^100
  let b := 32*m*A.card
  let r := 128*m*p
  have hn : 0 < A.card := Nat.pos_of_ne_zero hz
  have hp₀ : 0 < p := by omega
  have hm : 0 < m := pow_pos hp₀ _
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 2 ≤ r := by
    have := Nat.mul_pos hm hp₀
    dsimp only [r]; rw [Nat.mul_assoc]; omega
  have hstart : E.card ≤ b*(2^E.card*r) := calc
    E.card ≤ 2^E.card := Nat.lt_two_pow_self.le
    _ = 1*(2^E.card*1) := by simp
    _ ≤ _ := Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨F, k, hF, hk, hcount⟩ := dyadic_strip part E A m hs hA hher E.card r hr hstart
  have hpay : k*p ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left (c := 128*m) _ (by positivity)
    calc
      (128*m)*(k*p) = k*r := by dsimp [r]; ring
      _ ≤ 4*b := hk
      _ = _ := by dsimp [b]; ring
  have hcoef : 4096 ≤ p^2 := Nat.pow_le_pow_left hp 2
  have hend : b*r ≤ A.card*p^203 := calc
    b*r = A.card*(4096*p^200*p) := by dsimp only [b,r,m]; ring
    _ ≤ A.card*(p^2*p^200*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef))
    _ = A.card*p^203 := by ring
  have hpow := pow_le_pow_right₀ (a := p) hp₀ (by decide : 203 ≤ 1000)
  exact ⟨F, k, hF, hpay, hcount.trans (hend.trans (Nat.mul_le_mul_left _ hpow))⟩

end EG184
