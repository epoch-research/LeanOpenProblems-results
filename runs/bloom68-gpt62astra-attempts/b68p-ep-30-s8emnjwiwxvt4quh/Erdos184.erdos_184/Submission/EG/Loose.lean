import Submission.EG.CutDefs
import Submission.EG.RoundDefs

/-! # Rounding the loose incidences at a dyadic cut

An odd group distributes one vote in proportion to the preceding gaps in the
circular order of its neighbors. Each gap is covered by the backward radius at
its right endpoint.
-/

namespace EG184
open Finset SimpleGraph

/-- Gaps ending at the sorted points of a nonempty circle. At index zero the
predecessor is the last point, one period back (also in the singleton case). -/
private theorem sorted_gaps {n p : ℕ} (d : Fin (n+1) → ℕ) (hd : StrictMono d)
    (hb : ∀ i, d i < p) :
    ∃ g : Fin (n+1) → ℕ, (∑ i, g i) = p ∧ ∀ i,
      0 < g i ∧ g i ≤ p ∧ ∀ j, j ≠ i → g i ≤ (d i + p - d j) % p := by
  let step (k : Fin n) := d k.succ - d k.castSucc
  let g : Fin (n+1) → ℕ := Fin.cases (d 0 + p - d (Fin.last n)) step
  have hstep (k : Fin n) : d k.castSucc < d k.succ := hd Fin.castSucc_lt_succ
  have hlast := hb (Fin.last n)
  have hfirst := hd.monotone (Fin.zero_le (Fin.last n))
  refine ⟨g, ?_, ?_⟩
  · -- Telescope the ordinary gaps; the wrap adds exactly the missing length.
    have ht : (∑ k, step k) + (∑ k : Fin n, d k.castSucc) = ∑ k : Fin n, d k.succ := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => Nat.sub_add_cancel (hstep k).le
    have he := (Fin.sum_univ_succ d).symm.trans (Fin.sum_univ_castSucc d)
    rw [Fin.sum_univ_succ g]
    simp only [g, Fin.cases_zero, Fin.cases_succ]
    omega
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [g, Fin.cases_zero]
      refine ⟨by omega, by omega, ?_⟩
      intro j hj
      have hj' := hd (lt_of_le_of_ne (Fin.zero_le j) hj.symm)
      have htop := hd.monotone (Fin.le_last j)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [g, Fin.cases_succ, step]
      have hlt := hstep k
      have hbound := hb k.succ
      refine ⟨by omega, by omega, ?_⟩
      intro j hj
      rcases lt_or_gt_of_ne hj with hj | hj
      · have hle : j ≤ k.castSucc := by
          change j.val < k.val + 1 at hj
          exact Nat.le_of_lt_succ hj
        have hj' := hd.monotone hle
        rw [show d k.succ + p - d j = d k.succ - d j + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hj' := hd hj
        have hb' := hb j
        rw [Nat.mod_eq_of_lt (by omega)]
        omega

/-- Every slot strictly shorter than the gap is deficient: the backward
comparison set tested at that slot is actually empty. -/
private theorem gap_le_radius {V : Type*} [Fintype V] (x : V → ℕ) (l : ℕ)
    (v : V) (cmp : Finset V) {g : ℕ} (hb : g ≤ 2^l)
    (hgap : ∀ w ∈ cmp, cell x l w = cell x l v → g ≤ circ x l w v) :
    g ≤ radius x l v cmp true := by
  classical
  calc
    g = (range g).card := (card_range _).symm
    _ ≤ _ := by
      apply card_le_card
      intro s hs
      have hshort := mem_range.mp hs
      apply mem_filter.mpr ⟨mem_range.mpr (hshort.trans_le hb), ?_⟩
      have he : (cmp.filter fun w => cell x l w = cell x l v ∧ circ x l w v ≤ s) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw, hc, hs'⟩ := mem_filter.mp hw
        exact hshort.not_ge ((hgap w hw hc).trans hs')
      simp [he]

open Classical in
/-- Sort the residues in the common child cell and transfer the gaps back
to the vertices of the group. -/
private theorem group_gaps {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → ℕ)
    (hx : Function.Injective x) (l : ℕ) (u : V) (hu : oddGroup G x l u) :
    ∃ g : group G x l u → ℕ, (∑ v, g v) = 2^l ∧
      ∀ v, g v ≤ radius x l v ((G.neighborFinset u).erase v) true := by
  classical
  let S := group G x l u
  let p := 2^l
  let pos (v : S) := x v % p
  have parent (a : V) : cell x (l+1) a = cell x l a / 2 := by
    simp [cell, pow_succ, Nat.div_div_eq_div_mul]
  have cross (v : S) : Across x l u v := (mem_filter.mp v.property).2
  have sameCell (v w : S) : cell x l v = cell x l w := by
    have hv := cross v
    have hw := cross w
    simp only [Across, parent] at hv hw
    omega
  have hi : Function.Injective pos := by
    intro v w h
    apply Subtype.ext
    apply hx
    have hc : x v / p = x w / p := sameCell v w
    change x v % p = x w % p at h
    calc
      x v = x v / p * p + x v % p := (Nat.div_add_mod' ..).symm
      _ = x w := by rw [hc, h, Nat.div_add_mod']
  let : LinearOrder S := LinearOrder.lift' pos hi
  obtain ⟨k, hk⟩ := hu
  have hcard : Fintype.card S = 2*k+1 := by simpa [S] using hk
  let e := Fintype.orderIsoFinOfCardEq S hcard
  let d (i : Fin (2*k+1)) := pos (e i)
  have hm : StrictMono d := fun _ _ hij => e.strictMono hij
  have hb (i) : d i < p := Nat.mod_lt _ (by dsimp [p]; positivity)
  obtain ⟨g, hs, hg⟩ := sorted_gaps d hm hb
  refine ⟨fun v => g (e.symm v), (e.symm.toEquiv.sum_comp g).trans hs, ?_⟩
  intro v
  obtain ⟨_, hsize, hgap⟩ := hg (e.symm v)
  apply gap_le_radius x l v _ hsize
  intro w hw hc
  obtain ⟨hne, hneighbor⟩ := mem_erase.mp hw
  have hwS : w ∈ S := by
    apply mem_filter.mpr ⟨hneighbor, ?_⟩
    have hv := cross v
    simpa only [Across, parent, hc] using hv
  let w' : S := ⟨w, hwS⟩
  have hidx : e.symm w' ≠ e.symm v := fun h => hne (congrArg Subtype.val (e.symm.injective h))
  simpa only [d, e.apply_symm_apply, pos, w', p, circ] using hgap (e.symm w') hidx

/-- Extending a function on a subtype by zero preserves its sum. The finite
type on the subtype may in particular be the one supplied by a finset. -/
private theorem sum_zeroExtension {V M : Type*} [Fintype V] [AddCommMonoid M]
    (P : V → Prop) [DecidablePred P] {F : Fintype (Subtype P)} (f : Subtype P → M) :
    (∑ a : V, if h : P a then f ⟨a,h⟩ else 0) = ∑ i, f i := by
  let t (a : V) := if h : P a then f ⟨a,h⟩ else 0
  let s := univ.filter P
  have hs (a : V) : a ∈ s ↔ P a := by simp [s]
  calc
    ∑ a, t a = ∑ a ∈ s, t a := (sum_subset s.subset_univ fun a _ ha =>
      dif_neg (fun h => ha ((hs a).mpr h))).symm
    _ = ∑ i : Subtype P, t i := sum_subtype s hs t
    _ = _ := sum_congr rfl fun i _ => dif_pos i.property

universe u

/-- Choose one loose incidence from each odd cut group. At each vertex, the
number received is at most the spacing bill plus the rounding allowance. -/
theorem exists_loose {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℕ)
    (hx : Function.Injective x) (l : ℕ)
    (rnd : ∀ (I A : Type u) [Fintype I] [Fintype A], RoundProp I A V) :
    ∃ skip : V → Option V, GoodLoose G x l skip ∧
      ∀ v, (receive skip v : ℝ) ≤ bill G x l v + 5 := by
  classical
  let I := {u : V // oddGroup G x l u}
  choose g hsum hbound using fun i : I => group_gaps G x hx l i i.property
  let raw (i : I) (a : V) := if h : a ∈ group G x l i then g i ⟨a,h⟩ else 0
  let w (i : I) (a : V) : ℝ := (raw i a : ℝ) / (2:ℝ)^l
  have hw₀ (i a) : 0 ≤ w i a := by dsimp [w]; positivity
  have hw₁ (i : I) : ∑ a, w i a = 1 := by
    have h : ∑ a, raw i a = 2^l :=
      (sum_zeroExtension (· ∈ group G x l i) (g i)).trans (hsum i)
    simp [w, ← sum_div, ← Nat.cast_sum, h]
  -- A packet charges just the vertex named by its option.
  let hit (_ : I) (a : V) : Finset V := {a}
  obtain ⟨f, hf, hload⟩ := rnd I V w hit hw₀ hw₁ (by intro i a; simp [hit])
  have hchosen (i : I) : f i ∈ group G x l i := by
    by_contra h
    simpa [w, raw, h] using hf i
  have hfrac (v : V) : (∑ i : I, w i v) ≤ bill G x l v := by
    rw [← sum_zeroExtension (oddGroup G x l) (fun i : I => w i v)]
    unfold bill
    apply sum_le_sum
    intro u _
    by_cases hu : oddGroup G x l u
    · rw [dif_pos hu]
      by_cases hv : v ∈ group G x l u
      · have ha : G.Adj u v ∧ Across x l u v := by simpa [group] using hv
        simp only [if_pos ha, w, raw, dif_pos hv]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (Nat.cast_le.mpr (hbound ⟨u,hu⟩ ⟨v,hv⟩)).trans (le_max_right ..)
      · have ha : ¬(G.Adj u v ∧ Across x l u v) := by simpa [group] using hv
        simp [ha, w, raw, hv]
    · rw [dif_neg hu]
      split <;> positivity
  let skip (u : V) := if h : oddGroup G x l u then some (f ⟨u,h⟩) else none
  refine ⟨skip, ⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    by_cases hu : oddGroup G x l u
    · have he : f ⟨u,hu⟩ = v := by simpa [skip, hu] using huv
      exact he ▸ hchosen ⟨u,hu⟩
    · simp [skip, hu] at huv
  · intro u
    by_cases hu : oddGroup G x l u <;> simp [skip, hu]
  · intro v
    have hc : receive skip v = (univ.filter fun i : I => f i = v).card := by
      simp only [receive, card_filter]
      rw [← sum_zeroExtension (oddGroup G x l) (fun i : I => if f i = v then (1 : ℕ) else 0)]
      apply sum_congr rfl
      intro u _
      by_cases hu : oddGroup G x l u <;> simp [skip, hu]
    calc
      (receive skip v : ℝ) ≤ (∑ i, w i v) + 5 := by
        rw [hc]
        simpa [hit, eq_comm] using hload v
      _ ≤ bill G x l v + 5 := add_le_add (hfrac v) le_rfl

end EG184
