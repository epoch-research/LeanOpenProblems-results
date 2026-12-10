import Submission.SparsePeel

/-! # The elementary O(n log n) cleanup bound

Extend a simple path until it gets stuck. In a graph with no cycle of length
at least `k`, the `short_chord` lemma bounds its endpoint degree by `k`.
Deleting that vertex inductively shows `m ≤ k n`. Thus one may halve a
dyadic edge-count upper bound at cost at most `2 n` pieces by peeling cycles
of the corresponding length. The final bound has an explicit constant.
-/
namespace EG

open Finset
variable {V : Type*} [DecidableEq V]

namespace Sparse

private theorem edge_cap {E : Edges V} {S : Finset V} (hon : On E S) : E.card ≤ S.card*S.card := by
  refine (card_le_card (t := image₂ Sym2.mk S S) ?_).trans (card_image₂_le ..)
  intro e
  induction e using Sym2.inductionOn with
  | _ a b => exact fun he => mem_image₂_of_mem (hon a b he).1 (hon a b he).2.1

private theorem extend_to_low_degree {E : Edges V} {S : Finset V} {k : ℕ} (hon : On E S)
    (hs : Short E k) (hk : 2 ≤ k) (x : V) (hx : x ∈ S) (l : List V)
    (hd : (x::l).Nodup) (hc : (x::l).IsChain (Adj E)) (U : Finset V)
    (hU : ∀ y ∈ S, y ∉ x::l → y ∈ U) : ∃ a ∈ S, (nb E S a).card ≤ k := by
  classical
  by_cases grow : ∃ y ∈ nb E S x, y ∉ x::l
  · obtain ⟨y, hy, hnew⟩ := grow
    obtain ⟨hys, he⟩ := mem_filter.mp hy
    have hyU := hU y hys hnew
    exact extend_to_low_degree hon hs hk y hys (x::l) (List.nodup_cons.mpr ⟨hnew, hd⟩)
      (.cons_cons (adj_symm he) hc) (U.erase y) (fun z hz hn =>
        mem_erase.mpr ⟨List.ne_of_not_mem_cons hn, hU z hz (List.not_mem_of_not_mem_cons hn)⟩)
  · have sub : nb E S x ⊆ (l.take k).toFinset := by
      intro y hy
      have hm : y ∈ x::l := by by_contra hn; exact grow ⟨y, hy, hn⟩
      have he := (mem_filter.mp hy).2
      have hy' := (List.mem_cons.mp hm).resolve_left (hon x y he).2.2.symm
      exact List.mem_toFinset.mpr (short_chord hs hk (q := []) hd hc he hy')
    exact ⟨x, hx, (card_le_card sub).trans ((List.toFinset_card_le _).trans (List.length_take_le ..))⟩
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hyU

/-- In the absence of a long cycle a nonempty induced vertex set has a
low-degree vertex. No minimum-degree or connectivity assumption is required. -/
theorem short_low_degree {E : Edges V} {S : Finset V} {k : ℕ} (hon : On E S)
    (hs : Short E k) (hk : 2 ≤ k) (hne : S.Nonempty) : ∃ a ∈ S, (nb E S a).card ≤ k := by
  obtain ⟨x,hx⟩ := hne
  exact extend_to_low_degree hon hs hk x hx [] (by simp) (.singleton _) S (fun _ hy _ => hy)

/-- A short graph is `k`-degenerate, hence has at most `k * n` edges. -/
theorem short_edge_bound {E : Edges V} {S : Finset V} {k : ℕ} (hon : On E S)
    (hs : Short E k) (hk : 2 ≤ k) : E.card ≤ k*S.card := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,hdeg⟩ := short_low_degree hon hs hk hn
    let D := (nb E S x).image (fun y => s(x,y))
    let G := E \ D
    have hD : D ⊆ E := image_subset_iff.mpr (fun _ hy => (mem_filter.mp hy).2)
    have hG : On G (S.erase x) := by
      intro a b he
      obtain ⟨hab, hout⟩ := mem_sdiff.mp he
      obtain ⟨ha,hb,hne⟩ := hon a b hab
      have out (y z : V) (hz : z ∈ S) (hyz : Adj E y z) (hd : s(y,z) ∉ D) : y ≠ x := by
        rintro rfl; exact hd (mem_image_of_mem _ (mem_filter.mpr ⟨hz, hyz⟩))
      exact ⟨mem_erase.mpr ⟨out a b hb hab hout, ha⟩, mem_erase.mpr ⟨out b a ha (adj_symm hab)
        (by simpa only [Sym2.eq_swap (a := b) (b := a)] using hout), hb⟩, hne⟩
    have hless := card_erase_lt_of_mem hx
    have hrec := short_edge_bound hG (hs.mono sdiff_subset) hk
    calc E.card = G.card + D.card := (card_sdiff_add_card_eq_card hD).symm
         _ ≤ k*(S.erase x).card + k := Nat.add_le_add hrec (card_image_le.trans hdeg)
         _ = k * S.card := by rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one]
  · have hz := not_nonempty_iff_eq_empty.mp hn
    simpa [hz] using edge_cap hon
termination_by S.card

private theorem dyadic (j : ℕ) (E : Edges V) (S : Finset V) (hon : On E S)
    (hedges : E.card ≤ 2^(j+1)*S.card) : Parts E (2*((j:ℝ)+1)*S.card) := by
  induction j generalizing E with
  | zero =>
    apply relax (singles E); norm_num at hedges ⊢; exact_mod_cast hedges
  | succ j ih =>
    let k : ℕ := 2^(j+1)
    have hk : 2 ≤ k := by
      change 2 ≤ 2^(j+1); rw [pow_succ]; have := pow_pos (by norm_num : 0 < 2) j; omega
    obtain ⟨F, hFE, hs, lift⟩ := peel E k (by omega)
    have hf : On F S := fun a b he => hon a b (hFE he)
    have pf := ih F hf (short_edge_bound hf hs hk)
    apply relax (lift _ pf)
    have hc : E.card ≤ k*2*S.card := by simpa only [pow_succ (2:ℕ) (j+1)] using hedges
    have hreal : (E.card:ℝ) ≤ k*2*(S.card:ℝ) := by exact_mod_cast hc
    have hkpos : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hcost : ((E.card:ℝ)-F.card)/k ≤ 2*S.card := (div_le_iff₀ hkpos).2 (by nlinarith)
    push_cast; linarith

end Sparse

/-- The elementary bound, also in the `log (2*n)` form convenient for a
cleanup on a subset. For `n = 0` the empty partition has budget zero. -/
theorem elementaryParts_log2n (E : Edges V) (S : Finset V) (hon : On E S) :
    Parts E (4*(S.card:ℝ)*Real.log (2*(S.card:ℝ))) := by
  have hquad := Sparse.edge_cap hon
  by_cases hn : S.card = 0
  · have he : E.card = 0 := by simpa [hn] using hquad
    simpa [hn, he] using Sparse.singles E
  let j := Nat.log 2 S.card
  have hsmall : 2^j ≤ S.card := Nat.pow_log_le_self _ hn
  have hbig : S.card < 2^(j+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have pf := Sparse.dyadic j E S hon (hquad.trans (Nat.mul_le_mul_right _ hbig.le))
  apply Sparse.relax pf
  have npos : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : (j:ℝ)*Real.log 2 ≤ Real.log S.card := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast hsmall)
  have hhalf : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2); norm_num at h ⊢; linarith
  have help : 2*((j:ℝ)+1) ≤ 4*Real.log (2*(S.card:ℝ)) := by
    rw [Real.log_mul (by norm_num) npos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (j:ℝ) by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right help npos.le]

/-- **Universal elementary cleanup bound**, with absolute constant 4. -/
theorem elementaryParts (E : Edges V) (S : Finset V) (hon : On E S) :
    Parts E (4*(S.card:ℝ)*Real.log (2*(S.card:ℝ)+2)) := by
  apply Sparse.relax (elementaryParts_log2n E S hon)
  by_cases hn : S.card = 0
  · simp [hn]
  have hpos : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  gcongr; linarith

end EG
