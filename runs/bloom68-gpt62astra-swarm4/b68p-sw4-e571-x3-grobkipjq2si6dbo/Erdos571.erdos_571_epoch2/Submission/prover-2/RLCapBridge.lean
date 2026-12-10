import Submission.ThetaPacking
import Submission.RLCleanPaths

/-! # From short clean sections to the light-link route

For traces of length `k+2`, deleting the two poles leaves a middle trace of
length `k`. Splitting at a genuine wire position gives two traces of lengths
at most `k`. With the poles fixed, these are injective encodings into one,
respectively two, spaces of clean traces with prescribed ends.
-/

open Finset SimpleGraph

namespace Erdos571.PathCount

variable {V : Type*} {G : SimpleGraph V}

/-- Clean middle traces bound the number of occurrences with prescribed poles
`x,y` and prescribed incident branch vertices `a,b`. -/
theorem rl_branch_cap [Fintype V] {k B : ℕ} (s : Finset (Trace G (k+2))) (x y a b : V)
    (hx : ∀ p ∈ s, first p = x) (hy : ∀ p ∈ s, last p = y)
    (ha : ∀ p ∈ s, p ⟨1, by omega⟩ = a) (hb : ∀ p ∈ s, p ⟨k+1, by omega⟩ = b)
    (hc : ∀ p ∈ s, Clean B (seg p 1 k (by omega))) :
    #s ≤ pathCap B k := by
  classical
  let f (p : s) : CleanEnds G k B a b :=
    ⟨seg p.val 1 k (by omega), by rw [first_seg]; exact ha _ p.prop,
     by rw [last_seg]; simpa only [Nat.add_comm 1 k] using hb _ p.prop, hc _ p.prop⟩
  have hf : Function.Injective f := by
    intro P Q h
    apply Subtype.ext; ext i
    by_cases h₀ : i = 0
    · subst i; exact (hx _ P.prop).trans (hx _ Q.prop).symm
    by_cases h₁ : i = Fin.last (k+2)
    · subst i; exact (hy _ P.prop).trans (hy _ Q.prop).symm
    have hn₀ : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
    have hn₁ : i.val ≠ k+2 := fun h => h₁ (Fin.ext h)
    exact apply_eq_of_seg_eq (by omega) (show seg P.val 1 k _ = seg Q.val 1 k _ from
      congrArg Subtype.val h) i (by omega) (by omega)
  exact (show #s = Fintype.card s by simp).le.trans
    ((Fintype.card_le_of_injective f hf).trans (clean_ends_card_le k B a b))

/-- At an interior position of the edge chain (not at one of the branch
vertices), both pieces from/to the fixed poles have length at most `k`.
A fixed vertex at this position therefore occurs at most `pathCap B k ^ 2` times. -/
theorem rl_wire_cap [Fintype V] {k B : ℕ} (s : Finset (Trace G (k+2)))
    (i : Fin (k+3)) (hi₁ : 2 ≤ i.val) (hi₂ : i.val ≤ k) (x y w : V)
    (hx : ∀ p ∈ s, first p = x) (hy : ∀ p ∈ s, last p = y) (hw : ∀ p ∈ s, p i = w)
    (hc₁ : ∀ p ∈ s, Clean B (seg p 0 i.val (by omega)))
    (hc₂ : ∀ p ∈ s, Clean B (seg p i.val (k+2-i.val) (by omega))) :
    #s ≤ (pathCap B k)^2 := by
  classical
  let f (p : s) : CleanEnds G i.val B x w × CleanEnds G (k+2-i.val) B w y :=
    (⟨seg p.val 0 i.val (by omega), by rw [first_seg]; exact hx _ p.prop,
      by simpa only [last_seg, zero_add] using hw _ p.prop, hc₁ _ p.prop⟩,
     ⟨seg p.val i.val (k+2-i.val) (by omega), by rw [first_seg]; exact hw _ p.prop,
      by rw [last_seg];
         exact (congrArg p.val.atPos (show (⟨i.val+(k+2-i.val), _⟩ : Fin (k+3)) =
           Fin.last (k+2) from Fin.ext (by simp; omega))).trans (hy _ p.prop),
      hc₂ _ p.prop⟩)
  have hf : Function.Injective f := by
    intro P Q h
    apply Subtype.ext; apply split_injective G i; apply Prod.ext
    · exact congrArg (fun z => z.1.val) h
    · exact congrArg (fun z => z.2.val) h
  calc
    #s = Fintype.card s := by simp
    _ ≤ _ := Fintype.card_le_of_injective f hf
    _ = _ := Fintype.card_prod ..
    _ ≤ pathCap B k * pathCap B k := Nat.mul_le_mul
      ((clean_ends_card_le i.val B x w).trans (pathCap_mono _ hi₂))
      ((clean_ends_card_le (k+2-i.val) B w y).trans (pathCap_mono _ (by omega)))
    _ = _ := (sq _).symm

open RLClean

/-- The precise branch-pair fiber used by `RLClean.route_of_clean_mass`. -/
theorem rl_pair_count_le [Fintype V] {k B : ℕ} (s : Finset (Trace G (k+2)))
    (hc : ∀ p ∈ s, Clean B (seg p 1 k (by omega))) (pq ab : V × V) :
    #(sel (sel s fun p => occEnds p.atPos = pq) fun p => occPair p.atPos = ab) ≤
      pathCap B k := by
  let t := sel (sel s fun p => occEnds p.atPos = pq) fun p => occPair p.atPos = ab
  have ht (p : Trace G (k+2)) (hp : p ∈ t) :
      (p ∈ s ∧ occEnds p.atPos = pq) ∧ occPair p.atPos = ab := by
    simpa only [t, mem_sel] using hp
  apply rl_branch_cap t pq.1 pq.2 ab.1 ab.2
  · exact fun p hp => congrArg Prod.fst (ht p hp).1.2
  · exact fun p hp => congrArg Prod.snd (ht p hp).1.2
  · exact fun p hp => congrArg Prod.fst (ht p hp).2
  · exact fun p hp => congrArg Prod.snd (ht p hp).2
  · exact fun p hp => hc p (ht p hp).1.1

/-- The precise pinned-wire fiber used by `RLClean.route_of_clean_mass`. -/
theorem rl_wire_count_le [Fintype V] {k B : ℕ} (s : Finset (Trace G (k+2)))
    (hc : ∀ p ∈ s, ∀ (a l : ℕ) (h : a+l ≤ k+2), l ≤ k → Clean B (seg p a l h))
    (pq : V × V) (j : Fin (k-1)) (w : V) :
    #(sel (sel s fun p => occEnds p.atPos = pq) fun p => p (wPos j) = w) ≤
      (pathCap B k)^2 := by
  let t := sel (sel s fun p => occEnds p.atPos = pq) fun p => p (wPos j) = w
  have ht (p : Trace G (k+2)) (hp : p ∈ t) :
      (p ∈ s ∧ occEnds p.atPos = pq) ∧ p (wPos j) = w := by
    simpa only [t, mem_sel] using hp
  have hi₁ : 2 ≤ (wPos j).val := by simp [wPos]
  have hi₂ : (wPos j).val ≤ k := by simp only [wPos]; omega
  apply rl_wire_cap t (wPos j) hi₁ hi₂ pq.1 pq.2 w
  · exact fun p hp => congrArg Prod.fst (ht p hp).1.2
  · exact fun p hp => congrArg Prod.snd (ht p hp).1.2
  · exact fun p hp => (ht p hp).2
  · exact fun p hp => hc p (ht p hp).1.1 _ _ _ hi₂
  · exact fun p hp => hc p (ht p hp).1.1 _ _ _ (by omega)

/-- A sufficient **mass-only** hypothesis for a family of simple `(k+2)`-traces
whose contiguous sections through length `k` are clean. Pair and wire caps are
conclusions of the trace count, not assumptions. No lower degree bound or
bipartition of the host is required. For `k=1` the wire loss is absent. -/
theorem route_of_clean_trace_mass {U : Type*} [Fintype V] {H : SimpleGraph U}
    [DecidableRel G.Adj] {k B D : ℕ} (hk : 0 < k) (side : U → Bool)
    (hH : H.Preconnected) (hs : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v)
    (s : Finset (Trace G (k+2))) (hin : ∀ p ∈ s, Function.Injective p.atPos)
    (hc : ∀ p ∈ s, ∀ (a l : ℕ) (h : a+l ≤ k+2), l ≤ k → Clean B (seg p a l h))
    (hD : ∀ x, G.degree x ≤ D)
    (hmass : ∀ m ≤ 2*D, Fintype.card V^2 * (k+3)^(k+3) * pathCap B k *
      ((pathCap B k)^2)^(k-1) * extremalNumber m H < #s) :
    Nonempty (RLRoute H side k G) := by
  obtain ⟨p, _⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (hmass 0 (Nat.zero_le _)))
  let : Nonempty V := ⟨first p⟩
  exact route_of_clean_mass k hk D _ _ side hH hs s Trace.atPos hin (fun p _ => p.step) hD
    (rl_pair_count_le s (fun p hp => hc p hp 1 k _ le_rfl)) (rl_wire_count_le s hc) hmass

end Erdos571.PathCount
