import Submission.SparseSeparator

/-!
# The sparse two-child reduction

For `m ≥ 256`, write `ell = m.log2 + 1` and `r = m / ell^2` (floor).
Removing cycles of length at least `r+1` costs at most `r` pieces under
the sparse edge bound. A separator in the residual graph costs at most
another `r` in duplicated vertices. The two child edge partitions are
simply united, with no need to splice or lift individual cycles.
-/

namespace EG184.Sparse

/-- Put the separator in both children, assigning its own edges to the first
child only. No new vertices, edges or cost certificates are needed. -/
theorem Separation.partition {H : Finset Edge} {S : Finset ℕ} {q r : ℕ}
    (c : Separation (graph H) S q r) (hv : Valid S H) :
    ∃ F₁ F₂ : Finset Edge, Valid (c.side ∪ c.sep) F₁ ∧ Valid (S \ c.side) F₂ ∧
      Disjoint F₁ F₂ ∧ F₁ ∪ F₂ = H := by
  classical
  let F₁ := inside H (c.side ∪ c.sep)
  have hsub : F₁ ⊆ H := Finset.filter_subset _ _
  have mem (e : Edge) : e ∈ F₁ ↔ e ∈ H ∧ ∀ x ∈ e, x ∈ c.side ∪ c.sep := Finset.mem_filter
  refine ⟨F₁, H \ F₁, ?_, ?_, Finset.disjoint_sdiff,
    (Finset.union_comm ..).trans (Finset.sdiff_union_of_subset hsub)⟩
  · intro e he
    exact ⟨(hv e (hsub he)).1, ((mem e).mp he).2⟩
  · intro e he
    obtain ⟨heH, he₁⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hnd, hends⟩ := hv e heH
    refine ⟨hnd, ?_⟩
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hends x hx, ?_⟩
    intro hside
    apply he₁
    refine (mem e).mpr ⟨heH, ?_⟩
    intro y hy
    by_cases hxy : x = y
    · exact hxy ▸ Finset.mem_union_left _ hside
    · have e_eq := (Sym2.mem_and_mem_iff hxy).mp ⟨hx,hy⟩
      have adj : (graph H).Adj x y := ⟨(show s(x,y) ∈ H from e_eq ▸ heH), hxy⟩
      exact Finset.mem_union.mpr (c.boundary hside (hends y hy) adj)

private theorem exp_bound (n : ℕ) (hn : 8 ≤ n) : 2*(n+1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    calc
      2*(n+1+1)^2 ≤ 2*(n+1)^2*2 := by nlinarith [Nat.mul_self_le_mul_self hn]
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem scale_bounds {m : ℕ} (hm : 256 ≤ m) :
    2 ≤ m / (m.log2+1)^2 ∧ m / (m.log2+1)^2 ≤ m/8 := by
  have hm0 : m ≠ 0 := by omega
  have h8 : 8 ≤ m.log2 := (Nat.le_log2 hm0).mpr hm
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr ((exp_bound _ h8).trans (Nat.log2_self_le hm0)),
    Nat.div_le_div_left ?_ (by decide)⟩
  nlinarith

/-- If each paid piece uses at least `m/d + 1` edges, more than `m/d`
pieces would use at least `(m/d + 1)^2 > m^2/d^2` edges. -/
private theorem count_bound {m d k : ℕ} (hd : 0 < d) (h : k * (m/d+1) ≤ m^2/d^2) :
    k ≤ m/d := by
  by_contra! hn
  have low : (m/d+1)^2 ≤ k*(m/d+1) := by
    rw [pow_two]; exact Nat.mul_le_mul_right _ hn
  have ub := (Nat.le_div_iff_mul_le (show 0 < d^2 by positivity)).mp (low.trans h)
  have lt := Nat.pow_lt_pow_left (Nat.lt_mul_div_succ m hd) (n := 2) (by decide)
  rw [mul_pow, Nat.mul_comm (d^2)] at lt
  exact (not_lt_of_ge ub) lt

end EG184.Sparse

namespace EG184

/-- Sparse step of the joint packet bound, with absolute cutoff `256`,
child factor `3/4` and budget constant `2`. All divisions are natural floors. -/
theorem sparse_reduction {S : Finset ℕ} {F : Finset Edge}
    (hm : 256 ≤ S.card) (hF : Valid S F)
    (he : F.card ≤ S.card^2 / (S.card.log2+1)^4) :
    ∃ (S₁ : Finset ℕ) (F₁ : Finset Edge) (S₂ : Finset ℕ) (F₂ : Finset Edge) (k : ℕ),
      Valid S₁ F₁ ∧ Valid S₂ F₂ ∧ S₁.card ≤ 3*S.card/4 ∧ S₂.card ≤ 3*S.card/4 ∧
      k + S₁.card + S₂.card ≤ S.card + 2*S.card/(S.card.log2+1)^2 ∧
      ∀ k₁ k₂, Cost F₁.val k₁ → Cost F₂.val k₂ → Cost F.val (k+k₁+k₂) := by
  classical
  let m := S.card
  let ell := m.log2+1
  let d := ell^2
  let r := m/d
  let q := m/4+1
  have large : 256 ≤ m := hm
  have hd : 0 < d := by dsimp [d,ell]; positivity
  have hpow : d^2 = ell^4 := by dsimp [d]; ring
  obtain ⟨H,hHF,k,hcount,hshort,lift⟩ := Sparse.strip_long_cycles F r
  have hk : k ≤ r := by
    apply Sparse.count_bound hd
    rw [hpow]
    exact (Nat.le_add_right _ _).trans (hcount.trans he)
  obtain ⟨hr, hwidth⟩ : 2 ≤ r ∧ r ≤ m/8 := Sparse.scale_bounds hm
  obtain ⟨c⟩ := Sparse.balanced_separation (S := S) (q := q) hshort hr (by change m/4+1 ≤ m; omega)
  obtain ⟨F₁,F₂,h₁,h₂,dis,un⟩ := c.partition (fun e he => hF e (hHF he))
  have h₁card := Finset.card_union_of_disjoint c.disj
  have h₂card : (S \ c.side).card + c.side.card = m := Finset.card_sdiff_add_card_eq_card c.side_sub
  have hlo : m/4+1 ≤ c.side.card := c.lower
  have hhi : c.side.card ≤ 2*(m/4+1) := c.upper
  have hsep := c.width
  refine ⟨c.side ∪ c.sep, F₁, S \ c.side, F₂, k, h₁, h₂, ?_, ?_, ?_, ?_⟩
  · change _ ≤ 3*m/4
    omega
  · change _ ≤ 3*m/4
    omega
  · have budget : k + (c.side ∪ c.sep).card + (S \ c.side).card ≤ m + 2*r := by omega
    exact budget.trans (Nat.add_le_add_left (Nat.mul_div_le_mul_div_assoc 2 m d) m)
  · intro k₁ k₂ hc₁ hc₂
    have h := hc₁.disjUnion hc₂ dis
    rw [un] at h
    simpa only [Nat.add_assoc] using lift _ h

end EG184
