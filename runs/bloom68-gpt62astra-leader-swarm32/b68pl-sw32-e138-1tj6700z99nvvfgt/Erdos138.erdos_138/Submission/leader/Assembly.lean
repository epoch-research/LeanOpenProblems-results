import Submission.Defs
/-! # Assembly of the two-stage probabilistic coloring -/
open Filter Finset
namespace E138

/-- Finite table giving a balancing color unless all the scaled slopes are near integers. -/
def MacroSpec : Prop := ∀ B m : ℕ, 0 < m → ∃ K : ℕ, 0 < K ∧ ∃ C : ℕ,
    ∀ᶠ k : ℕ in atTop, ∀ R : ℕ, 1 < R → ∃ b : ℕ → Bool, ∃ T : Finset (Fin k → Bool),
      T.card ≤ (k+1)^C ∧ (∀ a d, word k b a d ∈ T) ∧
      ∀ a d, Balanced (word k b a d) ∨ Near B m k K R d

/-- The integer quadratic energy, together with the chart checksums, has no threefold repeat. -/
def TagSpec : Prop := ∀ (B m k K R N a d : ℕ) (q : Fin m → ℕ),
    0 < B → 0 < m → 2 ≤ k → 0 < K → 1 < R → (∀ j, 0 < q j) →
    Pairwise (fun i j => Nat.Coprime (q i) (q j)) →
    16*B*R^2*k^4 < ∏ j, q j → K*N < R^B → 0 < d → a+(k-1)*d ≤ N →
    ∀ x, (Finset.univ.filter (fun t : Fin k => word k (tag B m k K R q) a d t = x)).card ≤ 2

/-- Few exceptional key words, thanks to affine charts and quadratic energies. -/
def CountSpec : Prop := ∀ B m K : ℕ, 0 < B → 0 < m → 0 < K → ∃ C : ℕ,
    ∀ᶠ k : ℕ in atTop, ∀ R : ℕ, 1 < R → ∀ q : Fin m → ℕ, ∀ Q : ℕ, 2 ≤ Q →
      (∀ j, 0 < q j ∧ q j ≤ Q) → ∃ T : Finset (Fin k → Tag B m),
       T.card ≤ (k+1)^C * Q^(3*m+8*(B+1)^2) ∧
       ∀ a d, Near B m k K R d → word k (tag B m k K R q) a d ∈ T

/-- The elementary asymptotic inequalities needed in the counting proof. -/
def ParamSpec : Prop := ∀ L : ℕ, ∃ s B m : ℕ, 2 ≤ s ∧ 0 < B ∧ 0 < m ∧
    ∀ K C : ℕ, ∀ᶠ t : ℕ in atTop, let k := B*m*t; let N : ℕ := 2^(L*k)
    ∃ (R Q : ℕ) (q : Fin m → ℕ), 1 < R ∧ 2 ≤ Q ∧ (∀ j, 0 < q j ∧ q j ≤ Q) ∧
      Pairwise (fun i j => Nat.Coprime (q i) (q j)) ∧ K*N < R^B ∧
      16*B*R^2*k^4 < ∏ j,q j ∧
      2 * ((N+1)^2 : ℕ) * (1/(s:ℝ))^(k/16) +
        2 * (((k+1)^C * Q^(3*m+8*(B+1)^2) : ℕ) : ℝ) * (1-1/(s:ℝ))^(k/2) < 1

/-- Apply one sparse random flip per key, using independence only between distinct keys. -/
def SpliceSpec : Prop := ∀ (α : Type) [DecidableEq α] (s k : ℕ), 2 ≤ s → 2 ≤ k →
    ∀ (G E : Finset ((Fin k → Bool) × (Fin k → α))),
    (∀ w, w ∈ G ∨ w ∈ E → ∀ x, (Finset.univ.filter (fun t => w.2 t = x)).card ≤ 2) →
    (∀ w ∈ G, Balanced w.1) →
    2 * (G.card : ℝ) * (1/(s:ℝ))^(k/16) +
      2 * (E.card : ℝ) * (1-1/(s:ℝ))^(k/2) < 1 →
    ∃ f : α → Bool, ∀ w, w ∈ G ∨ w ∈ E → ∀ z : Bool, ¬∀ t, Bool.xor (w.1 t) (f (w.2 t)) = z

/-- On a fixed arithmetic subsequence of lengths, the interval can have any geometric size. -/
theorem many_good (hm : MacroSpec) (ht : TagSpec) (hc : CountSpec) (hp : ParamSpec)
    (hs : SpliceSpec) (L : ℕ) : ∃ S : ℕ, 0 < S ∧
    ∀ᶠ t : ℕ in atTop, ∃ f : ℕ → Bool, ∀ a d, 0 < d → a+(S*t-1)*d ≤ 2^(L*(S*t)) →
      ∀ z, ¬∀ i : Fin (S*t), f (a+i.val*d) = z := by
  classical
  obtain ⟨s,B,m,hs2,hB,hm0,hparam⟩ := hp L
  obtain ⟨K,hK,Cb,hmacro⟩ := hm B m hm0
  obtain ⟨Ch,hcount⟩ := hc B m K hB hm0 hK
  have hS := Nat.mul_pos hB hm0
  refine ⟨B*m,hS,?_⟩
  have htend : Tendsto (fun t : ℕ => B*m*t) atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [eventually_ge_atTop y] with t ht'
    exact le_trans ht' (Nat.le_mul_of_pos_left _ hS)
  filter_upwards [htend.eventually hmacro, htend.eventually hcount, hparam K (Cb+Ch),
    htend.eventually (eventually_ge_atTop 2)] with t hm' hc' hp' hk
  let k := B*m*t
  let N : ℕ := 2^(L*k)
  change 2 ≤ k at hk
  obtain ⟨R,Q,q,hR,hQ,hq,hcop,hKN,hprod,hprob⟩ := hp'
  obtain ⟨b,Tb,hTb,hbmem,hdich⟩ := hm' R hR
  obtain ⟨Tk,hTk,hkmem⟩ := hc' R hR q Q hQ hq
  let key := tag B m k K R q
  let pairs := ((range (N+1)) ×ˢ (range (N+1))).filter fun x : ℕ × ℕ =>
    0 < x.2 ∧ x.1+(k-1)*x.2 ≤ N
  let words (x : ℕ × ℕ) := (word k b x.1 x.2, word k key x.1 x.2)
  let fp := fun x : ℕ × ℕ => Balanced (word k b x.1 x.2)
  let G := (pairs.filter fp).image words
  let E := (pairs.filter (fun x => ¬fp x)).image words
  have hGc : G.card ≤ (N+1)^2 := by
    calc
      G.card ≤ pairs.card := card_image_le.trans (Finset.card_filter_le ..)
      _ ≤ _ := (Finset.card_filter_le ..).trans_eq (by simp [sq])
  have hEs : E ⊆ Tb ×ˢ Tk := by
    rintro _ he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 he
    have hnear := (hdich x.1 x.2).resolve_left (mem_filter.1 hx).2
    exact mem_product.2 ⟨hbmem .., hkmem _ _ hnear⟩
  have hEc : E.card ≤ (k+1)^(Cb+Ch) * Q^(3*m+8*(B+1)^2) := calc
    E.card ≤ _ := card_le_card hEs
    _ = _ := card_product ..
    _ ≤ _ := Nat.mul_le_mul hTb hTk
    _ = _ := by simp only [k, pow_add, mul_assoc]
  have hmem (a d : ℕ) (hd : 0<d) (hbd : a+(k-1)*d ≤ N) : (a,d) ∈ pairs := by
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 ?_⟩, hd, hbd⟩
    have := Nat.le_mul_of_pos_left d (show 0<k-1 by omega)
    omega
  have hall (w) (hw : w ∈ G ∨ w ∈ E) : ∃ x ∈ pairs, words x = w := by
    rcases hw with hg | he <;>
      first | obtain ⟨x,hx,rfl⟩ := mem_image.1 hg | obtain ⟨x,hx,rfl⟩ := mem_image.1 he
    all_goals exact ⟨x,(mem_filter.1 hx).1,rfl⟩
  have hz : 0 ≤ 1-1/(s:ℝ) := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hs']
  obtain ⟨ff,hff⟩ := hs (Tag B m) s k hs2 hk G E (by
    intro w hw x
    obtain ⟨⟨a,d⟩, hpair,rfl⟩ := hall w hw
    obtain ⟨hd,hbd⟩ := (mem_filter.1 hpair).2
    exact ht B m k K R N a d q hB hm0 hk hK hR (fun j=> (hq j).1) hcop hprod hKN hd hbd x) (by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hw
    exact (mem_filter.1 hx).2) (by
    apply lt_of_le_of_lt _ hprob
    gcongr)
  refine ⟨fun x => Bool.xor (b x) (ff (key x)), ?_⟩
  intro a d hd hbd c hmono
  apply hff (words (a,d)) ?_ c hmono
  have hpair := hmem a d hd hbd
  by_cases hf : fp (a,d)
  · exact Or.inl (mem_image_of_mem words (mem_filter.2 ⟨hpair,hf⟩))
  · exact Or.inr (mem_image_of_mem words (mem_filter.2 ⟨hpair,hf⟩))

end E138
