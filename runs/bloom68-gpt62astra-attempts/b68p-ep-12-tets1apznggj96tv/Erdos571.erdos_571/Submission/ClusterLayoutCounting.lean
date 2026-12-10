import Submission.Interfaces

/-!
# A branching supply of tails

Count walks ending in `S` and avoiding a bounded set `Z`. Following a dense
continuation fixes the prefix one vertex at a time. For the remaining levels
we pay for excluding up to `L` neighbors at each step: the surviving root
can therefore supply fresh branches against *any* forbidden set of that size.
-/

namespace E571.ClusterLayoutAux

open Finset Route

variable {W : Type} [Fintype W] {G : SimpleGraph W} {j : ℕ}

/-- At most one member of an internally disjoint jump is lost per forbidden vertex. -/
theorem clean_jump {M : ℕ} {a b : W} (h : Jump G j M a b) (F : Finset W) :
    ∃ J : Finset (Route W j), J ⊆ between (paths G j) a b ∧ M ≤ J.card + F.card ∧
      ∀ r ∈ J, ∀ i : Fin (j+1), 0 < i.val → i.val < j → r i ∉ F := by
  classical
  obtain ⟨P, hP, hM, hap⟩ := h
  let bad (r : Route W j) := ∃ i : Fin (j+1), 0 < i.val ∧ i.val < j ∧ r i ∈ F
  let B := P.filter bad
  let pos (r : Route W j) : Fin (j+1) := if h : bad r then h.choose else 0
  have spec (r) (hr : r ∈ B) :
      0 < (pos r).val ∧ (pos r).val < j ∧ r (pos r) ∈ F := by
    have h := (mem_filter.mp hr).2
    simpa [pos, h] using h.choose_spec
  have hB : B.card ≤ F.card := by
    apply card_le_card_of_injOn (fun r => r (pos r)) (fun r hr => (spec r hr).2.2)
    intro r hr s hs he
    by_contra hn
    exact hap r (mem_filter.mp hr).1 s (mem_filter.mp hs).1 hn _ _ (spec r hr).1
      (spec r hr).2.1 (spec s hs).1 (spec s hs).2.1 he
  refine ⟨P \ B, fun _ hr => hP (mem_sdiff.mp hr).1, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card (filter_subset bad P)
    change (P \ B).card + B.card = P.card at this
    omega
  · intro r hr i hi hi' hhit
    exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, i, hi, hi', hhit⟩)

/-- `Branch n x` supplies fresh choices for `n` levels, with tips in `S`. -/
def Branch (G : SimpleGraph W) (S : Finset W) (L : ℕ) : ℕ → W → Prop
  | 0, x => x ∈ S
  | n + 1, x => ∀ F : Finset W, F.card ≤ L → ∃ y ∉ F, G.Adj x y ∧ Branch G S L n y

/-- The possible first-level cores form a pool larger than the exclusion budget. -/
theorem branch_neighbors {S : Finset W} {L n : ℕ} {x : W} (h : Branch G S L (n+1) x) :
    ∃ P : Finset W, L < P.card ∧ ∀ y ∈ P, G.Adj x y ∧ Branch G S L n y := by
  classical
  refine ⟨univ.filter (fun y => G.Adj x y ∧ Branch G S L n y), ?_, fun _ hy => (mem_filter.mp hy).2⟩
  by_contra! hh
  obtain ⟨y, hy, hxy, hb⟩ := h _ hh
  exact hy (mem_filter.mpr ⟨mem_univ _, hxy, hb⟩)

variable [DecidableRel G.Adj]

open scoped Classical in
private noncomputable def mass (G : SimpleGraph W) [DecidableRel G.Adj] (S Z : Finset W) : ℕ → W → ℕ
  | 0, x => if x ∈ S ∧ x ∉ Z then 1 else 0
  | n + 1, x => if x ∈ Z then 0 else ∑ y ∈ G.neighborFinset x, mass G S Z n y

private theorem mass_le {D : ℕ} (hdeg : ∀ x, G.degree x ≤ D) (S Z : Finset W)
    (n : ℕ) (x : W) : mass G S Z n x ≤ D^n := by
  classical
  induction n generalizing x with
  | zero => simp [mass]; split <;> omega
  | succ n ih =>
    simp only [mass, pow_succ']
    split
    · omega
    · calc
        _ ≤ ∑ _ ∈ G.neighborFinset x, D^n := sum_le_sum (fun y _ => ih y)
        _ = G.degree x * D^n := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hdeg _)

/-- An arbitrary family of distinct rooted walks is bounded by the recursive count. -/
private theorem card_le_mass (S Z : Finset W) (n : ℕ) (x : W) (P : Finset (Route W n))
    (hP : ∀ r ∈ P, Walk G r ∧ r.start = x ∧ r.finish ∈ S ∧ ∀ i, r i ∉ Z) :
    P.card ≤ mass G S Z n x := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  let r₀ := hne.choose
  have hr₀ : r₀ ∈ P := hne.choose_spec
  have hx : x ∉ Z := (hP r₀ hr₀).2.1 ▸ (hP r₀ hr₀).2.2.2 0
  clear hr₀ r₀
  induction n generalizing x with
  | zero =>
    have hxS : x ∈ S := by
      obtain ⟨r, hr⟩ := hne
      rw [← (hP r hr).2.1]; exact (hP r hr).2.2.1
    rw [mass, if_pos ⟨hxS, hx⟩, card_le_one]
    intro r hr s hs
    funext i
    have : i = 0 := Fin.ext (by simp)
    subst i
    exact (hP r hr).2.1.trans (hP s hs).2.1.symm
  | succ n ih =>
    let tail (r : Route W (n+1)) : Route W n := fun i => r i.succ
    let second (r : Route W (n+1)) := (tail r).start
    have hm (r) (hr : r ∈ P) : second r ∈ G.neighborFinset x := by
      apply (G.mem_neighborFinset ..).mpr
      rw [← (hP r hr).2.1]; exact (hP r hr).1 0
    rw [mass, if_neg hx, card_eq_sum_card_fiberwise (s := P) (f := second) (fun r hr => hm r hr)]
    apply sum_le_sum
    intro y _
    let T := P.filter (fun r => second r = y)
    change T.card ≤ _
    rcases T.eq_empty_or_nonempty with he | hT
    · simp [he]
    have heq : (T.image tail).card = T.card := by
      apply card_image_iff.mpr
      intro r hr s hs he
      funext i
      exact Fin.cases (((hP r (mem_filter.mp hr).1).2.1).trans
        (hP s (mem_filter.mp hs).1).2.1.symm) (congrFun he) i
    rw [← heq]
    apply ih
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      have hh := hP p (mem_filter.mp hp).1
      exact ⟨fun i => hh.1 i.succ, (mem_filter.mp hp).2, hh.2.2.1, fun i => hh.2.2.2 i.succ⟩
    · exact hT.image _
    · obtain ⟨p, hp⟩ := hT
      exact (mem_filter.mp hp).2 ▸ (hP p (mem_filter.mp hp).1).2.2.2 (Fin.succ 0)

/-- One averaging step. A forbidden neighbor costs at most `D^n` continuations. -/
private theorem dense_step {S Z : Finset W} {D n C L : ℕ} (hdeg : ∀ x, G.degree x ≤ D)
    {x : W} (h : (C+L) * D^(n+1) < D * mass G S Z (n+1) x) (F : Finset W) (hF : F.card ≤ L) :
    ∃ y ∉ F, G.Adj x y ∧ C * D^n < D * mass G S Z n y := by
  classical
  by_contra! hn
  let N := G.neighborFinset x
  have hN : N.card ≤ D := hdeg x
  have hsum : mass G S Z (n+1) x ≤ ∑ y ∈ N, mass G S Z n y := by
    rw [mass]; split <;> simp [N]
  have hhit : (N.filter (· ∈ F)).card ≤ L :=
    (card_le_card (fun _ hy => (mem_filter.mp hy).2)).trans hF
  have hmiss : (N.filter (· ∉ F)).card ≤ D := (card_filter_le ..).trans hN
  have hh : (∑ y ∈ N with y ∈ F, D * mass G S Z n y) ≤ L * (D * D^n) := calc
    _ ≤ ∑ _ ∈ N with _ ∈ F, D * D^n := by
      apply sum_le_sum; intro y _; exact Nat.mul_le_mul_left _ (mass_le hdeg S Z n y)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (D * D^n) hhit
  have hm : (∑ y ∈ N with y ∉ F, D * mass G S Z n y) ≤ D * (C * D^n) := calc
    _ ≤ ∑ _ ∈ N with _ ∉ F, C * D^n := by
      apply sum_le_sum; intro y hy
      exact hn y (mem_filter.mp hy).2 ((G.mem_neighborFinset ..).mp (mem_filter.mp hy).1)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (C * D^n) hmiss
  apply h.not_ge
  calc
    _ ≤ D * ∑ y ∈ N, mass G S Z n y := Nat.mul_le_mul_left _ hsum
    _ = _ := mul_sum ..
    _ ≤ L * (D * D^n) + D * (C * D^n) :=
      (sum_filter_add_sum_filter_not N (· ∈ F) _).symm.le.trans (Nat.add_le_add hh hm)
    _ = _ := by rw [pow_succ]; ring

private theorem branch_of_mass {S Z : Finset W} {D L : ℕ} (hdeg : ∀ x, G.degree x ≤ D)
    (n : ℕ) {x : W} (h : n * L * D^n < D * mass G S Z n x) : Branch G S L n x := by
  classical
  induction n generalizing x with
  | zero =>
    by_contra hx
    change x ∉ S at hx
    simp [mass, hx] at h
  | succ n ih =>
    rw [Nat.succ_mul] at h
    intro F hF
    obtain ⟨y, hy, hxy, hd⟩ := dense_step hdeg h F hF
    exact ⟨y, hy, hxy, ih hd⟩

private theorem dense_prefix {S Z : Finset W} {D L n : ℕ} (hdeg : ∀ x, G.degree x ≤ D)
    (j : ℕ) (hpos : 0 < n) (hn : n ≤ j) {x : W} (h : n * L * D^j < D * mass G S Z j x) :
    ∃ c ∉ Z, Branch G S L n c := by
  classical
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
    by_cases heq : n = j+1
    · subst n
      refine ⟨x, ?_, branch_of_mass hdeg _ h⟩
      intro hx; simp [mass, hx] at h
    · have hh : (n*L+0) * D^(j+1) < D * mass G S Z (j+1) x := by simpa using h
      obtain ⟨y, -, -, hy⟩ := dense_step hdeg hh ∅ (by simp)
      exact ih (by omega) hy

/-- Produce the Y cap, outside all reserved vertices. The recursive mass counts
all walks, but the initial lower bound only uses distinct, clean jump paths. -/
theorem branching_cap {S Z : Finset W} {a : W} {B D M L n : ℕ} (hj : 2 ≤ j)
    (hn : 0 < n) (hnj : n ≤ j) (ha : a ∉ Z) (hdeg : ∀ x, G.degree x ≤ D)
    (hsize : D^(j-1) ≤ B*S.card) (hjump : ∀ b ∈ S, Jump G j M a b)
    (hD : 2*B*Z.card + 1 ≤ D) (hM : Z.card + 2*B*(n*L+1) ≤ M) :
    ∃ c ∉ Z, Branch G S L n c := by
  classical
  let T := S \ Z
  let P := (paths G j).filter (fun r => r.start = a ∧ r.finish ∈ T ∧ ∀ i, r i ∉ Z)
  have hcount : P.card ≤ mass G S Z j a := by
    apply card_le_mass
    intro r hr
    obtain ⟨hp, hs, ht, hz⟩ := mem_filter.mp hr
    exact ⟨(mem_paths.mp hp).1, hs, (mem_sdiff.mp ht).1, hz⟩
  have hmany : 2*B*(n*L+1) * T.card ≤ P.card := by
    apply mul_card_image_le_card_of_maps_to (f := finish) (fun r hr => (mem_filter.mp hr).2.2.1)
    intro b hb
    obtain ⟨J, hJ, hc, hav⟩ := clean_jump (hjump b (mem_sdiff.mp hb).1) Z
    refine le_trans (show 2*B*(n*L+1) ≤ J.card by omega) (card_le_card ?_)
    intro r hr
    obtain ⟨hp, hs, he⟩ : r ∈ paths G j ∧ r.start = a ∧ r.finish = b := mem_filter.mp (hJ hr)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hs, he ▸ hb, fun i => ?_⟩, he⟩
    by_cases h₀ : i.val = 0
    · have hi : i = 0 := Fin.ext h₀
      subst i; change r.start ∉ Z; rwa [hs]
    by_cases h₁ : i.val = j
    · have hi : i = Fin.last j := Fin.ext h₁
      subst i; change r.finish ∉ Z; rw [he]; exact (mem_sdiff.mp hb).2
    exact hav r hr i (by omega) (by omega)
  have hsub : S.card ≤ T.card + Z.card := card_le_card_sdiff_add_card
  have hcost := Nat.mul_le_mul_left B hsub
  rw [Nat.mul_add] at hcost
  have hpay : 2*(B*Z.card) ≤ D^(j-1) :=
    (show 2*(B*Z.card) ≤ D by rw [← Nat.mul_assoc]; omega).trans (Nat.le_self_pow (by omega) D)
  have hdens : D^(j-1) ≤ 2*B*T.card := by rw [Nat.mul_assoc]; omega
  have hlow := (Nat.mul_le_mul_left (n*L+1) hdens).trans
    (show (n*L+1)*(2*B*T.card) ≤ mass G S Z j a by
      calc _ = 2*B*(n*L+1)*T.card := by ring
           _ ≤ _ := hmany.trans hcount)
  have hpow : D^(j-1) * D = D^j := by
    rw [← pow_succ]; congr 1; omega
  apply dense_prefix hdeg j hn hnj (x := a)
  calc
    _ < (n*L+1) * D^j := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ = D * ((n*L+1) * D^(j-1)) := by rw [← hpow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hlow

end E571.ClusterLayoutAux
