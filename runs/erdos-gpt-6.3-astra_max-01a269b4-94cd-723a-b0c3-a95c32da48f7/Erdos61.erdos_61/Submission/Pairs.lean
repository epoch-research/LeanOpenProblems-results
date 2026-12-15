import Submission.Rectangles

/-!
# A dichotomy for graphs omitting an induced subgraph

If an induced `H`-free graph has a small independence number, then it has
large complete pairs. Switching to the complement gives the other color.
-/

namespace Erdos61

open SimpleGraph Finset Function

variable {I V : Type*}

/-- Preserve all edges of `H`, and send the pairs in the list `C` to nonedges. -/
def Fits (H : SimpleGraph I) (G : SimpleGraph V) (C : Finset (I × I)) (f : I → V) : Prop :=
  (∀ i j, H.Adj i j → G.Adj (f i) (f j)) ∧
  (∀ i j, (i,j) ∈ C → ¬G.Adj (f i) (f j))

variable [DecidableEq I] {H : SimpleGraph I} {G : SimpleGraph V}

lemma Fits.insert {C : Finset (I × I)} {f : I → V} {i j : I} :
    Fits H G (insert (i,j) C) f ↔ Fits H G C f ∧ ¬G.Adj (f i) (f j) := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun a b e => h.2 a b (mem_insert_of_mem e)⟩,h.2 i j (mem_insert_self _ _)⟩
  · rintro ⟨h,hij⟩
    refine ⟨h.1,?_⟩
    intro a b hab
    rcases mem_insert.mp hab with e | e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact hij
    · exact h.2 a b e

lemma fits_rectangular {i j : I} (hij : i ≠ j) (hn : ¬H.Adj i j) {C : Finset (I × I)}
    (hc : (i,j) ∉ C) (hc' : (j,i) ∉ C) : Rectangular (Fits H G C) i j := by
  intro f a b c d hu hv
  have combine (x y : I) (p : V → V → Prop) (hx : (x,y) ≠ (i,j)) (hy : (x,y) ≠ (j,i))
      (pu : p (update (update f i a) j b x) (update (update f i a) j b y))
      (pv : p (update (update f i c) j d x) (update (update f i c) j d y)) :
      p (update (update f i a) j d x) (update (update f i a) j d y) := by
    by_cases h : x ≠ j ∧ y ≠ j
    · simpa only [update_of_ne h.1,update_of_ne h.2] using pu
    · have h' : x ≠ i ∧ y ≠ i := by grind
      simpa only [update_apply,if_neg h'.1,if_neg h'.2] using pv
  constructor
  · intro x y hxy
    have hnot : (x,y) ≠ (i,j) := by rintro he; obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; contradiction
    have hnot' : (x,y) ≠ (j,i) := by
      rintro he; obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; exact hn hxy.symm
    exact combine x y G.Adj hnot hnot' (hu.1 x y hxy) (hv.1 x y hxy)
  · intro x y hxy
    exact combine x y (fun u v => ¬G.Adj u v) (fun he => hc (he ▸ hxy)) (fun he => hc' (he ▸ hxy))
      (hu.2 x y hxy) (hv.2 x y hxy)

variable [Fintype V] [Fintype I]

/-- Imposing each nonedge loses a factor at most `3 * s` with the additive slack
of one unrestricted slot. -/
lemma tally_fits (hn : 0 < Fintype.card V) {s : ℕ} (hs : 0 < s)
    (hG : ¬HasCompletePair G s) (C : Finset (I × I))
    (hC : ∀ x ∈ C, x.1 ≠ x.2 ∧ ¬H.Adj x.1 x.2) :
    let n := Fintype.card V
    let r := n ^ Fintype.card I
    n * tally (Fits H G ∅) + r ≤ (3 * s) ^ #C * (n * tally (Fits H G C) + r) := by
  intro n r
  induction C using Finset.induction_on with
  | empty => simp
  | @insert x C hx ih =>
    obtain ⟨i,j⟩ := x
    have hij : i ≠ j ∧ ¬H.Adj i j := hC _ (mem_insert_self _ _)
    specialize ih (fun x h => hC x (mem_insert_of_mem h))
    rw [card_insert_of_notMem hx, pow_succ, mul_assoc]
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    have hstep : n * tally (Fits H G C) ≤
        s * (n * tally (Fits H G (insert (i,j) C))) + 2 * s * r := by
      by_cases hrev : (j,i) ∈ C
      · have hle : tally (Fits H G C) ≤ tally (Fits H G (insert (i,j) C)) := by
          apply tally_mono
          exact fun f h => Fits.insert.mpr ⟨h,fun e => h.2 j i hrev e.symm⟩
        exact le_trans (Nat.mul_le_mul_left n hle)
          ((Nat.le_mul_of_pos_left _ hs).trans (Nat.le_add_right _ _))
      · have rect := fits_rectangular (G := G) hij.1 hij.2 hx hrev
        have hp : Fits H G (insert (i,j) C) =
            (fun f => Fits H G C f ∧ ¬G.Adj (f i) (f j)) := funext fun _ => propext Fits.insert
        rw [hp]
        exact tally_add_nonedge G hs hG hn hij.1 rect
    have hr : r ≤ s * r := Nat.le_mul_of_pos_left r hs
    linarith [Nat.zero_le (s * (n * tally (Fits H G (insert (i,j) C))))]

/-- Either a large complete pair or an explicit bound on the order. -/
theorem order_bound_of_no_complete_pair (hn : 0 < Fintype.card V) {s : ℕ} (hs : 0 < s)
    (hG : ¬HasCompletePair G s) (hH : ¬∃ g : I ↪ V, H = G.comap g) :
    let m := Fintype.card I
    let t := (G.indepNum + 2) ^ m
    Fintype.card V ≤ t ^ 2 + t ^ m * ((3 * s) ^ (m ^ 2) * (m ^ 2 + 1)) := by
  classical
  intro m t
  let n := Fintype.card V
  let r := n ^ m
  let C : Finset (I × I) := {x | x.1 ≠ x.2 ∧ ¬H.Adj x.1 x.2}
  have hC : ∀ x ∈ C, x.1 ≠ x.2 ∧ ¬H.Adj x.1 x.2 := fun _ h => (mem_filter.mp h).2
  have hcard : #C ≤ m ^ 2 := by simpa [sq,m] using card_le_univ C
  have hef (f : I → V) (hf : Fits H G C f) : ¬ Injective f := by
    intro hinj
    apply hH
    refine ⟨⟨f,hinj⟩,?_⟩
    ext i j
    change H.Adj i j ↔ G.Adj (f i) (f j)
    refine ⟨hf.1 i j,fun he => ?_⟩
    by_contra hne
    exact hf.2 i j (mem_filter.mpr ⟨mem_univ _,fun hij => he.ne (congrArg f hij),hne⟩) he
  have hlow : n * r ≤ t ^ 2 * r + t ^ m * (n * tally (Fits H G ∅)) := by
    unfold Fits
    simpa [t,r,n,m] using red_supersaturation hn H G
  have hupp : n * tally (Fits H G ∅) ≤ (3 * s) ^ (m ^ 2) * ((m ^ 2 + 1) * r) := by
    refine (Nat.le_add_right _ r).trans ((tally_fits hn hs hG C hC).trans ?_)
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hcard)
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (tally_noninj hef) _
  have hr : 0 < r := pow_pos hn _
  apply Nat.le_of_mul_le_mul_right _ hr
  exact hlow.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hupp) _).trans
    (le_of_eq (by ring)))

/-- Exponent in the complete-pair criterion. -/
def pairExp (m a : ℕ) := (2 * m) * 2 + (2 * m * m + ((2 + a) * (m ^ 2) + m ^ 2)) + 1

lemma force_complete_pair {k : ℕ} (hk : 2 ≤ k) (ha : G.indepNum ≤ k) (a : ℕ)
    (hn : k ^ pairExp (Fintype.card I) a < Fintype.card V)
    (hH : ¬∃ g : I ↪ V, H = G.comap g) : HasCompletePair G (k ^ a) := by
  by_contra hbad
  let m := Fintype.card I
  let t := (G.indepNum + 2) ^ m
  have hk' : 0 < k := by omega
  have ht : t ≤ k ^ (2 * m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) m
  have hle := order_bound_of_no_complete_pair (Nat.zero_le _ |>.trans_lt hn)
    (pow_pos hk' a) hbad hH
  apply (not_le.mpr hn)
  refine hle.trans ?_
  have hs : 3 * k ^ a ≤ k ^ (2 + a) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hm : m ^ 2 + 1 ≤ k ^ (m ^ 2) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hk _)
  have h₁ : t ^ 2 ≤ k ^ (2 * m * 2) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left ht _
  have h₂ : t ^ m * ((3 * k ^ a) ^ (m ^ 2) * (m ^ 2 + 1)) ≤
      k ^ (2 * m * m + ((2 + a) * (m ^ 2) + m ^ 2)) := by
    rw [pow_add, pow_mul, pow_add, pow_mul k (2 + a)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ht _) (Nat.mul_le_mul (Nat.pow_le_pow_left hs _) hm)
  let d := 2 * m * 2
  let e := 2 * m * m + ((2 + a) * (m ^ 2) + m ^ 2)
  refine (Nat.add_le_add h₁ h₂).trans ?_
  change k^d + k^e ≤ k^(d+e+1)
  calc
    _ ≤ k^(d+e) + k^(d+e) := Nat.add_le_add (Nat.pow_le_pow_right hk' (by omega))
        (Nat.pow_le_pow_right hk' (by omega))
    _ = k^(d+e) * 2 := (mul_two _).symm
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hk

omit [DecidableEq I] [Fintype V] [Fintype I] in
lemma avoids_compl (hH : ¬∃ g : I ↪ V, H = G.comap g) : ¬∃ g : I ↪ V, Hᶜ = Gᶜ.comap g := by
  rintro ⟨g,hg⟩
  have hc : Gᶜ.comap g = (G.comap g)ᶜ := by
    ext x y
    simp [SimpleGraph.compl_adj, g.injective.ne_iff]
  rw [hc] at hg
  exact hH ⟨g, by simpa only [compl_compl] using congrArg compl hg⟩

/-- The criterion applies inside every sufficiently large induced subgraph,
in both colors, with `k` measured in the original graph. -/
theorem both_complete_pairs {k : ℕ} (hk : 2 ≤ k) (h : homSize G ≤ k)
    (hH : ¬∃ g : I ↪ V, H = G.comap g) (a : ℕ)
    {W : Type*} [Fintype W] (f : W ↪ V)
    (hw : k ^ pairExp (Fintype.card I) a < Fintype.card W) :
    HasCompletePair (G.comap f) (k ^ a) ∧ HasCompletePair (G.comap f)ᶜ (k ^ a) := by
  have hG := (homSize_pull_le G f).trans h
  have hG' : ¬∃ g : I ↪ W, H = (G.comap f).comap g := by
    rintro ⟨g,hg⟩
    exact hH ⟨g.trans f,hg⟩
  exact ⟨force_complete_pair hk (max_le_iff.mp hG).1 a hw hG',
    force_complete_pair hk (by rw [indepNum_compl]; exact (max_le_iff.mp hG).2)
      a hw (avoids_compl hG')⟩

/-- Failure of the finite bound entails arbitrarily large powers in this more
restricted class of graphs, with prescribed polynomial-size complete pairs. -/
theorem pairs_of_failure (H : SimpleGraph I) (hH : ¬FiniteBound H) (a d : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ homSize G ∧ homSize G ^ d < n ∧
      (¬∃ g : I ↪ Fin n, H = G.comap g) ∧
      HasCompletePair G (homSize G ^ a) ∧ HasCompletePair Gᶜ (homSize G ^ a) := by
  obtain ⟨n,hn,G,hG,hk⟩ := (not_finiteBound_iff H).mp hH
    (d + pairExp (Fintype.card I) a + 1) (Nat.succ_pos _)
  have h₁ := two_le_homSize G hn
  have h₂ : 0 < homSize G := by omega
  have h₃ : homSize G ^ pairExp (Fintype.card I) a < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right h₂ (by omega)) hk
  refine ⟨n,G,h₁,lt_of_le_of_lt (Nat.pow_le_pow_right h₂ (by omega)) hk,hG,?_⟩
  exact both_complete_pairs h₁ le_rfl hG a (Function.Embedding.refl (Fin n)) h₃

end Erdos61
