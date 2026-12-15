import Mathlib

/-!
# Auxiliary results for the disproof of Erdős Problem 74

We show that there is a function `f → ∞` such that every graph all of whose `n`-vertex subgraphs
can be made bipartite by deleting at most `f n` edges is `3`-colourable.
-/

namespace Erdos74Aux

open SimpleGraph

variable {V : Type*}

/-- `θ` is a circular `2`-colouring of `H` with error `ε`. -/
def Good (H : SimpleGraph V) (θ : V → ℝ) (ε : ℝ) : Prop :=
  ∀ u v, H.Adj u v → ∃ k : ℤ, |θ v - θ u - 1 / 2 - k| ≤ ε

/-- Every vertex set of size at most `m` spans a bipartite subgraph of `H`. -/
def LB (H : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ m → ∃ c : V → Bool, ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → c u ≠ c v

/-- Every vertex set of size at most `m` spans a subgraph of `H` which can be made bipartite
by deleting at most `k` edges. -/
def NearB (H : SimpleGraph V) (m k : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ m → ∃ (D : Finset (Sym2 V)) (c : V → Bool), D.card ≤ k ∧
    ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → s(u, v) ∉ D → c u ≠ c v

lemma Good.mono_graph {H₁ H₂ : SimpleGraph V} {θ : V → ℝ} {ε : ℝ} (h : H₁ ≤ H₂)
    (hG : Good H₂ θ ε) : Good H₁ θ ε :=
  fun u v huv => hG u v (h huv)

lemma Good.mono_eps {H : SimpleGraph V} {θ : V → ℝ} {ε ε' : ℝ} (h : ε ≤ ε')
    (hG : Good H θ ε) : Good H θ ε' := by
  intro u v huv
  obtain ⟨k, hk⟩ := hG u v huv
  exact ⟨k, hk.trans h⟩

lemma LB.mono {H₁ H₂ : SimpleGraph V} {m₁ m₂ : ℕ} (h : H₁ ≤ H₂) (hm : m₁ ≤ m₂)
    (hL : LB H₂ m₂) : LB H₁ m₁ := by
  intro S hS
  obtain ⟨c, hc⟩ := hL S (hS.trans hm)
  exact ⟨c, fun u hu v hv huv => hc u hu v hv (h huv)⟩

lemma NearB.mono {H₁ H₂ : SimpleGraph V} {m k : ℕ} (h : H₁ ≤ H₂)
    (hN : NearB H₂ m k) : NearB H₁ m k := by
  intro S hS
  obtain ⟨D, c, hD, hc⟩ := hN S hS
  exact ⟨D, c, hD, fun u hu v hv huv => hc u hu v hv (h huv)⟩

lemma NearB.lb {H : SimpleGraph V} {m : ℕ} (hN : NearB H m 0) : LB H m := by
  intro S hS
  obtain ⟨D, c, hD, hc⟩ := hN S hS
  have hD' : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hD)
  subst hD'
  exact ⟨c, fun u hu v hv huv => hc u hu v hv huv (by simp)⟩

/-- A circular `2`-colouring with error at most `1/6` yields a proper `3`-colouring. -/
lemma Good.three_col {H : SimpleGraph V} {θ : V → ℝ} {ε : ℝ} (hG : Good H θ ε)
    (hε : ε ≤ 1 / 6) : ∃ col : V → Fin 3, ∀ u v, H.Adj u v → col u ≠ col v := by
  classical
  refine ⟨fun v => if Int.fract (θ v) < 1 / 3 then 0 else
    if Int.fract (θ v) < 2 / 3 then 1 else 2, ?_⟩
  intro u v huv heq
  obtain ⟨k, hk⟩ := hG u v huv
  have hk' := hk.trans hε
  rw [abs_le] at hk'
  obtain ⟨hk1, hk2⟩ := hk'
  have hu0 := Int.fract_nonneg (θ u)
  have hu1 := Int.fract_lt_one (θ u)
  have hv0 := Int.fract_nonneg (θ v)
  have hv1 := Int.fract_lt_one (θ v)
  have hu := Int.floor_add_fract (θ u)
  have hv := Int.floor_add_fract (θ v)
  set a := Int.fract (θ u) with ha
  set b := Int.fract (θ v) with hb
  set m : ℤ := ⌊θ v⌋ - ⌊θ u⌋ - k with hm
  have hmR : (m : ℝ) = (⌊θ v⌋ : ℝ) - (⌊θ u⌋ : ℝ) - (k : ℝ) := by
    rw [hm]; push_cast; ring
  have key : |b - a| < 1 / 3 := by
    rw [abs_lt]
    simp only at heq
    split_ifs at heq with h1 h2 h3 h4 h5 h6 <;>
      first
        | (exfalso; revert heq; decide)
        | (constructor <;> linarith)
  rw [abs_lt] at key
  obtain ⟨key1, key2⟩ := key
  rcases le_or_gt m 0 with h | h
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    linarith

/-- A proper `2`-colouring yields a circular `2`-colouring with zero error. -/
lemma good_of_bicol {H : SimpleGraph V} (c : V → Bool) (hc : ∀ u v, H.Adj u v → c u ≠ c v) :
    Good H (fun v => if c v then (1 / 2 : ℝ) else 0) 0 := by
  intro u v huv
  have h := hc u v huv
  cases hu : c u <;> cases hv : c v
  · exact absurd (hu.trans hv.symm) h
  · exact ⟨0, by simp [hu, hv]⟩
  · exact ⟨-1, by simp [hu, hv]; norm_num⟩
  · exact absurd (hu.trans hv.symm) h

lemma Good.symm_edge {θ : V → ℝ} {ε : ℝ} {u v : V} (h : ∃ k : ℤ, |θ v - θ u - 1 / 2 - k| ≤ ε) :
    ∃ k : ℤ, |θ u - θ v - 1 / 2 - k| ≤ ε := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k - 1, ?_⟩
  have : θ u - θ v - 1 / 2 - ((-k - 1 : ℤ) : ℝ) = -(θ v - θ u - 1 / 2 - k) := by
    push_cast; ring
  rw [this, abs_neg]
  exact hk

/-- Telescoping a circular `2`-colouring along a walk. -/
lemma walk_telescope {H : SimpleGraph V} {θ : V → ℝ} {ε : ℝ} (hG : Good H θ ε) :
    ∀ {a b : V} (w : H.Walk a b),
      ∃ k : ℤ, |θ b - θ a - (w.length : ℝ) / 2 - k| ≤ w.length * ε := by
  intro a b w
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons h p ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    obtain ⟨k₂, hk₂⟩ := hG _ _ h
    refine ⟨k₁ + k₂, ?_⟩
    rw [abs_le] at hk₁ hk₂ ⊢
    simp only [Walk.length_cons]
    push_cast
    constructor <;> nlinarith [hk₁.1, hk₁.2, hk₂.1, hk₂.2]

/-- A proper `2`-colouring alternates along a walk. -/
lemma walk_parity {H : SimpleGraph V} {c : V → Bool} :
    ∀ {a b : V} (w : H.Walk a b),
      (∀ u ∈ w.support, ∀ v ∈ w.support, H.Adj u v → c u ≠ c v) →
      (c a = c b ↔ Even w.length) := by
  intro a b w
  induction w with
  | nil => intro _; simp
  | @cons a' v' b' h p ih =>
    intro hc
    have h1 : c a' ≠ c v' :=
      hc _ (Walk.start_mem_support _) _ (by simp) h
    have ih' := ih (fun u hu v hv => hc u (by simp [hu]) v (by simp [hv]))
    rw [Walk.length_cons, Nat.even_add_one, ← ih']
    revert h1
    cases c a' <;> cases c v' <;> cases c b' <;> simp

/-- Adding a single edge to a graph with a circular `2`-colouring. -/
lemma single_edge {H₁ H₂ : SimpleGraph V} (x y : V) (hle : H₁ ≤ H₂)
    (h2 : ∀ u v, H₂.Adj u v → H₁.Adj u v ∨ s(u, v) = s(x, y))
    (ρ : ℕ) (hρ : 1 ≤ ρ) (hLB : LB H₂ (ρ + 1)) {θ : V → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hG : Good H₁ θ ε) :
    ∃ θ', Good H₂ θ' (max (ε + 1 / ρ) (ρ * ε)) := by
  classical
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hεle : ε ≤ max (ε + 1 / ρ) (ρ * ε) :=
    le_max_of_le_left (le_add_of_nonneg_right (by positivity))
  by_cases hxy : H₂.Adj x y
  swap
  · refine ⟨θ, ?_⟩
    intro u v huv
    rcases h2 u v huv with h | h
    · obtain ⟨k, hk⟩ := hG u v h
      exact ⟨k, hk.trans hεle⟩
    · exfalso
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy huv
      · exact hxy huv.symm
  by_cases hw : ∃ w : H₁.Walk x y, w.length ≤ ρ
  · -- Case 1: a short walk from `x` to `y`
    obtain ⟨w, hwl⟩ := hw
    refine ⟨θ, ?_⟩
    obtain ⟨c, hc⟩ := hLB w.support.toFinset (by
      calc w.support.toFinset.card ≤ w.support.length := List.toFinset_card_le _
        _ = w.length + 1 := Walk.length_support w
        _ ≤ ρ + 1 := by omega)
    have hpar := walk_parity (H := H₁) (c := c) w
      (fun u hu v hv huv => hc u (by simpa using hu) v (by simpa using hv) (hle huv))
    have hcxy : c x ≠ c y := hc x (by simp) y (by simp) hxy
    have hodd : ¬ Even w.length := fun he => hcxy (hpar.mpr he)
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨k, hk⟩ := walk_telescope hG w
    have hxyG : ∃ k : ℤ, |θ y - θ x - 1 / 2 - k| ≤ ρ * ε := by
      refine ⟨m + k, ?_⟩
      have : θ y - θ x - 1 / 2 - (((m : ℤ) + k : ℤ) : ℝ)
          = θ y - θ x - (w.length : ℝ) / 2 - k := by
        rw [hm]; push_cast; ring
      rw [this]
      refine hk.trans ?_
      have : (w.length : ℝ) ≤ ρ := by exact_mod_cast hwl
      exact mul_le_mul_of_nonneg_right this hε
    intro u v huv
    rcases h2 u v huv with h | h
    · obtain ⟨k, hk⟩ := hG u v h
      exact ⟨k, hk.trans hεle⟩
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨k, hk⟩ := hxyG
        exact ⟨k, hk.trans (le_max_right _ _)⟩
      · obtain ⟨k, hk⟩ := Good.symm_edge hxyG
        exact ⟨k, hk.trans (le_max_right _ _)⟩
  · -- Case 2: no short walk from `x` to `y`
    push Not at hw
    set g : V → ℕ := fun v => sInf {n : ℕ | n = ρ ∨ ∃ w : H₁.Walk x v, w.length = n} with hg
    have hmem : ∀ v, g v = ρ ∨ ∃ w : H₁.Walk x v, w.length = g v := fun v =>
      Nat.sInf_mem (s := {n : ℕ | n = ρ ∨ ∃ w : H₁.Walk x v, w.length = n}) ⟨ρ, Or.inl rfl⟩
    have hgle : ∀ v, g v ≤ ρ := fun v =>
      Nat.sInf_le (s := {n : ℕ | n = ρ ∨ ∃ w : H₁.Walk x v, w.length = n}) (Or.inl rfl)
    have hgx : g x = 0 := Nat.le_zero.mp
      (Nat.sInf_le (s := {n : ℕ | n = ρ ∨ ∃ w : H₁.Walk x x, w.length = n})
        (Or.inr ⟨Walk.nil, rfl⟩))
    have hgy : g y = ρ := by
      rcases hmem y with h | ⟨w, hw'⟩
      · exact h
      · have h1 := hw w
        have h2 := hgle y
        omega
    have hlip : ∀ u v, H₁.Adj u v → g v ≤ g u + 1 := by
      intro u v huv
      rcases hmem u with h | ⟨w, hw'⟩
      · have := hgle v; omega
      · exact Nat.sInf_le (s := {n : ℕ | n = ρ ∨ ∃ w : H₁.Walk x v, w.length = n})
          (Or.inr ⟨w.concat huv, by simp [hw']⟩)
    set c : ℝ := Int.fract (1 / 2 - (θ y - θ x)) with hc
    have hc0 : 0 ≤ c := Int.fract_nonneg _
    have hc1 : c < 1 := Int.fract_lt_one _
    have hcdef : c = 1 / 2 - (θ y - θ x) - ⌊1 / 2 - (θ y - θ x)⌋ := by
      rw [hc]; exact (Int.self_sub_floor _).symm
    refine ⟨fun v => θ v + c * (g v : ℝ) / ρ, ?_⟩
    have hxyG : ∃ k : ℤ, |(θ y + c * (g y : ℝ) / ρ) - (θ x + c * (g x : ℝ) / ρ) - 1 / 2 - k|
        ≤ max (ε + 1 / ρ) (ρ * ε) := by
      refine ⟨-⌊1 / 2 - (θ y - θ x)⌋, ?_⟩
      rw [hgx, hgy]
      have e : θ y + c * (ρ : ℝ) / ρ - (θ x + c * ((0 : ℕ) : ℝ) / ρ) - 1 / 2
          - ((-⌊1 / 2 - (θ y - θ x)⌋ : ℤ) : ℝ) = 0 := by
        have : c * (ρ : ℝ) / ρ = c := by field_simp
        rw [this]
        push_cast
        rw [hcdef]
        ring
      rw [e, abs_zero]
      exact hε.trans hεle
    intro u v huv
    rcases h2 u v huv with h | h
    · obtain ⟨k, hk⟩ := hG u v h
      refine ⟨k, ?_⟩
      have h1 := hlip u v h
      have h2 := hlip v u h.symm
      have hd : |(g v : ℝ) - (g u : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor
        · have : (g u : ℝ) ≤ (g v : ℝ) + 1 := by exact_mod_cast h2
          linarith
        · have : (g v : ℝ) ≤ (g u : ℝ) + 1 := by exact_mod_cast h1
          linarith
      have e : (θ v + c * (g v : ℝ) / ρ) - (θ u + c * (g u : ℝ) / ρ) - 1 / 2 - k
          = (θ v - θ u - 1 / 2 - k) + c * ((g v : ℝ) - g u) / ρ := by ring
      rw [e]
      refine le_trans ?_ (le_max_left _ _)
      refine (abs_add_le _ _).trans (add_le_add hk ?_)
      rw [abs_div, abs_mul, abs_of_nonneg hc0, abs_of_pos hρ']
      apply div_le_div_of_nonneg_right _ hρ'.le
      calc c * |(g v : ℝ) - g u| ≤ 1 * 1 :=
            mul_le_mul hc1.le hd (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxyG
      · exact Good.symm_edge (θ := fun v => θ v + c * (g v : ℝ) / ρ) hxyG

/-- Adding back at most `j` deleted edges to a graph with a very good circular `2`-colouring,
when the big graph has no short odd cycles. -/
lemma add_back (q : ℕ) (hq : 2 ≤ q) :
    ∀ (j : ℕ) (H : SimpleGraph V) (F : Finset (Sym2 V)) (θ : V → ℝ),
      F.card ≤ j → Good (H.deleteEdges ↑F) θ (2 / (q : ℝ) ^ (2 ^ j)) → LB H (q ^ (2 ^ j)) →
      ∃ θ', Good H θ' (2 / q) := by
  classical
  intro j
  induction j with
  | zero =>
    intro H F θ hF hG hL
    have : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    subst this
    refine ⟨θ, ?_⟩
    simpa using hG
  | succ j ih =>
    intro H F θ hF hG hL
    set Q : ℕ := q ^ (2 ^ j) with hQ
    have hQ2 : q ^ (2 ^ (j + 1)) = Q * Q := by
      rw [hQ, pow_succ, pow_mul, sq]
    have hQge : 2 ≤ Q := by
      calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (2 ^ j) := Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow
    have hQr : (q : ℝ) ^ (2 ^ j) = (Q : ℝ) := by
      rw [hQ]; push_cast; rfl
    have hQQ : (q : ℝ) ^ (2 ^ (j + 1)) = (Q : ℝ) * (Q : ℝ) := by
      rw [← hQr, pow_succ, pow_mul, sq]
    have hQge' : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQge
    have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
    rw [hQQ] at hG
    rw [hQ2] at hL
    rw [hQr] at ih
    rcases F.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ih H ∅ θ (by simp) (hG.mono_eps (by
        rw [div_le_div_iff₀ (by positivity) hQpos]
        nlinarith)) (hL.mono le_rfl (by nlinarith))
    · induction e using Sym2.ind with
      | _ x y =>
        have hle : H.deleteEdges ↑F ≤ H.deleteEdges ↑(F.erase s(x, y)) := by
          intro u v huv
          rw [deleteEdges_adj] at huv ⊢
          exact ⟨huv.1, fun h => huv.2 (Finset.mem_of_mem_erase h)⟩
        have h2 : ∀ u v, (H.deleteEdges ↑(F.erase s(x, y))).Adj u v →
            (H.deleteEdges ↑F).Adj u v ∨ s(u, v) = s(x, y) := by
          intro u v huv
          rw [deleteEdges_adj] at huv ⊢
          by_cases h : s(u, v) = s(x, y)
          · exact Or.inr h
          · exact Or.inl ⟨huv.1, fun hF => huv.2 (Finset.mem_erase.mpr ⟨h, hF⟩)⟩
        have hLB2 : LB (H.deleteEdges ↑(F.erase s(x, y))) (Q + 1) :=
          hL.mono (deleteEdges_le _) (by nlinarith)
        obtain ⟨θ₁, hθ₁⟩ := single_edge x y hle h2 Q (by omega) hLB2 (by positivity) hG
        have herr : max (2 / ((Q : ℝ) * (Q : ℝ)) + 1 / (Q : ℝ)) ((Q : ℝ) * (2 / ((Q : ℝ) * (Q : ℝ))))
            ≤ 2 / (Q : ℝ) := by
          apply max_le
          · have h1 : 2 / ((Q : ℝ) * (Q : ℝ)) ≤ 1 / (Q : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hQpos]
              nlinarith
            have h3 : (2 : ℝ) / (Q : ℝ) = 1 / (Q : ℝ) + 1 / (Q : ℝ) := by ring
            linarith
          · apply le_of_eq
            field_simp
        exact ih H (F.erase s(x, y)) θ₁ (by rw [Finset.card_erase_of_mem he]; omega)
          (hθ₁.mono_eps herr) (hL.mono le_rfl (by nlinarith))

/-- The recursion for the hitting lemma. -/
def R (L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => L + L * L * R L i

lemma le_R (L i : ℕ) : L ≤ R L i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact Nat.le_add_right _ _

/-- If every small vertex set can be made bipartite by deleting `i` edges, then there is a
global set of `i` edges meeting all short odd cycles. -/
lemma hitting (L : ℕ) : ∀ (i : ℕ) (H : SimpleGraph V), NearB H (R L i) i →
    ∃ F : Finset (Sym2 V), F.card ≤ i ∧ LB (H.deleteEdges ↑F) L := by
  classical
  intro i
  induction i with
  | zero =>
    intro H hN
    exact ⟨∅, by simp, by simpa [R] using hN.lb⟩
  | succ i ih =>
    intro H hN
    by_cases hLB : LB H L
    · exact ⟨∅, by simp, by simpa using hLB⟩
    · unfold LB at hLB
      push Not at hLB
      obtain ⟨S₀, hS₀, hbad⟩ := hLB
      set E₀ : Finset (Sym2 V) := (S₀ ×ˢ S₀).image (fun p => s(p.1, p.2)) with hE₀
      have hE₀card : E₀.card ≤ L * L := by
        calc E₀.card ≤ (S₀ ×ˢ S₀).card := Finset.card_image_le
          _ = S₀.card * S₀.card := Finset.card_product _ _
          _ ≤ L * L := Nat.mul_le_mul hS₀ hS₀
      have key : ∃ e ∈ E₀, NearB (H.deleteEdges {e}) (R L i) i := by
        by_contra hcon
        push Not at hcon
        have hcon' : ∀ e ∈ E₀, ∃ S : Finset V, S.card ≤ R L i ∧
            ∀ (D : Finset (Sym2 V)) (c : V → Bool), D.card ≤ i →
              ∃ u ∈ S, ∃ v ∈ S, (H.deleteEdges {e}).Adj u v ∧ s(u, v) ∉ D ∧ c u = c v := by
          intro e he
          have := hcon e he
          unfold NearB at this
          push Not at this
          exact this
        choose! Sf hSf1 hSf2 using hcon'
        set U : Finset V := S₀ ∪ E₀.biUnion Sf with hU
        have hUcard : U.card ≤ R L (i + 1) := by
          calc U.card ≤ S₀.card + (E₀.biUnion Sf).card := Finset.card_union_le _ _
            _ ≤ L + E₀.card * R L i :=
                add_le_add hS₀ (Finset.card_biUnion_le_card_mul _ _ _ hSf1)
            _ ≤ L + L * L * R L i :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hE₀card) _
        obtain ⟨D, c, hD, hc⟩ := hN U hUcard
        obtain ⟨u, hu, v, hv, huv, hcuv⟩ := hbad c
        have hD_mem : s(u, v) ∈ D := by
          by_contra hnot
          exact hc u (by simp [hU, hu]) v (by simp [hU, hv]) huv hnot hcuv
        have heE : s(u, v) ∈ E₀ := by
          rw [hE₀, Finset.mem_image]
          exact ⟨(u, v), by simp [hu, hv], rfl⟩
        obtain ⟨u', hu', v', hv', huv', hnD, hcuv'⟩ := hSf2 _ heE (D.erase s(u, v)) c
          (by rw [Finset.card_erase_of_mem hD_mem]; omega)
        rw [deleteEdges_adj] at huv'
        have hne : s(u', v') ≠ s(u, v) := by simpa using huv'.2
        have hsub : Sf s(u, v) ⊆ U := by
          intro z hz
          rw [hU, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨_, heE, hz⟩
        exact hc u' (hsub hu') v' (hsub hv') huv'.1
          (fun h => hnD (Finset.mem_erase.mpr ⟨hne, h⟩)) hcuv'
      obtain ⟨e, he, hNe⟩ := key
      obtain ⟨F', hF', hLB'⟩ := ih (H.deleteEdges {e}) hNe
      refine ⟨insert e F', ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · rw [deleteEdges_deleteEdges] at hLB'
        have hset : (↑(insert e F') : Set (Sym2 V)) = {e} ∪ ↑F' := by
          ext z; simp
        rw [hset]
        exact hLB'

/-- The scales. -/
def Q : ℕ → ℕ
  | 0 => 12
  | k + 1 => (Q k) ^ (2 ^ (k + 1))

lemma Q_zero : Q 0 = 12 := rfl

lemma Q_succ (k : ℕ) : Q (k + 1) = (Q k) ^ (2 ^ (k + 1)) := rfl

lemma Q_ge (k : ℕ) : k + 12 ≤ Q k := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    have h1 : Q k ^ 2 ≤ Q k ^ (2 ^ (k + 1)) := Nat.pow_le_pow_right (by omega) (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega))
    rw [Q_succ]
    nlinarith

/-- The thresholds: vertex sets of size at most `b j` should be within `j` edges of bipartite. -/
def b (j : ℕ) : ℕ := R (Q (j + 1)) j

lemma le_b (j : ℕ) : j ≤ b j := by
  have h1 := le_R (Q (j + 1)) j
  have h2 := Q_ge (j + 1)
  unfold b; omega

/-- The multi-scale induction. -/
lemma level (T : Finset V) : ∀ (d k : ℕ), T.card ≤ k + d → ∀ H : SimpleGraph V,
    (∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T) → LB H (Q (k + 1)) →
    (∀ j, k + 1 ≤ j → NearB H (b j) j) → ∃ θ, Good H θ (2 / (Q k : ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro k hT H hsupp hL hN
    obtain ⟨c, hc⟩ := hL T (by have := Q_ge (k + 1); omega)
    exact ⟨_, (good_of_bicol c (fun u v huv =>
      hc u (hsupp u v huv).1 v (hsupp u v huv).2 huv)).mono_eps (by positivity)⟩
  | succ d ih =>
    intro k hT H hsupp hL hN
    obtain ⟨F, hF, hLF⟩ := hitting (Q (k + 2)) (k + 1) H (hN (k + 1) le_rfl)
    obtain ⟨θ, hθ⟩ := ih (k + 1) (by omega) (H.deleteEdges ↑F)
      (fun u v huv => hsupp u v (deleteEdges_le _ huv)) hLF
      (fun j hj => (hN j (by omega)).mono (deleteEdges_le _))
    have hQ : (Q (k + 1) : ℝ) = (Q k : ℝ) ^ (2 ^ (k + 1)) := by
      rw [Q_succ]; push_cast; rfl
    rw [hQ] at hθ
    rw [Q_succ] at hL
    exact add_back (Q k) (by have := Q_ge k; omega) (k + 1) H F θ hF hθ hL

/-- A finitely supported graph which is nearly bipartite at all scales is `3`-colourable. -/
lemma main_finite (T : Finset V) (H : SimpleGraph V)
    (hsupp : ∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T) (hN : ∀ j, NearB H (b j) j) :
    ∃ col : V → Fin 3, ∀ u v, H.Adj u v → col u ≠ col v := by
  have hL : LB H (Q 1) := by
    have := (hN 0).lb
    simpa [b, R] using this
  obtain ⟨θ, hθ⟩ := level T T.card 0 (by omega) H hsupp hL (fun j _ => hN j)
  exact hθ.three_col (by rw [Q_zero]; norm_num)

/-- A graph which is nearly bipartite at all scales is `3`-colourable. -/
theorem main_colorable (G : SimpleGraph V) (hN : ∀ j, NearB G (b j) j) : G.Colorable 3 := by
  classical
  have key : ∀ G' : G.Subgraph, G'.verts.Finite →
      Nonempty (G'.coe →g (completeGraph (Fin 3))) := by
    intro G' hfin
    obtain ⟨col, hcol⟩ := main_finite hfin.toFinset G'.spanningCoe
      (fun u v huv => ⟨by simpa using G'.edge_vert huv, by simpa using G'.edge_vert huv.symm⟩)
      (fun j => (hN j).mono G'.spanningCoe_le)
    exact ⟨Coloring.mk (fun v => col v.1) (fun {u v} huv => hcol u.1 v.1 huv)⟩
  exact nonempty_hom_of_forall_finite_subgraph_hom (fun G' hfin => (key G' hfin).some)

/-- The slowly growing function. -/
noncomputable def f (n : ℕ) : ℕ := sInf {j | n ≤ b j}

lemma f_le {n j : ℕ} (h : n ≤ b j) : f n ≤ j := Nat.sInf_le h

lemma le_b_f (n : ℕ) : n ≤ b (f n) :=
  Nat.sInf_mem (s := {j | n ≤ b j}) ⟨n, le_b n⟩

lemma tendsto_f : Filter.Tendsto f Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨(∑ j ∈ Finset.range M, b j) + 1, fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : b (f n) ≤ ∑ j ∈ Finset.range M, b j :=
    Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
  have h2 := le_b_f n
  omega

/-- The main theorem in terms of finite vertex sets. -/
theorem main_f (G : SimpleGraph V)
    (h : ∀ S : Finset V, ∃ (D : Finset (Sym2 V)) (c : V → Bool), D.card ≤ f S.card ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → s(u, v) ∉ D → c u ≠ c v) : G.Colorable 3 := by
  apply main_colorable
  intro j S hS
  obtain ⟨D, c, hD, hc⟩ := h S
  exact ⟨D, c, hD.trans (f_le hS), hc⟩

lemma subgraph_edgeSet_subset {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [Subgraph.mem_edgeSet] at he
    exact ⟨(x, y), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩

lemma subgraph_edgeSet_finite {G : SimpleGraph V} (A : G.Subgraph) (hfin : A.verts.Finite) :
    A.edgeSet.Finite :=
  ((hfin.prod hfin).image _).subset (subgraph_edgeSet_subset A)

lemma subgraph_edgeSet_ncard_le {G : SimpleGraph V} (A : G.Subgraph) (hfin : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  calc A.edgeSet.ncard
      ≤ ((fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts)).ncard :=
        Set.ncard_le_ncard (subgraph_edgeSet_subset A) ((hfin.prod hfin).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hfin.prod hfin)
    _ = A.verts.ncard * A.verts.ncard := Set.ncard_prod

/-- Deleting all edges of a subgraph leaves a bipartite graph. -/
lemma colorable_two_deleteEdges_edgeSet {G : SimpleGraph V} (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.Colorable 2 := by
  refine ⟨Coloring.mk (fun _ => 0) ?_⟩
  intro v w hvw
  exfalso
  have h := hvw
  rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at h
  exact h.2 (Subgraph.mem_edgeSet.mpr h.1)

/-- The main theorem in terms of subgraphs: if every finite subgraph `A` of `G` can be made
bipartite by deleting at most `f |A|` edges, then `G` is `3`-colourable. -/
theorem core (G : SimpleGraph V)
    (h : ∀ A : G.Subgraph, A.verts.Finite → ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
      E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.Colorable 2) : G.Colorable 3 := by
  classical
  apply main_f
  intro S
  set A : G.Subgraph := (⊤ : G.Subgraph).induce ↑S with hA
  have hverts : A.verts = ↑S := rfl
  have hfin : A.verts.Finite := by rw [hverts]; exact S.finite_toSet
  obtain ⟨E, hEsub, hEcard, ⟨col⟩⟩ := h A hfin
  have hEfin : E.Finite := (subgraph_edgeSet_finite A hfin).subset hEsub
  have hn : A.verts.ncard = S.card := by rw [hverts]; exact Set.ncard_coe_finset S
  have hmem : ∀ v, v ∈ S → v ∈ (A.deleteEdges E).verts := fun v hv => hv
  refine ⟨hEfin.toFinset,
    fun v => if hv : v ∈ S then decide (col ⟨v, hmem v hv⟩ = 0) else false, ?_, ?_⟩
  · rw [← hn, ← Set.ncard_eq_toFinset_card E hEfin]; exact hEcard
  · intro u hu v hv huv hnotD
    have hadj : (A.deleteEdges E).coe.Adj ⟨u, hmem u hu⟩ ⟨v, hmem v hv⟩ := by
      rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj]
      refine ⟨⟨hu, hv, huv⟩, ?_⟩
      simpa using hnotD
    have hne := col.valid hadj
    simp only [hu, hv, dite_true]
    intro heq
    apply hne
    have aux : ∀ a b : Fin 2, decide (a = 0) = decide (b = 0) → a = b := by decide
    exact aux _ _ heq

end Erdos74Aux
