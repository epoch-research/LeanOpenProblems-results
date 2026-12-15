import FormalConjecturesUtil

/-!
# Bounded-Branching Hitting Set Kernel and Growth Thresholds

Helper lemmas establishing the threshold function `thresholdF` (`Tendsto thresholdF atTop atTop`)
and the bounded-branching hitting-set kernelization for hypergraphs of bounded edge size.
-/

namespace Erdos74Proof

/-- Odd-girth target sequence `M(k) = 20 (k + 2)^3`. -/
def M (k : ℕ) : ℕ := 20 * (k + 2) ^ 3

lemma two_le_M (k : ℕ) : 2 ≤ M k := by
  unfold M
  have h : 1 ≤ (k + 2) ^ 3 := Nat.one_le_pow 3 (k + 2) (by omega)
  omega

lemma strictMono_M : StrictMono M := by
  intro a b hab
  unfold M
  have hpow : (a + 2) ^ 3 < (b + 2) ^ 3 := by
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  omega

lemma shell_bound_lt_M (k : ℕ) : ((k + 1) * (k + 2) + 1) * (8 * k + 9) < M k := by
  unfold M
  have h : 20 * (k + 2) ^ 3 =
      ((k + 1) * (k + 2) + 1) * (8 * k + 9) + (12 * k ^ 3 + 87 * k ^ 2 + 189 * k + 133) := by
    ring
  omega

/-- Vertex-count threshold `B(k) = (M(k) + 1) * M(k)^(k + 1)`. -/
def B (k : ℕ) : ℕ := (M k + 1) * M k ^ (k + 1)

lemma strictMono_B : StrictMono B := by
  intro a b hab
  unfold B
  have hM : M a < M b := strictMono_M hab
  have hMpos : 0 < M b := by have := two_le_M b; omega
  have hpow1 : M a ^ (a + 1) < M b ^ (a + 1) :=
    Nat.pow_lt_pow_left hM (by omega)
  have hpow2 : M b ^ (a + 1) ≤ M b ^ (b + 1) :=
    Nat.pow_le_pow_right hMpos (by omega)
  have hpow : M a ^ (a + 1) < M b ^ (b + 1) := lt_of_lt_of_le hpow1 hpow2
  have hpow_pos : 0 < M b ^ (b + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  nlinarith

lemma lt_B (k : ℕ) : k < B k := by
  induction k with
  | zero =>
    unfold B M
    norm_num
  | succ k ih =>
    have hlt : B k < B (k + 1) := strictMono_B (Nat.lt_succ_self k)
    omega

/-- Slowly diverging monotone threshold function `f(n) = |{k < n : B(k) < n}|`. -/
def thresholdF (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k ↦ B k < n)).card

lemma thresholdF_le_of_le_B {n k : ℕ} (hn : n ≤ B k) : thresholdF n ≤ k := by
  unfold thresholdF
  have hsub : (Finset.range n).filter (fun j ↦ B j < n) ⊆ Finset.range k := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    by_contra hjk
    have hkj : k ≤ j := by omega
    have hBk : B k ≤ B j := strictMono_B.monotone hkj
    omega
  exact (Finset.card_le_card hsub).trans (by simp)

lemma le_thresholdF_of_B_lt {n k : ℕ} (hn : B k < n) : k + 1 ≤ thresholdF n := by
  unfold thresholdF
  have hsub : Finset.range (k + 1) ⊆ (Finset.range n).filter (fun j ↦ B j < n) := by
    intro j hj
    simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
    have hjk : j ≤ k := by omega
    have hBj : B j ≤ B k := strictMono_B.monotone hjk
    have hjB : j < B j := lt_B j
    omega
  simpa using Finset.card_le_card hsub

lemma tendsto_thresholdF : Filter.Tendsto thresholdF Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro K
  refine ⟨B K + 1, fun n hn ↦ ?_⟩
  have hBK : B K < n := by omega
  have := le_thresholdF_of_B_lt hBK
  omega

/-- Auxiliary sum bound for `List.flatMap` length. -/
lemma length_flatMap_le {α γ : Type*} (l : List γ) (g : γ → List α) (C : ℕ)
    (hg : ∀ x ∈ l, (g x).length ≤ C) :
    (l.flatMap g).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx : (g x).length ≤ C := hg x (by simp)
    have hxs : (xs.flatMap g).length ≤ xs.length * C :=
      ih (fun y hy ↦ hg y (by simp [hy]))
    nlinarith

/-- Bounded-branching hitting-set kernelization: if no set of `≤ k` elements hits all `P`-members
of a family with edge sizes `≤ M₀` (`2 ≤ M₀`), then a finite sublist of length `< M₀^(k+1)` already
has no hitting set of size `≤ k`. -/
theorem hitting_set_kernel {α β : Type*} [DecidableEq β]
    (E_of : α → Finset β) (M₀ : ℕ) (hM₀ : 2 ≤ M₀)
    (hcard : ∀ a : α, (E_of a).card ≤ M₀) :
    ∀ (k : ℕ) (P : α → Prop),
      (∀ T : Finset β, T.card ≤ k → ∃ a : α, P a ∧ Disjoint T (E_of a)) →
      ∃ L : List α,
        (∀ a ∈ L, P a) ∧
        L.length + 1 ≤ M₀ ^ (k + 1) ∧
        ∀ T : Finset β, T.card ≤ k → ∃ a ∈ L, Disjoint T (E_of a) := by
  intro k
  induction k with
  | zero =>
    intro P hP
    obtain ⟨a₀, ha₀P, _⟩ := hP ∅ (by simp)
    refine ⟨[a₀], ?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_singleton] at ha
      rwa [ha]
    · simp only [List.length_singleton, Nat.zero_add, pow_one]
      omega
    · intro T hT
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hT0
      exact ⟨a₀, by simp, Finset.disjoint_empty_left _⟩
  | succ k ih =>
    intro P hP
    obtain ⟨a₀, ha₀P, _⟩ := hP ∅ (by simp)
    have h_branch : ∀ e ∈ E_of a₀,
        ∃ L_e : List α,
          (∀ a ∈ L_e, P a ∧ e ∉ E_of a) ∧
          L_e.length + 1 ≤ M₀ ^ (k + 1) ∧
          ∀ T' : Finset β, T'.card ≤ k → ∃ a ∈ L_e, Disjoint T' (E_of a) := by
      intro e _
      apply ih (fun a ↦ P a ∧ e ∉ E_of a)
      intro T' hT'
      have hcard_ins : (insert e T').card ≤ k + 1 :=
        (Finset.card_insert_le e T').trans (by omega)
      obtain ⟨a, haP, hdisj⟩ := hP (insert e T') hcard_ins
      rw [Finset.disjoint_insert_left] at hdisj
      exact ⟨a, ⟨haP, hdisj.1⟩, hdisj.2⟩
    let pickL : β → List α := fun e ↦
      if he : e ∈ E_of a₀ then (h_branch e he).choose else []
    have hpick_spec : ∀ e (he : e ∈ E_of a₀),
        (∀ a ∈ pickL e, P a ∧ e ∉ E_of a) ∧
        (pickL e).length + 1 ≤ M₀ ^ (k + 1) ∧
        ∀ T' : Finset β, T'.card ≤ k → ∃ a ∈ pickL e, Disjoint T' (E_of a) := by
      intro e he
      simp only [pickL, dif_pos he]
      exact (h_branch e he).choose_spec
    let L : List α := a₀ :: (E_of a₀).toList.flatMap pickL
    refine ⟨L, ?_, ?_, ?_⟩
    · intro a ha
      simp only [L, List.mem_cons, List.mem_flatMap, Finset.mem_toList] at ha
      rcases ha with rfl | ⟨e, he, hae⟩
      · exact ha₀P
      · exact ((hpick_spec e he).1 a hae).1
    · have hpow_pos : 1 ≤ M₀ ^ (k + 1) := Nat.one_le_pow (k + 1) M₀ (by omega)
      have hlen_sub : ((E_of a₀).toList.flatMap pickL).length ≤
          (E_of a₀).toList.length * (M₀ ^ (k + 1) - 1) := by
        apply length_flatMap_le
        intro e he
        rw [Finset.mem_toList] at he
        have := (hpick_spec e he).2.1
        omega
      rw [Finset.length_toList] at hlen_sub
      have hc0 : (E_of a₀).card ≤ M₀ := hcard a₀
      have hmul : (E_of a₀).card * (M₀ ^ (k + 1) - 1) ≤ M₀ * (M₀ ^ (k + 1) - 1) :=
        Nat.mul_le_mul_right _ hc0
      have hlenL : L.length = 1 + ((E_of a₀).toList.flatMap pickL).length := by
        simp [L, Nat.add_comm]
      have hpow_succ : M₀ ^ (k + 1 + 1) = M₀ * M₀ ^ (k + 1) := by
        rw [pow_succ, Nat.mul_comm]
      have hexpand : M₀ * (M₀ ^ (k + 1) - 1) + M₀ = M₀ * M₀ ^ (k + 1) := by
        cases hpow : M₀ ^ (k + 1) with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          ring
      omega
    · intro T hT
      by_cases hdisj0 : Disjoint T (E_of a₀)
      · exact ⟨a₀, by simp [L], hdisj0⟩
      · rw [Finset.not_disjoint_iff] at hdisj0
        obtain ⟨e, heT, heE⟩ := hdisj0
        let T' := T.erase e
        have hT'card : T'.card ≤ k := by
          dsimp [T']
          have := Finset.card_erase_of_mem heT
          omega
        obtain ⟨a, ha_mem, ha_disj⟩ := (hpick_spec e heE).2.2 T' hT'card
        have he_not_a : e ∉ E_of a := ((hpick_spec e heE).1 a ha_mem).2
        have hT_eq : T = insert e T' := (Finset.insert_erase heT).symm
        have hdisj_full : Disjoint T (E_of a) := by
          rw [hT_eq, Finset.disjoint_insert_left]
          exact ⟨he_not_a, ha_disj⟩
        refine ⟨a, ?_, hdisj_full⟩
        simp only [L, List.mem_cons, List.mem_flatMap, Finset.mem_toList]
        exact Or.inr ⟨e, heE, ha_mem⟩

lemma mem_foldr_union_of_mem {α W : Type*} [DecidableEq W]
    (V_of : α → Finset W) {L : List α} {a : α} (ha : a ∈ L) :
    V_of a ⊆ L.foldr (fun x acc ↦ V_of x ∪ acc) ∅ := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.foldr_cons]
    rcases ha with rfl | hxs
    · exact Finset.subset_union_left
    · exact (ih hxs).trans Finset.subset_union_right

lemma card_foldr_union_le {α W : Type*} [DecidableEq W]
    (V_of : α → Finset W) (C : ℕ) (hV : ∀ a, (V_of a).card ≤ C) (L : List α) :
    (L.foldr (fun a acc ↦ V_of a ∪ acc) ∅).card ≤ C * L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons]
    calc
      (V_of x ∪ xs.foldr (fun a acc ↦ V_of a ∪ acc) ∅).card
          ≤ (V_of x).card + (xs.foldr (fun a acc ↦ V_of a ∪ acc) ∅).card :=
        Finset.card_union_le _ _
      _ ≤ C + C * xs.length := Nat.add_le_add (hV x) ih
      _ = C * (xs.length + 1) := by ring

end Erdos74Proof
