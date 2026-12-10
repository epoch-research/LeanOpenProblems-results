import Submission.PowerGap773

/-! # Common small denominator on dense original rows

A large actual norm can be tested by a single bounded word on the pair of short labels.
No supposition that the surviving labels distribute evenly between congruence classes. -/
noncomputable section
namespace Erdos773.PowerGap
open Finset
open scoped BigOperators

/-- A signed complex average at least `2ε` supplies true `ε`-rich rows. -/
theorem rich_card {α : Type*} (S : Finset α) (F : α → ℂ) (hS : S.Nonempty) (ε : ℝ)
    (hε : 0≤ε) (hFb : ∀ x ∈ S, ‖F x‖≤1) (hit : 2*ε ≤ ‖𝔼 x∈S, F x‖) :
    ε*S.card ≤ ((S.filter fun x ↦ ε≤‖F x‖).card:ℝ) := by
  have hs : (0:ℝ)<S.card := by exact_mod_cast hS.card_pos
  have hl : 2*ε*(S.card:ℝ) ≤ ∑ x ∈ S, ‖F x‖ := by
    rw [expect_eq_sum_div_card,norm_div] at hit; simp at hit
    exact ((le_div_iff₀ hs).mp hit).trans (norm_sum_le ..)
  have hu : (∑ x ∈ S, ‖F x‖) ≤ S.card * ε + (S.filter fun x ↦ ε≤‖F x‖).card :=
    calc
      _ ≤ ∑ x ∈ S, (ε + if ε≤‖F x‖ then (1:ℝ) else 0) := sum_le_sum fun x hx ↦ by
        split_ifs with h <;> linarith [hFb x hx]
      _ = _ := by simp [sum_add_distrib, sum_boole]
  linarith

/-- In the original coordinate set freeze any integral labels assigned only to rich rows.
This preserves the *same* tests satisfying the approximation, not simply a dense set of labels. -/
theorem rich_freeze {α : Type*} (S : Finset α) (F : α → ℂ) (hS : S.Nonempty) (ε : ℝ)
    (hε : 0≤ε) (hFb : ∀ x ∈ S, ‖F x‖≤1) (hit : 2*ε ≤ ‖𝔼 x∈S, F x‖) {Q : ℕ} (hQ : 0<Q)
    (P : ℕ → α → Prop) (labels : ∀ x∈S, ε ≤ ‖F x‖ → ∃ q, q ∈ Icc 1 Q ∧ P q x) :
    ∃ q ∈ Icc 1 Q, ∃ E ⊆ S, ε * S.card ≤ (Q:ℝ) * E.card ∧ ∀ x ∈ E, ε ≤ ‖F x‖ ∧ P q x := by
  classical
  let A := S.filter fun x ↦ ε≤‖F x‖
  have lab (x) (hx : x∈A) := labels x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  let q (x : α) := if hx : x∈A then (lab x hx).choose else 1
  have hq (x) (hx : x∈A) : q x ∈ Icc 1 Q ∧ P (q x) x := by simpa [q,hx] using (lab x hx).choose_spec
  have hne : (Icc 1 Q).Nonempty := nonempty_Icc.mpr hQ
  obtain ⟨v,hv,hmax⟩ := exists_max_image (Icc 1 Q) (fun v ↦ (A.filter fun x ↦ q x = v).card) hne
  let E := A.filter (fun x ↦ q x=v)
  have hcount : A.card ≤ Q*E.card := by
    calc
      _ = ∑ j ∈ Icc 1 Q, (A.filter fun x ↦ q x=j).card := by
        simpa using (sum_fiberwise_of_maps_to (s := A) (g := q) (fun x hx ↦ (hq x hx).1) (fun _ ↦ (1:ℕ))).symm
      _ ≤ ∑ _j ∈ Icc 1 Q, E.card := sum_le_sum (fun j hj ↦ hmax j hj)
      _ = _ := by simp
  refine ⟨v,hv,E,(filter_subset _ _).trans (filter_subset _ _),(rich_card S F hS ε hε hFb hit).trans (by exact_mod_cast hcount),?_⟩
  intro x hx
  have hx' := (mem_filter.mp hx).1
  have eq := (mem_filter.mp hx).2
  exact ⟨(mem_filter.mp hx').2, eq ▸ (hq _ hx').2⟩

/-- Immediately usable real-to-natural density parameter for the dyadic-row readout. -/
theorem pool_freeze (P : Finset ℕ) (M Q : ℕ) {D : ℝ} (hP : P.Nonempty) (hQ : 0<Q)
    (hD : 0<D) (F : ℕ × ℕ → ℂ) (hFb : ∀ x∈P×ˢP, ‖F x‖≤1) (hit : 1/D ≤ ‖𝔼 m∈P, 𝔼 n∈P, F (m,n)‖)
    (W : ℕ → ℕ × ℕ → Prop) (hW : ∀ x∈P×ˢP, 1/(2*D)≤‖F x‖ → ∃ q∈Icc 1 Q, W q x) :
    ∃ q ∈ Icc 1 Q, ∃ E ⊆ P×ˢP,
      (M:ℝ)^2 ≤ (⌈2*D*(Q:ℝ)*((M:ℝ)/P.card)^2⌉₊:ℝ) * E.card ∧ (∀ x∈E, W q x) := by
  classical
  have hit' : 2*(1/(2*D)) ≤ ‖𝔼 x ∈ P×ˢP, F x‖ := by rw [expect_product,show 2*(1/(2*D))=1/D by field_simp]; exact hit
  obtain ⟨q,hq,E,hE,hen,hv⟩ := rich_freeze (P×ˢP) F (hP.product hP) (1/(2*D)) (by positivity) hFb hit' hQ W hW
  simp only [card_product,Nat.cast_mul] at hen
  have hp : (0:ℝ)<P.card := by exact_mod_cast hP.card_pos
  have h₁ : (P.card:ℝ)^2 ≤ (2*D)*(Q*E.card) := by field_simp at hen; linarith only [hen]
  have he : (M:ℝ)^2 ≤ 2*D*(Q:ℝ)*((M:ℝ)/P.card)^2*E.card := by
    calc
      _ = ((M:ℝ)/P.card)^2 * P.card^2 := by field_simp
      _ ≤ ((M:ℝ)/P.card)^2 * ((2*D)*(Q*E.card)) := by gcongr
      _ = _ := by ring
  exact ⟨q,hq,E,hE,he.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)), fun x hx ↦ (hv x hx).2⟩

end Erdos773.PowerGap
