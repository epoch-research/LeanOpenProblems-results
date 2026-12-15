import Submission.Route
import Submission.Vector

/-!
# A triangular grid lemma

At each level the terms represented by coordinates `x` with `w i x ≠ 0`
enter as possible shifts. While their magnitudes can depend polynomially
on the label blocks, the positive integer scales `t` can be fixed before
these polynomials are known. Each level can test a coloring which depends
on all the earlier label blocks.
-/

namespace Erdos172.Grid
open Finset

section Low
variable {d e : ℕ} {f g : Lab → ℤ}

lemma Low.const (c : ℤ) : Low d (fun _ ↦ c) :=
  fun _ _ ↦ ⟨_, (Pack.Deg.const c).mono (Nat.zero_le _), fun _ ↦ rfl⟩

lemma Low.mono (hf : Low d f) (h : d ≤ e) : Low e f := by
  intro i u
  obtain ⟨P, hp, he⟩ := hf i u
  exact ⟨P, hp.mono h, he⟩

lemma Low.add (hf : Low d f) (hg : Low d g) : Low d (fun u ↦ f u + g u) := by
  intro i u
  obtain ⟨P, hp, he⟩ := hf i u
  obtain ⟨Q, hq, he'⟩ := hg i u
  exact ⟨_, hp.add hq, fun v ↦ congrArg₂ (· + ·) (he v) (he' v)⟩

lemma Low.mul (hf : Low d f) (hg : Low e g) : Low (d+e) (fun u ↦ f u * g u) := by
  intro i u
  obtain ⟨P, hp, he⟩ := hf i u
  obtain ⟨Q, hq, he'⟩ := hg i u
  exact ⟨_, hp.mul hq, fun v ↦ congrArg₂ (· * ·) (he v) (he' v)⟩

lemma Low.sum {X : Type} (s : Finset X) (F : X → Lab → ℤ) (h : ∀ x ∈ s, Low d (F x)) :
    Low d (fun u ↦ ∑ x ∈ s, F x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Low.const (d := d) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun x hx ↦ h x (mem_insert_of_mem hx))

lemma Low.prod {X : Type} (s : Finset X) (F : X → Lab → ℤ) (h : ∀ x ∈ s, Low d (F x)) :
    Low (s.card*d) (fun u ↦ ∏ x ∈ s, F x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; apply Low.const
  | @insert a s ha ih =>
    simp only [prod_insert ha, card_insert_of_notMem ha, add_mul, one_mul, add_comm (s.card*d)]
    exact (h a (mem_insert_self ..)).mul (ih fun x hx ↦ h x (mem_insert_of_mem hx))

end Low

/-- Finite test paths and bounded scales. The offset `U` respects the prefix
congruences of the input, and does not disturb common divisors. -/
theorem grid (n d : ℕ) (X K : Type) [Fintype X] [Fintype K] [Nonempty K]
    (w : ℕ → X → ℕ) (hw : ∀ i j, i ≤ j → ∀ x, w i x = 0 → w j x = 0)
    (S : Finset (X → ℤ)) :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (t : Lab → ℕ → ℕ) (R : ℕ),
      0 < R ∧ (∀ u i, 0 < t u i) ∧ (∀ u i, i < n → t u i ≤ R) ∧
      (∀ u v i, u i = v i → t u i = t v i) ∧
      ∀ F : X → Lab → ℤ, (∀ x, Low d (F x)) → ∃ U : Lab → ℤ,
        (∀ m : ℤ, (∀ x u, m ∣ F x u) → ∀ u, m ∣ U u) ∧
        (∀ i < n, ∀ u v, Same i u v → ∀ m : ℤ,
          (∀ x, w i x = 0 → ∀ a, Same i u a → F x u = F x a) →
          (∀ x, w i x ≠ 0 → ∀ a, Same i u a → m ∣ F x a) → m ∣ U u - U v) ∧
        ∀ f : ℕ → Lab → ℤ → K, (∀ i < n, ∀ u v, Same i u v → f i u = f i v) →
          ∃ u ∈ box, ∀ i < n, ∀ v ∈ S, (∀ x, w i x = 0 → v x = 0) →
            f i u (U u) = f i u (U u + ∑ x, F x u * (v x * scale n w (t u) x)) := by
  classical
  obtain ⟨E,hE,he,step,b,D,hs,hb,hd,hwin⟩ := vector n X K w hw S
  let query (r : ℕ → E) (v : X → ℤ) (x : X) :=
    b r x + v x * scale n w (fun i ↦ step i (r i)) x
  have hq (r) (v) (hv : v ∈ S) : query r v ∈ D := (hd r).2 v hv
  let T (i : ℕ) (r : ℕ → E) (C : D → K) :=
    ∀ s, Same (i+1) r s → ∀ v, ∀ hv : v ∈ S, (∀ x, w i x = 0 → v x = 0) →
      C ⟨b s, (hd s).1⟩ = C ⟨query s v, hq s v hv⟩
  have hl (i) (_hi : i < n) (r s : ℕ → E) (h : Same (i+1) r s) (C) : T i r C ↔ T i s C := by
    constructor
    · exact fun H u hu ↦ H u (fun j hj ↦ (h j hj).trans (hu j hj))
    · exact fun H u hu ↦ H u (fun j hj ↦ (h j hj).symm.trans (hu j hj))
  have hx (i) (hi : i < n) (r : ℕ → E) (C : D → K) : ∃ e, T i (Function.update r i e) C := by
    let c (x : X → ℤ) := if h : x ∈ D then C ⟨x,h⟩ else Classical.arbitrary K
    obtain ⟨e,h⟩ := hwin i hi r c
    refine ⟨e, ?_⟩
    intro s hu v hv hw'
    have hri : Same i r s := fun j hj ↦ ((Same.update i r e) j hj).trans (hu j (by omega))
    have hsi : s i = e := (hu i (by omega)).symm.trans (Function.update_self ..)
    have ht : c (b s) = c (query s v) := h s hri hsi v hv hw'
    simpa only [c, dif_pos (hd s).1, dif_pos (hq s v hv)] using ht
  obtain ⟨box,hbox,plan,hp,hroute⟩ := route n d E D K T hl hx
  let R := 1 + ∑ i ∈ range n, ∑ e, step i e
  let t (u : Lab) (i : ℕ) := step i (plan u i)
  have bound (u : Lab) (i : ℕ) (hi : i < n) : t u i ≤ R := by
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (single_le_sum (f := fun j ↦ ∑ e, step j e)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hi))
    exact single_le_sum (f := step i) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
  refine ⟨box,hbox,t,R,Nat.add_pos_left Nat.one_pos _,fun u i ↦ hs _ _,bound,
    fun u v i h ↦ congrArg (step i) (hp u v i h), ?_⟩
  intro F hF
  let g (q : D) (u : Lab) := ∑ x, F x u * q.val x
  have hg (q : D) : Low d (g q) := by
    apply Low.sum univ (fun x u ↦ F x u * q.val x)
    intro x _
    exact (hF x).mul (Low.const (d := 0) _)
  obtain ⟨W, hW, h⟩ := hroute g hg
  let zero := fun _ : ℕ ↦ (∅ : Finset ℕ)
  let U (u : Lab) := W u - W zero + ∑ x, F x u * b (plan u) x
  refine ⟨U, ?_, ?_, ?_⟩
  · intro m hm u
    have hg' (q a) : m ∣ g q a := dvd_sum fun x _ ↦ dvd_mul_of_dvd_left (hm x a) _
    exact dvd_add (hW 0 (Nat.zero_le n) u zero (by intro k hk; omega) m
      (fun q a b _ _ ↦ dvd_sub (hg' q a) (hg' q b)))
      (dvd_sum fun x _ ↦ dvd_mul_of_dvd_left (hm x u) _)
  · intro i hi u v huv m hfix hmul
    have hs' : Same i (plan u) (plan v) := fun j hj ↦ hp u v j (huv _ hj)
    unfold U
    rw [add_sub_add_comm, sub_sub_sub_cancel_right, ← sum_sub_distrib]
    apply dvd_add
    · refine hW i hi.le u v huv m ?_
      intro q a b ha hb'
      unfold g
      rw [← sum_sub_distrib]
      apply dvd_sum
      intro x _
      by_cases hzero : w i x = 0
      · rw [← hfix x hzero _ ha, ← hfix x hzero _ hb', sub_self]; exact dvd_zero _
      · exact dvd_sub (dvd_mul_of_dvd_left (hmul x hzero _ ha) _)
          (dvd_mul_of_dvd_left (hmul x hzero _ hb') _)
    · refine dvd_sum fun x _ ↦ ?_
      by_cases hzero : w i x = 0
      · rw [hfix x hzero _ huv, hb i hi.le _ _ hs' x (.inr hzero), sub_self]; exact dvd_zero _
      · exact dvd_sub (dvd_mul_of_dvd_left (hmul x hzero _ (fun _ _ ↦ rfl)) _)
          (dvd_mul_of_dvd_left (hmul x hzero _ huv) _)
  · intro f hf
    obtain ⟨u,hu,hsu⟩ := h (fun i u z ↦ f i u (z - W zero)) (by
      intro i hi u v hv; rw [hf i hi u v hv])
    refine ⟨u,hu, ?_⟩
    intro i hi v hv hw'
    have heq := hsu i hi (plan u) (fun _ _ ↦ rfl) v hv hw'
    change f i u (W u + ∑ x, F x u * b (plan u) x - W zero) =
      f i u (W u + ∑ x, F x u * (b (plan u) x + v x * scale n w (t u) x) - W zero) at heq
    simp only [U, mul_add, sum_add_distrib] at *
    convert heq using 2 <;> abel
end Erdos172.Grid
