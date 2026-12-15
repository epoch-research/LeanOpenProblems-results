import Submission.Avoid

/-!
# Simultaneous local success and injectivity

At each site the output consists of two labels and a failure flag.  Nearby
sites may share random inputs.  For distant sites a marginal bound on the
second label suffices for the collision estimate.
-/

namespace Erdos181.Law
open Finset Function
noncomputable section

variable {Ω A X Y : Type} [Fintype Ω] [Fintype A]

/-- A record of all data at one site. -/
def record (x : A → Ω → X) (y : A → Ω → Y) (bad : A → Ω → Prop) (i : A) (w : Ω) :=
  (x i w, y i w, bad i w)

/-- A cut retaining the sites `u,v` that does not retain any site separated from both. -/
def Separates (μ : Law Ω) (r : A → Ω → X) (d : A → Finset A) :=
  ∀ u v, ∃ s : Cut μ,
    (∀ i, i = u ∨ i = v → ∀ a b, r i (s.take a b) = r i a) ∧
    (∀ i, i ∉ d u → i ∉ d v → ∀ a b, r i (s.take a b) = r i b)

omit [Fintype A] in
private lemma far_clash [Fintype Y]
    {μ : Law Ω} {x : A → Ω → X} {y : A → Ω → Y} {bad : A → Ω → Prop}
    {d : A → Finset A} (hs : Separates μ (record x y bad) d)
    {m : ℝ} (hm : ∀ i z, μ.P (fun w ↦ y i w = z) ≤ m)
    {i j : A} (h : j ∉ d i) : μ.P (fun w ↦ y i w = y j w) ≤ m := by
  classical
  obtain ⟨s, hs₁, hs₂⟩ := hs i i
  have hu (a b : Ω) : y i (s.take a b) = y i a :=
    congrArg (fun p ↦ p.2.1) (hs₁ i (Or.inl rfl) a b)
  have hv (a b : Ω) : y j (s.take a b) = y j b :=
    congrArg (fun p ↦ p.2.1) (hs₂ j h h a b)
  unfold P
  rw [← s.taken]
  simp only [hu, hv]
  exact E_bound fun a ↦ (P_congr (fun _ ↦ eq_comm)).le.trans (hm j (y i a))

/-- Sufficient quantitative condition for avoiding local failures and collisions. -/
theorem avoid_collisions [Fintype Y]
    (μ : Law Ω) (x : A → Ω → X) (y : A → Ω → Y) (bad : A → Ω → Prop)
    (d : A → Finset A) (hd : ∀ i, i ∈ d i) (hs : Separates μ (record x y bad) d)
    (D : ℕ) (hb : ∀ i, #(d i) ≤ D)
    (p r t m : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hbad : ∀ i, μ.P (bad i) ≤ p)
    (hx : ∀ i j, i ≠ j → μ.P (fun w ↦ x i w = x j w) ≤ r)
    (hy : ∀ i j, i ≠ j → μ.P (fun w ↦ ¬bad i w ∧ y i w = y j w) ≤ t)
    (hy' : ∀ i z, μ.P (fun w ↦ y i w = z) ≤ m)
    (hsmall : 16 * D * (p + D * (r+t) + Fintype.card A * (r+m)) ≤ 1) :
    ∃ w, (∀ i, ¬bad i w) ∧ Injective (fun i ↦ x i w) ∧ Injective (fun i ↦ y i w) := by
  classical
  let e (i j : A) (w : Ω) := if i = j then bad i w else
     x i w = x j w ∨ (¬bad i w ∧ ¬bad j w ∧ y i w = y j w)
  have he (i j) : e i j = e j i := by
    funext a
    simp only [e]
    split_ifs <;> grind
  have hi (i j : A) (a b : Ω)
      (hu : record x y bad i a = record x y bad i b)
      (hv : record x y bad j a = record x y bad j b) : e i j a ↔ e i j b := by
    simp only [record, Prod.mk.injEq] at hu hv
    simp only [e, hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
  have hcut (i j : A) : ∃ s : Cut μ, (∀ a b, e i j (s.take a b) ↔ e i j a) ∧
      ∀ k l, k ∉ d i → k ∉ d j → l ∉ d i → l ∉ d j → ∀ a b,
        e k l (s.take a b) ↔ e k l b := by
    obtain ⟨s,h₁,h₂⟩ := hs i j
    exact ⟨s, fun a b ↦ hi i j _ a (h₁ i (.inl rfl) a b) (h₁ j (.inr rfl) a b),
      fun k l hk hk' hl hl' a b ↦ hi k l _ b (h₂ k hk hk' a b) (h₂ l hl hl' a b)⟩
  have hrow (i : A) : ∑ j, μ.P (e i j) ≤ p + D * (r+t) + Fintype.card A * (r+m) := by
    have h₁ (j : A) (hne : i ≠ j) : μ.P (e i j) ≤ r +
        μ.P (fun w ↦ ¬bad i w ∧ y i w = y j w) := by
      refine (P_mono (q := fun w ↦ x i w = x j w ∨ (¬bad i w ∧ y i w = y j w)) ?_).trans ?_
      · intro w hw
        simp only [e, if_neg hne] at hw
        exact hw.imp_right (fun h ↦ ⟨h.1, h.2.2⟩)
      · exact (P_or _ _ _).trans (add_le_add (hx i j hne) le_rfl)
    refine (sum_near_far (fun j ↦ μ.P (e i j)) i (d i) p (r+t) (r+m)
      (by positivity) (by positivity) ?_ ?_ ?_).trans ?_
    · simpa [e] using hbad i
    · exact fun j _ h ↦ (h₁ j (Ne.symm h)).trans (add_le_add le_rfl (hy _ _ (Ne.symm h)))
    · exact fun j hj h ↦ (h₁ j (Ne.symm h)).trans (add_le_add le_rfl
        ((P_mono fun _ h ↦ h.2).trans (far_clash hs hy' hj)))
    · gcongr
      exact hb i
  obtain ⟨w,_,hw⟩ := local_pairs μ e d hd he hb (by positivity) hsmall hrow hcut
  have hgood (i : A) : ¬bad i w := by simpa [e] using hw i i
  refine ⟨w,hgood,?_,?_⟩
  · intro i j h
    by_contra hn
    exact hw i j (by simp [e, hn, h])
  · intro i j h
    by_contra hn
    exact hw i j (by simp [e, hn, h, hgood])

end
end Erdos181.Law
