import Submission.Light.PLHost
import Submission.Light.PLProjection
import Submission.Light.PLStart

/-! # Finite error budget and the hereditary induction

Tests are allowed to have different position spaces. `cert i w S m` is
typically bounded packing of the restrictions of `S` to witness `i` at a
fixed leaf tuple; the proof needs only that it persists under deletion. -/
namespace PP.PL
open Filter Finset
noncomputable section
open Classical
universe u v
variable {I : Type u} [Fintype I] {K : ℕ} {X : Host K → Type v}

/-- Pull a subtree test back to full pages, charging each failed subtree at its
own scale. `keep` and `lost` can be any finite sets, not necessarily a partition
of the universe of subtree maps. -/
theorem pull_test {A : Type*} {Y : Type*} (S : Finset A) (π : A → Y) (keep lost : Finset Y)
    {q n d K e f : ℕ} (hf : f ≤ e) (hk : 1≤K)
    (hcov : ∀ x ∈ S, π x ∈ keep ∪ lost)
    (exts : ∀ y ∈ lost, (slice S π y).card ≤ (K*d)^(e-f))
    (hsmall : (q*K^e)*lost.card ≤ n*d^f) :
    ∃ S' ⊆ S, (∀ x ∈ S', π x ∈ keep) ∧ q*(S\S').card ≤ n*d^e := by
  let S' := S.filter fun x => π x ∈ keep
  have he : S\S' ⊆ S.filter fun x => π x ∈ lost := by
    intro x hx; obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨hx,(mem_union.mp (hcov x hx)).resolve_left (fun h => hn (mem_filter.mpr ⟨hx,h⟩))⟩
  refine ⟨S',filter_subset _ _,fun x hx => (mem_filter.mp hx).2,?_⟩
  have hh := lift_loss hf hk hsmall
  have h' := Nat.mul_le_mul_left (q*K^e) ((card_le_card he).trans (card_le_preimages S lost π exts))
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h'.trans hh :
    K^e*(q*(S\S').card) ≤ K^e*(n*d^e)) (by positivity)

/-- Natural-scale split of a dense family after all finite tests are intersected. -/
private theorem reduce_family {A : Type*} (S : Finset A) (keep : I → Finset A)
    {q m : ℕ} (hdens : m ≤ q*S.card)
    (hl : ∀ i, (2*q*Fintype.card I)*(S\keep i).card ≤ m) :
    ∃ S' ⊆ S, (∀ i, S' ⊆ keep i) ∧ m ≤ 2*q*S'.card := by
  let lost := univ.biUnion fun i => S\keep i
  let S' := S\lost
  refine ⟨S',sdiff_subset,?_,?_⟩
  · intro i x hx
    exact by_contra (fun h => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩⟩))
  · have hU : lost.card ≤ ∑ i, (S\keep i).card := card_biUnion_le
    have hsum : ∑ i, (2*q*Fintype.card I)*(S\keep i).card ≤ Fintype.card I * m := by
      simpa using sum_le_sum (s := univ) (fun i _ => hl i)
    rw [← mul_sum] at hsum
    have hls : 2*q*lost.card ≤ m := by
      cases isEmpty_or_nonempty I with
      | inl h => simp [lost]
      | inr h =>
        apply Nat.le_of_mul_le_mul_left (c := Fintype.card I) _ Fintype.card_pos
        calc Fintype.card I*(2*q*lost.card) = (2*q*Fintype.card I)*lost.card := by ring
             _ ≤ _ := (Nat.mul_le_mul_left _ hU).trans hsum
    have hparts := card_le_card_sdiff_add_card (s := S) (t := lost)
    change m ≤ 2*q*(S\lost).card
    have hh := Nat.mul_le_mul_left (2*q) hparts
    nlinarith only [hdens,hh,hls]

/-- Finish the estimate for fixed t,K,c by a finite collection of hereditary
packing tests. A test chooses its bound M(B) before seeing the host. Its error
budget is arbitrary and is chosen before B. -/
theorem finish_tests {T : Page} {β c : ℝ} {t : ℕ} (h : T.lo<T.hi) (hB : T.Budget β)
    (pages : (w : Host K) → Finset (X w))
    (cert : I → (w : Host K) → Finset (X w) → ℕ → Prop)
    (mono : ∀ i w S S' m, S' ⊆ S → cert i w S m → cert i w S' m)
    (lower : ∃ q : ℕ, ∀ᶠ w in regime β K, w.Dense c → w.n*w.d^T.e ≤ q*(pages w).card)
    (thin : ∀ i (q : ℕ), ∃ M : ℕ → ℕ, ∀ᶠ w in regime β K, w.Dense c →
      ¬ Oriented T t w.G w.col w.b → ∃ S ⊆ pages w, cert i w S (M w.B) ∧
        q*((pages w)\S).card ≤ w.n*w.d^T.e)
    (fibres : ∀ M : I → ℕ, ∃ A : ℕ, ∀ w (S : Finset (X w)), S ⊆ pages w →
      ¬ Oriented T t w.G w.col w.b → (∀ i, cert i w S (M i)) → S.card ≤ A*w.n^(T.p+1)) :
    ∀ᶠ w in regime β K, w.Dense c → Oriented T t w.G w.col w.b := by
  obtain ⟨q,hq⟩ := lower
  choose M hm using (fun i => thin i (2*q*Fintype.card I))
  choose A hA using fun B => fibres (fun i => M i B)
  have hp : (T.p:ℝ) ≤ β*T.e := hB T.lo T.hi le_rfl h le_rfl
  have he : 0<T.e := by unfold Page.e; omega
  filter_upwards [hq,eventually_all.mpr hm,compare_scale he hp K (2*q) A] with w hl hth hu
  intro hd; by_contra hexc
  choose keep hs hc hsm using fun i => hth i hd hexc
  obtain ⟨S,hS,hS',hSmat⟩ := reduce_family _ keep (hl hd) hsm
  have hsc := hA w.B w S hS hexc (fun i => mono _ _ _ _ _ (hS' i) (hc i))
  have := Nat.mul_le_mul_left (2*q) hsc
  exact (not_le_of_gt hu) (by simpa only [Nat.mul_assoc] using hSmat.trans this)

/-- The exact induction principle: smaller terminal deletions and exterior
intervals may be requested at *any* powers, densities and orientations. -/
theorem induct_links {β : ℝ} (hb : 0<β)
    (step : ∀ (T : Page), T.lo<T.hi → 2≤T.k → β*T.k<1 → T.Budget β → 0<T.p →
      (∀ U : Page, U.p<T.p → U.lo<U.hi → 2≤U.k → β*U.k<1 → U.Budget β → LightBound U β) →
      LightBound T β)
    (T : Page) (h : T.lo<T.hi) (hk : 2≤T.k) (hc : β*T.k<1) (hB : T.Budget β) : LightBound T β := by
  induction hn : T.p using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases Nat.eq_zero_or_pos T.p with hz|hp
    · exact light_zero T h hz β hb.le
    · apply step T h hk hc hB hp
      intro U hU hu hku hcU hBU
      exact ih U.p (hn ▸ hU) U hu hku hcU hBU rfl

end
end PP.PL
