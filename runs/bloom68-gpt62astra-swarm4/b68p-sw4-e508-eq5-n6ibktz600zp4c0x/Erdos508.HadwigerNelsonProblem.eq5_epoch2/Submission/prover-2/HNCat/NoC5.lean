import Submission.HNCat.Clearance
import Submission.HNCat.Antipodal
import Submission.HNCat.Seams

/-!
# The pair-link at a point does not contain a pentagon

If it did, regular lists on the unit rim would be diagonals of that pentagon.
Lists at 60-degree neighbors are disjoint. Every such six-word has some disjoint
antipodal lists, which eliminate the fifth digit from the whole rim. The only
remaining diagonals that have disjoint partners form a single pair A,B. This
pair would alternate under 60 degrees, but the closure of the A trace is
separated from its own 60-degree shift. This disconnects the angle line.
-/

namespace HNCat.NoC5
open Set Filter Topology SimpleGraph
open HNCat.Seams

private def D (i : Digit) : Finset Digit := {i,i+2}
private def E (i : Digit) : Finset Digit := {i,i+1}

private theorem card_pair_test : ∀ S : Finset Digit, S.card ≤ 2 →
    (∀ i, ¬ S ⊆ E i) → ∃ i, S = D i := by decide
private theorem disjoint_diag_spare : ∀ i j : Digit, Disjoint (D i) (D j) →
    ∃ d : Digit, ∀ k : Digit, k ∉ D i → k ∉ D j → k = d := by decide
private theorem remain : ∀ i j d : Digit, Disjoint (D i) (D j) → d ∉ D i → d ∉ D j →
    (i = d+1 ∧ j = d+2) ∨ (i = d+2 ∧ j = d+1) := by decide
private theorem spare : ∀ d k : Digit, k ∉ D (d+1) → k ∉ D (d+2) → k = d := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem six_test : ∀ a b c d e f : Digit,
    Disjoint (D a) (D b) → Disjoint (D b) (D c) → Disjoint (D c) (D d) →
    Disjoint (D d) (D e) → Disjoint (D e) (D f) → Disjoint (D f) (D a) →
    Disjoint (D a) (D d) ∨ Disjoint (D b) (D e) ∨ Disjoint (D c) (D f) := by decide

private def diag (e : Digit ≃ Digit) (i : Digit) : Set Digit := e '' (D i : Set Digit)

private lemma mem_diag (e : Digit ≃ Digit) (i k : Digit) : e k ∈ diag e i ↔ k ∈ D i := by simp [diag]
private lemma diag_disjoint {e : Digit ≃ Digit} {i j : Digit} (hd : Disjoint (diag e i) (diag e j)) :
    Disjoint (D i) (D j) := by
  apply Finset.disjoint_left.mpr
  intro k hk hj
  exact Set.disjoint_left.mp hd ((mem_diag e i k).mpr hk) ((mem_diag e j k).mpr hj)

private lemma diag_compl {e : Digit ≃ Digit} {i j d : Digit}
    (h : ∀ k, k ∉ D i → k ∉ D j → k = d) : (diag e i ∪ diag e j)ᶜ ⊆ {e d} := by
  intro w hw
  obtain ⟨k, rfl⟩ := e.surjective w
  rw [Set.mem_compl_iff, Set.mem_union, mem_diag, mem_diag, not_or] at hw
  simpa using congrArg e (h k hw.1 hw.2)

/-- Identify any regular list as a diagonal of the relabeled link pentagon. -/
private lemma is_diag (e : Digit ≃ Digit) {S : Set Digit} (hc : S.ncard ≤ 2)
    (he : ∀ i, ¬ S ⊆ {e i,e (i+1)}) : ∃ i, S = diag e i := by
  classical
  let T := (e ⁻¹' S).toFinite.toFinset
  have hmem (k : Digit) : k ∈ T ↔ e k ∈ S := by simp [T]
  have hT : T.card ≤ 2 := by
    dsimp only [T]
    rw [← Set.ncard_eq_toFinset_card, Set.ncard_preimage_of_injective_subset_range e.injective (by simp)]
    exact hc
  have hE (i) : ¬ T ⊆ E i := by
    intro h
    apply he i
    intro w hw
    obtain ⟨k, rfl⟩ := e.surjective w
    have hh : k ∈ E i := h (hmem k |>.mpr hw)
    rcases Finset.mem_insert.mp hh with rfl | hk
    · exact Or.inl rfl
    · exact Or.inr (congrArg e (Finset.mem_singleton.mp hk))
  obtain ⟨i, hi⟩ := card_pair_test T hT hE
  refine ⟨i, ?_⟩
  ext w
  obtain ⟨k, rfl⟩ := e.surjective w
  rw [mem_diag, ← hi, hmem]

private theorem no_link_pentagon (M : OpenModel) (o : ℂ) (e : Digit ≃ Digit)
    (hlink : ∀ i, Link M o (e i) (e (i+1))) : False := by
  classical
  let L (θ : ℝ) := allowed M (circleMap o 1 θ)
  let α := Real.pi/3
  obtain ⟨G, _, hD, hshift, hreg⟩ := exists_sixty_invariant_regular_angles M o (R := 1) one_ne_zero
  have hcode {θ} (hθ : θ ∈ G) : ∃ i, L θ = diag e i := by
    apply is_diag e (hreg θ hθ).2
    intro i
    apply link_unit_exclusion (hlink i)
    simp [circleMap]
  have hdis {θ} (hθ : θ ∈ G) : Disjoint (L θ) (L (θ+α)) := regular_sixty_disjoint (hreg θ hθ).1
  have helim : ∃ d : Digit, ∀ θ : ℝ, e d ∉ L θ := by
    obtain ⟨t, ht⟩ := hD.nonempty
    let u (n : ℕ) := t + (n:ℝ)*α
    have us (n) : u (n+1) = u n + α := by simp [u, add_mul]; ring
    have uG (n) : u n ∈ G := by
      induction n with
      | zero => simpa [u] using ht
      | succ n ih => exact us n ▸ (hshift _).mpr ih
    choose a hA using fun n ↦ hcode (uG n)
    have dh (n) : Disjoint (diag e (a n)) (diag e (a (n+1))) := by rw [← hA, ← hA, us]; exact hdis (uG _)
    have heq : L (u 6) = L (u 0) := by
      dsimp [L,u,α]
      rw [show t + 6*(Real.pi/3) = t + 2*Real.pi by ring, periodic_circleMap]
      simp
    have d50 : Disjoint (diag e (a 5)) (diag e (a 0)) := by rw [← hA 0, ← heq, hA]; exact dh 5
    have elim (n : ℕ) (hd : Disjoint (D (a n)) (D (a (n+3)))) : ∃ d, ∀ θ, e d ∉ L θ := by
      obtain ⟨d, hd⟩ := disjoint_diag_spare _ _ hd
      have un : u (n+3) = u n + Real.pi := by dsimp [α,u]; push_cast; ring
      have h₁ := (hreg _ (uG n)).1
      have h₂ := (hreg _ (uG (n+3))).1
      change (∀ᶠ s in 𝓝 _, L s = L _) at h₁ h₂
      rw [hA n] at h₁
      rw [hA (n+3), un] at h₂
      exact ⟨d, antipodal_pair_exclude (M := M) (o := o) (diag_compl hd) h₁ h₂⟩
    rcases six_test _ _ _ _ _ _ (diag_disjoint (dh 0)) (diag_disjoint (dh 1)) (diag_disjoint (dh 2))
      (diag_disjoint (dh 3)) (diag_disjoint (dh 4)) (diag_disjoint d50) with h | h | h
    · exact elim 0 h
    · exact elim 1 h
    · exact elim 2 h
  obtain ⟨d, hno⟩ := helim
  let A := diag e (d+1)
  let B := diag e (d+2)
  have hAB (t : ℝ) (ht : t ∈ G) : (L t = A ∧ L (t+α) = B) ∨ (L t = B ∧ L (t+α) = A) := by
    obtain ⟨i, hi⟩ := hcode ht
    obtain ⟨j, hj⟩ := hcode ((hshift _).mpr ht)
    have hd := hdis ht
    rw [hi,hj] at hd
    have h1 := hno t; have h2 := hno (t+α)
    rw [hi, mem_diag] at h1; rw [hj, mem_diag] at h2
    rcases remain _ _ _ (diag_disjoint hd) h1 h2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hi,hj⟩
    · exact Or.inr ⟨hi,hj⟩
  have pt {t : ℝ} {S : Set Digit} (ht : t ∈ G) (hS : L t = S) : t ∈ PairTrace M o S := by
    exact (hreg t ht).1.mono fun _ hs ↦ hs.trans hS
  have hBoth : (PairTrace M o A).Nonempty ∧ (PairTrace M o B).Nonempty := by
    obtain ⟨t, ht⟩ := hD.nonempty
    rcases hAB t ht with ⟨a,b⟩ | ⟨b,a⟩
    · exact ⟨⟨t,pt ht a⟩,⟨_,pt ((hshift t).mpr ht) b⟩⟩
    · exact ⟨⟨_,pt ((hshift t).mpr ht) a⟩,⟨t,pt ht b⟩⟩
  let X := closure (PairTrace M o A)
  let Y := (fun t : ℝ ↦ t+α) ⁻¹' X
  have hX : IsClosed X := isClosed_closure
  have hY : IsClosed Y := hX.preimage (continuous_id.add_const _)
  have hgap (t : ℝ) (ht : t ∈ X) : t ∉ Y :=
    closure_pairTrace_sixty (diag_compl (e := e) (spare d)) hBoth.2 t ht
  have hall : ∀ t : ℝ, t ∈ X ∪ Y := by
    apply fun t ↦ (closure_minimal (s := G) ?_ (hX.union hY)) (hD t)
    intro t ht
    rcases hAB t ht with ⟨a,_⟩ | ⟨_,a⟩
    · exact Or.inl (subset_closure (pt ht a))
    · exact Or.inr (subset_closure (pt ((hshift t).mpr ht) a))
  have heq : X = Yᶜ := Set.ext fun t ↦ ⟨hgap t, fun hy ↦ (hall t).resolve_right hy⟩
  have hxAll : X = univ := (show IsClopen X from ⟨hX, heq ▸ hY.isOpen_compl⟩).eq_univ hBoth.1.closure
  exact hgap 0 (hxAll ▸ mem_univ _) (show 0+α ∈ X from hxAll ▸ mem_univ _)

/-- No copy, induced or not, of the pentagon can occur in a link. -/
theorem free (M : OpenModel) (o : ℂ) : (cycleGraph 5).Free (linkGraph M o) := by
  rintro ⟨f⟩
  let e : Digit ≃ Digit := Equiv.ofBijective f ⟨f.injective, Finite.surjective_of_injective f.injective⟩
  apply no_link_pentagon M o e
  intro i
  apply f.toHom.map_adj
  exact (show ∀ i : Digit, (cycleGraph 5).Adj i (i+1) by decide) i

end HNCat.NoC5
