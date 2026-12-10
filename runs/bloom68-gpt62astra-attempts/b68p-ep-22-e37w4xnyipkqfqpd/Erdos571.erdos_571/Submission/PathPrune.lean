import Submission.PivotMass
import Submission.PathStart
/-! Process segment lengths in increasing order. At each location, either at
least half the mass remains after capping or the heavy segments force a route.
All chosen constants are independent of the finite host. -/
namespace E571.Route
open Function Finset SimpleGraph E571.Route.Seq
noncomputable section
variable {W : Type} {l : ℕ}

def Layered (G : SimpleGraph W) (χ : W → Fin (l+1)) (P : Finset (Seq W l)) :=
  ∀ p ∈ P, Walk G p ∧ ∀ i, χ (p i) = i
lemma Layered.inj {G : SimpleGraph W} {χ : W → Fin (l+1)} {P : Finset (Seq W l)} (h : Layered G χ P)
    {p : Seq W l} (hp : p ∈ P) : Injective p := fun i j hij => ((h p hp).2 i).symm.trans ((congrArg χ hij).trans ((h p hp).2 j))
lemma Layered.get_color {G : SimpleGraph W} {χ : W → Fin (l+1)} {P : Finset (Seq W l)} (h : Layered G χ P)
    {p : Seq W l} (hp : p ∈ P) {i : ℕ} (hi : i ≤ l) : (χ (get p i)).val = i := by
  simpa [Seq.get, Nat.min_eq_left hi] using congrArg Fin.val ((h p hp).2 ⟨i,by omega⟩)

def Certified (H : Shape) (m K : ℕ) (C : ℕ → ℕ → Prop) :=
  ∃ D Z A : ℕ, ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
    D < d → (∀ w, d ≤ G.degree w ∧ G.degree w ≤ K*d) → ¬Routed H m G →
    ∃ (χ : W → Fin (m+4)) (P : Finset (Seq W (m+3))), Layered G χ P ∧
      Fintype.card W*d^(m+3) ≤ Z*P.card ∧ ∀ a j, C a j → a+j ≤ m+3 → Cap P a j A

lemma Certified.weaken {H : Shape} {m K : ℕ} {C B : ℕ → ℕ → Prop} (h : Certified H m K C)
    (hCB : ∀ a j, B a j → a+j ≤ m+3 → C a j) : Certified H m K B := by
  obtain ⟨D,Z,A,h⟩ := h; refine ⟨D,Z,A,?_⟩; intro W _ _ G _ d hd hg hf
  obtain ⟨χ,P,hP,hM,hc⟩ := h W G d hd hg hf
  exact ⟨χ,P,hP,hM,fun a j hb ha => hc a j (hCB a j hb ha) ha⟩

lemma cert_start (H : Shape) (m K : ℕ) : Certified H m K (fun _ j => j ≤ 1) := by
  let l := m+3
  refine ⟨2*l,2^l*(l+1)^(l+1),1,?_⟩; intro W _ _ G _ d hd hg _
  obtain ⟨χ,P,hsub,hCol,hsize⟩ := colored_paths l (simplePaths G l) (fun _ hp => (mem_simple.mp hp).2)
  refine ⟨χ,P,fun p hp => ⟨(mem_simple.mp (hsub hp)).1,hCol p hp⟩,?_,fun a j hj _ => short_cap _ a j hj⟩
  calc Fintype.card W*d^l ≤ Fintype.card W*(2*(d-l))^l := by gcongr; omega
       _ = 2^l*(Fintype.card W*(d-l)^l) := by rw [mul_pow]; ring
       _ ≤ 2^l*((l+1)^(l+1)*P.card) := Nat.mul_le_mul_left _ ((count_simple G d (fun w => (hg w).1) l).trans hsize)
       _ = _ := by ring

lemma cert_add (H : Shape) (m K a b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) (C : ℕ → ℕ → Prop)
    (hshort : ∀ u i, i ≤ b → C u i) (h : Certified H m K C) :
    Certified H m K (fun u i => C u i ∨ u = a ∧ i = b+1) := by
  classical
  by_cases ha : a+(b+1) ≤ m+3
  swap
  · apply h.weaken; rintro u i (hh|⟨rfl,rfl⟩) hu
    · exact hh
    · contradiction
  obtain ⟨D,Z,A,h⟩ := h
  let l := m+3
  let j := b+1
  let Z' := 2*Z*K^(l-j)
  let L := pivotL H m K Z' A b
  let T := (j+1)*L*(A*A)
  refine ⟨max D (pivotD H K Z' A b),2*Z,max A T,?_⟩
  intro W _ _ G _ d hd hg hfree
  obtain ⟨χ,P,hP,hM,hcap⟩ := h W G d ((le_max_left ..).trans_lt hd) hg hfree
  let rich (z : W × W) := T < (fiber (traces P a j) endpoints z).card
  let P₁ := P.filter (fun p => ¬ rich (endpoints (cut a j p)))
  let P₂ := P.filter (fun p => rich (endpoints (cut a j p)))
  have h₁ : P₁ ⊆ P := filter_subset ..
  have h₂ : P₂ ⊆ P := filter_subset ..
  have hmass : Fintype.card W*d^l ≤ 2*Z*P₁.card := by
    by_contra! hsmall
    let Q := traces P₂ a j
    have hcnt : P₂.card ≤ Q.card*(K*d)^(l-j) := by
      apply bound_by _ _ (cut a j) _ (fun p hp => trace_mem hp a j)
      intro q hq; exact extensions G (fun w => (hg w).2) ha _ (fun p hp => (hP p (h₂ (mem_fiber.mp hp).1)).1) q (fun _ hp => (mem_fiber.mp hp).2)
    have hsplit : P₂.card+P₁.card = P.card := card_filter_add_card_filter_not ..
    have hmass' : Fintype.card W*d^l ≤ 2*Z*P₂.card := by
      change Fintype.card W*d^l ≤ Z*P.card at hM
      rw [← hsplit,mul_add] at hM; nlinarith only [hM,hsmall]
    have hd' : 0 < d := by omega
    have hjl : j+(l-j) = l := by dsimp [l,j]; omega
    have hm : Fintype.card W*d^j ≤ Z'*Q.card := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hd' (l-j))
      calc Fintype.card W*d^j*d^(l-j) = Fintype.card W*d^l := by rw [mul_assoc,← pow_add,hjl]
           _ ≤ 2*Z*P₂.card := hmass'
           _ ≤ 2*Z*(Q.card*(K*d)^(l-j)) := Nat.mul_le_mul_left _ hcnt
           _ = _ := by dsimp [Z']; rw [mul_pow]; ring
    have heq : b+(m-b)=m := by omega
    apply hfree; rw [← heq]
    apply pivot_mass H b (m-b) K Z' A hb G d ((le_max_right ..).trans_lt hd) (fun w => (hg w).2) P a Q (traces_mono h₂ a j) _ (hcap _ _ (hshort _ _ le_rfl) (by omega)) _ hm
    · rintro p hp; obtain ⟨q,hq,rfl⟩ := mem_traces.mp hp; exact (hP q (h₂ hq)).1.cut ha
    · rintro p hp; obtain ⟨q,hq,rfl⟩ := mem_traces.mp hp; rw [heq]
      have hh := (mem_filter.mp hq).2
      exact rich_flexible G (fun p hp => ⟨(hP p hp).1,hP.inj hp⟩) ha (fun u i hui hi => hcap _ _ (hshort _ _ (by omega)) hui) hh
  refine ⟨χ,P₁,fun p hp => hP p (h₁ hp),hmass,?_⟩
  rintro u i (hci|⟨rfl,rfl⟩) hlen
  · exact (hcap u i hci hlen).mono h₁ (le_max_left ..)
  · intro z
    let B := fiber (traces P₁ u j) endpoints z
    by_cases he : B.Nonempty
    · obtain ⟨p,hp⟩ := he; obtain ⟨hp,hep⟩ := mem_fiber.mp hp; obtain ⟨q,hq,rfl⟩ := mem_traces.mp hp
      have hh := (mem_filter.mp hq).2; change ¬rich (endpoints (cut u j q)) at hh
      rw [hep] at hh; exact (card_le_card (fiber_mono (traces_mono h₁ u j) endpoints z)).trans ((le_of_not_gt hh).trans (le_max_right ..))
    · have he := not_nonempty_iff_eq_empty.mp he; change B.card ≤ _; simp [he]

lemma cert_length (H : Shape) (m K t : ℕ) (ht : t ≤ m+1) : Certified H m K (fun _ j => j ≤ t) := by
  induction t with
  | zero => exact (cert_start H m K).weaken (fun _ _ h _ => by omega)
  | succ b ih =>
    by_cases hb : b = 0
    · subst b; exact cert_start H m K
    have go (n : ℕ) : Certified H m K (fun u i => i ≤ b ∨ u < n ∧ i = b+1) := by
      induction n with
      | zero => exact (ih (by omega)).weaken (fun _ _ hh _ => by simpa using hh)
      | succ n hin =>
        apply (cert_add H m K n b (by omega) (by omega) _ (fun _ _ hi => Or.inl hi) hin).weaken
        rintro u i (h|⟨hu,rfl⟩) _
        · exact Or.inl (Or.inl h)
        · by_cases hh : u < n
          · exact Or.inl (Or.inr ⟨hh,rfl⟩)
          · exact Or.inr ⟨by omega,rfl⟩
    apply (go (m+4)).weaken; intro a j hj ha; by_cases hh : j ≤ b
    · exact Or.inl hh
    · exact Or.inr ⟨by omega,by omega⟩
end
end E571.Route
