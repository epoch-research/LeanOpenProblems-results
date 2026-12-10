import Submission.Proof.PacketStrataRank
import Submission.Proof.PacketStrataAnchor

/-! # Fixed-format dimension descent on physical sublists
The success chart and the terminal tests can have extra (unmeasured) witness
slots. All graph multiplicities here concern the measured STATES, not the
witness chart. The only domain-specific budget is for terminal tests. -/
namespace PacketStrata
set_option maxHeartbeats 1300000
noncomputable section
open Finset
open scoped Classical
variable {v b : Type} {F L : Profile v} {B : ℕ}

structure World (F : Profile v) (B : ℕ) where
  I : Type
  rows : Finset I
  w : I → v → ℝ
  n : ℕ
  size : ∀ a, (rows.image fun i ↦ state F (w i) a).card ≤ n
  pair : ∀ a t, a ≠ t → ∀ x y, (rows.filter fun i ↦ state F (w i) a=x ∧ state F (w i) t=y).card ≤ B

/-- An application's countable language of terminal certificates. `Good`
may retain physical distinct-site and slot-list information about the pool. -/
structure Terminals (F : Profile v) (B : ℕ) (Good : World F B → Prop) where
  Tag : Type → Type
  countable : ∀ b [Fintype b], Countable (Tag b)
  hit : ∀ {b}, Tag b → (b → ℝ) → (v → ℝ) → Prop
  regular : ∀ {b} (c : Tag b), Regular (fun z : b ⊕ v → ℝ ↦ hit c (z ∘ Sum.inl) (z ∘ Sum.inr))
  bound : ∀ {b} (c : Tag b), ∃ C : ℕ, ∀ (G : World F B), Good G → 0 < G.n → ∀ p S,
    S ⊆ G.rows → (∀ i ∈ S, hit c p (G.w i)) → (S.card:ℝ) ≤ C*mass 0 G.n

abbrev Terminals.Budget {Good : World F B → Prop} (_ : Terminals F B Good) (D : ℕ)
    (H : (b ⊕ v → ℝ) → Prop) (C : ℕ) := ∀ G : World F B, Good G → 0 < G.n → ∀ p S,
    S ⊆ G.rows → (∀ i ∈ S, H (Sum.elim p (G.w i))) → (S.card:ℝ) ≤ C*mass D G.n

private theorem mono_dim {d D n : ℕ} (hd : d ≤ D) (hn : 0 < n) : mass d n ≤ mass D n := by
  induction hd with | refl => rfl | step _ ih => exact ih.trans (mass_mono hn)

variable [Fintype v] {Good : World F B → Prop} (T : Terminals F B Good)

/-- `P` is the original continuum success condition. The generic assertion
is tested over arbitrary finite parameter lists, on ONE lifted row. It is
never required on rows in the finite graph. -/
theorem descend {P : IntermediateField ℚ ℝ → (v → ℝ) → Prop}
    (extend : ∀ {A B : IntermediateField ℚ ℝ}, A ≤ B → ∀ w, P A w → P B w)
    (gen : ∀ {b : Type} [Fintype b] (p : b → ℝ) w, P (Base p) w → IndependentStates F p w → ∃ c : T.Tag b, T.hit c p w)
    (D : ℕ) : ∀ {b : Type} [Fintype b] (L : Profile v) (H : (b ⊕ v → ℝ) → Prop),
    dim L ≤ D → (∀ a, L a ⊆ F a) → Regular H →
    (∀ p w, H (Sum.elim p w) → P (Base p) w ∧ Spans F L p w) → ∃ C : ℕ, T.Budget D H C := by
  classical
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro b _ L H hd incl reg semantics
    let := T.countable b
    let K := T.Tag b ⊕ Cut b F L
    let Q (j : K) := Sum.elim (fun c (z : b ⊕ v → ℝ) ↦ T.hit c (z ∘ Sum.inl) (z ∘ Sum.inr))
      (fun k (z : b ⊕ v → ℝ) ↦ k.fires (z ∘ Sum.inl) (z ∘ Sum.inr)) j
    have rq (j : K) : Regular (Q j) := by cases j with | inl c => exact T.regular c | inr k => exact k.fires_regular
    obtain ⟨M,hm⟩ := finite_menu reg rq (fun z hz ↦ by
      let p := z ∘ Sum.inl; let w := z ∘ Sum.inr
      have ez : Sum.elim p w = z := by funext j; cases j <;> rfl
      obtain ⟨ok,span⟩ := semantics p w (ez ▸ hz)
      rcases free_or_cut incl p w with free|⟨k,hk⟩
      · obtain ⟨c,hc⟩ := gen p w ok ⟨L,incl,span,free⟩; exact ⟨.inl c,hc⟩
      · exact ⟨.inr k,hk⟩)
    have price (j : K) : ∃ C : ℕ, T.Budget D (fun z ↦ H z ∧ Q j z) C := by
      cases j with
      | inl c =>
        obtain ⟨C,hC⟩ := T.bound c
        refine ⟨C,fun G g hn p S sub h ↦ (hC G g hn p S sub (fun i hi ↦ (h i hi).2)).trans ?_⟩
        exact mul_le_mul_of_nonneg_left (mono_dim (Nat.zero_le _) hn) (Nat.cast_nonneg C)
      | inr k =>
        let b' := b ⊕ ↥(F k.src)
        let forget : b ⊕ v → b' ⊕ v := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
        let H' (z : b' ⊕ v → ℝ) := H (z ∘ forget) ∧ k.holds (z ∘ Sum.inl) (z ∘ Sum.inr)
        have lower := k.smaller.trans_le hd
        obtain ⟨C,hC⟩ := ih _ lower k.next H' le_rfl (fun a ↦ (k.le a).trans (incl a))
          ((reg.pull (fun j ↦ Read.var (forget j))).and k.holds_regular) (fun p w h ↦ by
            have eq : Sum.elim p w ∘ forget = Sum.elim (p ∘ Sum.inl) w := by funext j; cases j <;> rfl
            obtain ⟨ok,span⟩ := semantics _ _ (eq ▸ h.1)
            have le : Base (p ∘ Sum.inl) ≤ Base p := IntermediateField.adjoin_le_iff.mpr (fun _ ⟨i,hi⟩ ↦ hi ▸ base_coord p (.inl i))
            exact ⟨extend le w ok,k.span_next p w span h.2⟩)
        refine ⟨B*C+1,?_⟩; intro G g hn p S sub h
        rcases S.eq_empty_or_nonempty with he|hs
        · subst S; simp only [card_empty,Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        let x a i := state F (G.w i) a
        have size (a) : (S.image (x a)).card ≤ G.n := (card_le_card (image_mono _ sub)).trans (G.size a)
        have pairs (u : F k.src → ℝ) (v' : F k.dst → ℝ) :
            (S.filter fun i ↦ x k.src i=u ∧ x k.dst i=v').card ≤ B := by
          apply (card_le_card (t := G.rows.filter fun i ↦ state F (G.w i) k.src=u ∧ state F (G.w i) k.dst=v') ?_).trans (G.pair k.src k.dst k.different u v')
          intro i hi; exact mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
        obtain ⟨a,_,S',sub',count,neighbor⟩ := actual_anchor S hs (x k.src) (x k.dst) (size k.src) (size k.dst) pairs
        let p' := Sum.elim p (x k.src a)
        have h' : (S'.card:ℝ) ≤ C*mass (dim k.next) G.n := by
          apply hC G g hn p' S' (sub'.trans sub); intro i hi
          have re : Sum.elim p' (G.w i) ∘ forget = Sum.elim p (G.w i) := by funext j; cases j <;> rfl
          refine ⟨re ▸ (h i (sub' hi)).1,?_⟩
          obtain ⟨e,he,src,dst⟩ := neighbor i hi
          have hit : k.holds (Sum.elim p (x k.src e)) (G.w e) := (h e he).2
          rw [src] at hit
          have same (j : v) (hj : j ∈ F k.dst) : G.w e j = G.w i j := congrFun dst ⟨j,hj⟩
          change k.test.Hit (Sum.elim p' (fun j ↦ G.w i j.val)) (fun _ ↦ G.w i k.slot.val)
          have ef : (fun j : (L k.dst).erase k.slot.val ↦ G.w i j.val) = (fun j ↦ G.w e j.val) :=
            funext fun j ↦ (same _ (incl _ (mem_of_mem_erase j.2))).symm
          rw [ef,← same _ (incl _ k.slot.property)]; exact hit
        exact (anchor_power hn count h').trans (mul_le_mul_of_nonneg_left (mono_dim lower hn) (Nat.cast_nonneg _))
    choose C hC using price
    refine ⟨∑ j ∈ M, C j,?_⟩; intro G g hn p S sub h
    let A j := S.filter fun i ↦ Q j (Sum.elim p (G.w i))
    have cov : S ⊆ M.biUnion A := by
      intro i hi; obtain ⟨j,hj,ok⟩ := hm _ (h i hi); exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,ok⟩⟩
    have total : (S.card:ℝ) ≤ ∑ j ∈ M, ((A j).card:ℝ) := by exact_mod_cast (card_le_card cov).trans card_biUnion_le
    push_cast; rw [sum_mul]; exact total.trans (sum_le_sum fun j _ ↦ hC j G g hn p (A j) ((filter_subset ..).trans sub)
      (fun i hi ↦ ⟨h i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩))

end
end PacketStrata
