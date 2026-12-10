import Submission.RouteCounting
import Submission.RouteSplit
import Submission.LightArithmetic

/-! # Heavy-path screening implies plentiful paths with uniformly light short segments -/

open Finset Fintype SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos571.Routes

/-- The only implication needed of the heavy-path embedding argument. -/
def HeavySparse {A : Type*} (H : SimpleGraph A) (k : ℕ) : Prop :=
  ∀ j, ∀ hj : 2 ≤ j, j ≤ k → ∀ C B : ℕ, ∃ M D₀ : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (Δ : ℕ) (P : Finset (Route (Fin n) j)),
    D₀ ≤ Δ → 0 < n → (∀ v, G.degree v ≤ Δ) → H.Free G →
    (∀ p ∈ P, Valid G p) →
    (∀ x w y, (P.filter fun p ↦ first p = x ∧ p ⟨1,by omega⟩ = w ∧ last p = y).card ≤ B) →
    (∀ p ∈ P, Avoids (j := j) G M (first p) (last p)) → C * P.card ≤ n * Δ ^ j

private lemma seg_seg {V : Type*} {L : ℕ} (p : Route V L) (o l : ℕ) (h : o+l≤L)
    (o' l' : ℕ) (h' : o'+l' ≤ l) :
    seg (seg p o l h) o' l' h' = seg p (o+o') l' (by omega) := by
  funext i; apply congrArg p; apply Fin.ext; exact (Nat.add_assoc ..).symm

private lemma light_seg {V : Type*} {L k : ℕ} {F : ∀ i, Finset (Route V i)} {p : Route V L}
    (hp : Light F k p) {o l : ℕ} (h : o+l≤L) : Light F k (seg p o l h) := by
  intro i hi hik o' ho'; rw [seg_seg]; exact hp i hi hik _ _

private lemma bounded_one {V : Type*} (P : Finset (Route V 1)) : Bounded P 1 := by
  intro x y
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨_,h₁,h₂⟩ := (mem_fiber ..).mp hp
  obtain ⟨_,h₃,h₄⟩ := (mem_fiber ..).mp hq
  funext i; fin_cases i
  · exact h₁.trans h₃.symm
  · exact h₂.trans h₄.symm

private lemma trim_bounded {V : Type*} {j : ℕ} (P : Finset (Route V j)) (B : ℕ) :
    Bounded (P.filter fun p ↦ (fiber P (first p) (last p)).card ≤ B) B := by
  intro x y
  by_cases hxy : (fiber P x y).card ≤ B
  · exact (card_le_card (fun p hp ↦ (mem_fiber ..).mpr ⟨(mem_filter.mp ((mem_fiber ..).mp hp).1).1,
          ((mem_fiber ..).mp hp).2⟩)).trans hxy
  · suffices hc : fiber (P.filter fun p ↦ (fiber P (first p) (last p)).card ≤ B) x y = ∅ by simp [hc]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hx,hy⟩ := (mem_fiber ..).mp hp
    exact hxy (by simpa only [hx,hy] using (mem_filter.mp hp).2)

private lemma loss_le {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ)
    (hd : ∀ v, G.degree v ≤ Δ) {L j : ℕ} (P : Finset (Route V L))
    (hP : P ⊆ valids G L) (Q : Finset (Route V j)) :
    (P.filter (fun p ↦ ∃ o : ℕ, ∃ h : o+j≤L, seg p o j h ∈ Q)).card ≤
    (L+1)*Q.card*Δ^(L-j) := by
  let ext (o : ℕ) (q : Route V j) := (valids G L).filter fun p ↦ ∃ h : o+j≤L, seg p o j h = q
  have leD (o : ℕ) (q : Route V j) : (ext o q).card ≤ Δ ^ (L - j) := by
    by_cases h : o+j≤L
    · simpa only [ext, exists_prop_of_true h] using extensions_le G Δ hd h q
    · simp [ext,h]
  have hcover : P.filter (fun p ↦ ∃ o : ℕ, ∃ h : o+j≤L, seg p o j h ∈ Q) ⊆ ((range (L+1)) ×ˢ Q).biUnion (fun z ↦ ext z.1 z.2) := by
    intro p hp; obtain ⟨hp,o,h,hq⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨(o,seg p o j h),mem_product.mpr ⟨mem_range.mpr (by omega),hq⟩,
        mem_filter.mpr ⟨hP hp,⟨h,rfl⟩⟩⟩
  exact (card_le_card hcover).trans (by
    simpa only [card_product,card_range] using
      (card_biUnion_le_card_mul ((range (L+1)) ×ˢ Q) (fun z ↦ ext z.1 z.2) (Δ^(L-j)) (fun _ _ ↦ leD ..)))

private def putLevel {V : Type*} (F : ∀ i, Finset (Route V i)) (j : ℕ) (T : Finset (Route V j))
    (i : ℕ) : Finset (Route V i) := if h : j=i then h ▸ T else F i

@[simp] private lemma put_same {V : Type*} (F : ∀ i, Finset (Route V i)) (j : ℕ) (T : Finset (Route V j)) :
    putLevel F j T j = T := by simp [putLevel]

private lemma put_old {V : Type*} {j i : ℕ} (h : i < j) (F : ∀ i, Finset (Route V i)) (T : Finset (Route V j)) :
    putLevel F j T i = F i := by simp [putLevel,ne_of_gt h]

/-- Inductively trim paths with heavy endpoint pairs at each possible shorter length. The
loss term is uniform, as measured against the host's maximum degree. -/
private theorem stages {A : Type*} {H : SimpleGraph A} {k : ℕ} (hs : HeavySparse H k)
    (C L : ℕ) (hk : k ≤ L) (j : ℕ) (hj : j ≤ k) :
    ∃ B D : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (Δ : ℕ),
    D ≤ Δ → 0 < n → (∀ v, G.degree v ≤ Δ) → H.Free G →
    ∃ (F : (i : ℕ) → Finset (Route (Fin n) i)) (P : Finset (Route (Fin n) L)),
      (∀ i, 1 ≤ i → i ≤ j → Bounded (F i) B) ∧ (∀ p ∈ P, Valid G p ∧ Light F j p) ∧
      C * (valids G L).card ≤ C * P.card + j*(L+1)*n*Δ^L := by
  induction j with
  | zero =>
    use 1, 0
    intro n G Δ _ _ _ _
    exact ⟨valids G, valids G L, fun _ h₁ h₂ ↦ by omega,
      fun _ hp ↦ ⟨mem_valids.mp hp, fun _ h₁ h₂ ↦ by omega⟩, by simp⟩
  | succ j ih =>
    by_cases hj₀ : j = 0
    · subst j
      use 1, 0
      intro n G Δ _ _ _ _
      refine ⟨valids G, valids G L, ?_, ?_, Nat.le_add_right ..⟩
      · intro i hi hi'; have : i = 1 := by omega
        subst i; exact bounded_one _
      · intro p hp; refine ⟨mem_valids.mp hp, ?_⟩
        intro i _ _ o h; exact mem_valids.mpr (valid_seg (mem_valids.mp hp) ..)
    obtain ⟨B, D, hstage⟩ := ih (by omega)
    have hj₂ : 2 ≤ j+1 := by omega
    obtain ⟨M, D₀, hscreen⟩ := hs (j+1) hj₂ hj C B
    let T₀ := M * (j+1+1) * B^2
    refine ⟨max B T₀, max D D₀, ?_⟩
    intro n G Δ hΔ hn hdeg hfree
    obtain ⟨F, P, hF, hP, hc⟩ := hstage n G Δ ((le_max_left ..).trans hΔ) hn hdeg hfree
    let Adm := (valids G (j+1)).filter (Light F j)
    let T := Adm.filter fun q ↦ (fiber Adm (first q) (last q)).card ≤ T₀
    let Q := Adm \ T
    have hAdm (q) (hq : q ∈ Adm) : Valid G q ∧ Light F ((j+1)-1) q :=
      ⟨mem_valids.mp (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
    have hQ (q) (hq : q ∈ Q) := hAdm q (mem_sdiff.mp hq).1
    have hbQ := hscreen n G Δ Q ((le_max_right ..).trans hΔ) hn hdeg hfree (fun q hq ↦ (hQ q hq).1)
      (by
        intro x w y; convert! first_second_last_le hj₂ hQ hF x w y using 1
        congr 1; ext q; simp only [mem_filter]) (by
        intro q hq
        obtain ⟨hqa,hqb⟩ := mem_sdiff.mp hq
        exact avoids_of_large_fiber hj₂ hAdm hF (lt_of_not_ge (fun h ↦ hqb (mem_filter.mpr ⟨hqa,h⟩))))
    let hit (p : Route (Fin n) L) := ∃ o : ℕ, ∃ h : o+(j+1)≤L, seg p o (j+1) h ∈ Q
    let P' := P.filter (fun p ↦ ¬hit p)
    refine ⟨putLevel F (j+1) T, P', ?_, ?_, ?_⟩
    · intro i h₁ h₂
      rcases lt_or_eq_of_le h₂ with hi | rfl
      · rw [put_old hi]; exact fun x y ↦ (hF i h₁ (by omega) x y).trans (le_max_left ..)
      · rw [put_same]; exact fun x y ↦ (trim_bounded Adm T₀ x y).trans (le_max_right ..)
    · intro p hp
      obtain ⟨hpp, hhit⟩ := mem_filter.mp hp
      obtain ⟨hv,hl⟩ := hP p hpp
      refine ⟨hv, ?_⟩
      intro i h₁ h₂ o h
      rcases lt_or_eq_of_le h₂ with hi | rfl
      · rw [put_old hi]; exact hl i h₁ (by omega) o h
      · rw [put_same]; by_contra hno
        exact hhit ⟨o, h, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_valids.mpr (valid_seg hv ..), light_seg hl h⟩,hno⟩⟩
    · have hhit := loss_le G Δ hdeg P (fun p hp ↦ mem_valids.mpr (hP p hp).1) Q
      have hbj : j+1 ≤ L := hj.trans hk
      have hc' : C * (P.filter hit).card ≤ (L+1)*n*Δ^L := calc
        _ ≤ C * ((L+1)*Q.card*Δ^(L-(j+1))) := Nat.mul_le_mul_left C hhit
        _ = (L+1)*(C*Q.card)*Δ^(L-(j+1)) := by ac_rfl
        _ ≤ (L+1)*(n*Δ^(j+1))*Δ^(L-(j+1)) := by gcongr
        _ = (L+1)*n*(Δ^(j+1)*Δ^(L-(j+1))) := by ac_rfl
        _ = (L+1)*n*Δ^L := by rw [← pow_add, Nat.add_sub_of_le hbj]
      have hcut := card_filter_add_card_filter_not (s := P) hit
      calc
        C * (valids G L).card ≤ C * P.card + j*(L+1)*n*Δ^L := hc
        _ = C * P'.card + (C*(P.filter hit).card + j*(L+1)*n*Δ^L) := by
          rw [← hcut, Nat.mul_add]; dsimp only [P']; omega
        _ ≤ C * P'.card + ((L+1)*n*Δ^L + j*(L+1)*n*Δ^L) := by gcongr
        _ = C * P'.card + (j+1)*(L+1)*n*Δ^L := by ring

/-- With bounded degree ratio, failure of all the heavy-path embeddings guarantees a
uniform positive fraction of full-length paths light on all positive lengths up through `k`. -/
theorem many_light {A : Type*} {H : SimpleGraph A} {k : ℕ} (hs : HeavySparse H k) (K : ℕ) :
    ∃ B d₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (d : ℕ),
    d₀ ≤ d → 0 < n → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) → H.Free G →
    ∃ (F : (i : ℕ) → Finset (Route (Fin n) i)) (P : Finset (Route (Fin n) (k+2))),
      (∀ i, 1 ≤ i → i ≤ k → Bounded (F i) B) ∧ (∀ p ∈ P, Valid G p ∧ Light F k p) ∧
      n*d^(k+2) ≤ 2^(k+2+1)*P.card := by
  let L := k+2
  obtain ⟨B, D, h⟩ := stages hs (stagePenalty k L (K+1)) L (by dsimp [L]; omega) k le_rfl
  refine ⟨B, max D (2*L), ?_⟩
  intro n G d hd hn hmin hmax hfree
  have hd' : d ≤ (K+1)*d := by rw [Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨F, P, hF, hP, hc⟩ := h n G ((K+1)*d) (((le_max_left ..).trans hd).trans hd') hn
    (fun v ↦ (hmax v).trans (Nat.mul_le_mul_right d (Nat.le_succ K))) hfree
  exact ⟨F, P, hF, hP, path_many ((le_max_right ..).trans hd)
    (by simpa only [Fintype.card_fin] using valids_lower G d L hmin) hc⟩

end Erdos571.Routes
