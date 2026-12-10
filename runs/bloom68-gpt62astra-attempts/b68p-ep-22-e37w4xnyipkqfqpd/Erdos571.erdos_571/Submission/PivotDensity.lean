import Submission.PathCount
/-! Dependent choice of a whole tuple with many common partners, and removal
of low-degree vertices in the simple last-edge incidence relation. -/
namespace E571.Route
open Finset Function
noncomputable section
variable {α β : Type}

def above (R : α → β → Prop) (Y : Finset β) (x : α) : Finset β := by classical exact Y.filter (R x)
def below (R : α → β → Prop) (X : Finset α) (y : β) : Finset α := by classical exact X.filter (R · y)
@[simp] lemma mem_above {R : α → β → Prop} {Y : Finset β} {x y} : y ∈ above R Y x ↔ y ∈ Y ∧ R x y := by classical simp [above]
@[simp] lemma mem_below {R : α → β → Prop} {X : Finset α} {x y} : x ∈ below R X y ↔ x ∈ X ∧ R x y := by classical simp [below]

def inc (R : α → β → Prop) (X : Finset α) (Y : Finset β) := ∑ y ∈ Y, (below R X y).card
lemma inc_left (R : α → β → Prop) (X : Finset α) (Y : Finset β) :
    inc R X Y = ∑ x ∈ X, (above R Y x).card := by
  classical exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R).symm

lemma choose_tuple (R : α → β → Prop) {X : Finset α} {Y : Finset β} {d K C : ℕ}
    (hX : X.card ≤ K*d) (hY : Y.Nonempty) (hdg : ∀ y ∈ Y, d ≤ C*(below R X y).card)
    (h : ℕ) (hd : 2*C*h < d) : ∃ U ⊆ X, U.card = h ∧ ∃ S ⊆ Y, S.Nonempty ∧
      Y.card ≤ (2*C*K)^h * S.card ∧ ∀ x ∈ U, ∀ y ∈ S, R x y := by
  classical
  induction h with
  | zero => exact ⟨∅,by simp,by simp,Y,Subset.rfl,hY,by simp,by simp⟩
  | succ h ih =>
    obtain ⟨U,hU,hu,V,hV,hv,hsize,hrel⟩ := ih (by rw [Nat.mul_succ] at hd; omega)
    let B := X \ U
    have hvd (y) (hy : y ∈ V) : d ≤ (2*C)*(below R B y).card := by
      have h1 := hdg y (hV hy)
      have h2 := card_le_card_sdiff_add_card (s := below R X y) (t := U)
      have he : below R X y \ U = below R B y := by ext z; simp [B]; tauto
      rw [he,hu] at h2
      have h3 := Nat.mul_le_mul_left C h2
      rw [Nat.mul_add] at h3; rw [Nat.mul_succ] at hd
      nlinarith only [h1,h3,hd]
    obtain ⟨y,hy⟩ := hv
    have hB : B.Nonempty := by
      have hh := hvd y hy
      have : 0 < (below R B y).card := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hh; omega
      obtain ⟨z,hz⟩ := card_pos.mp this; exact ⟨z,(mem_below.mp hz).1⟩
    obtain ⟨x,hx,hmax⟩ := B.exists_max_image (fun x => (above R V x).card) hB
    let T := above R V x
    have hcnt : V.card * d ≤ (2*C*K*T.card) * d := by
      calc V.card * d = ∑ _ ∈ V, d := by simp
           _ ≤ ∑ y ∈ V, (2*C)*(below R B y).card := sum_le_sum hvd
           _ = 2*C*inc R B V := by rw [inc,mul_sum]
           _ ≤ 2*C*(B.card*T.card) := by rw [inc_left]; gcongr; simpa using sum_le_sum hmax
           _ ≤ 2*C*((K*d)*T.card) := by gcongr; exact (card_le_card sdiff_subset).trans hX
           _ = _ := by ring
    have hcnt' := Nat.le_of_mul_le_mul_right hcnt (show 0 < d by omega)
    have ht : T.Nonempty := card_pos.mp (by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hcnt'; have := card_pos.mpr (show V.Nonempty from ⟨y,hy⟩); omega)
    obtain ⟨hxX,hxU⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,insert_subset hxX hU,by simp [hxU,hu],T,fun z hz => hV (mem_above.mp hz).1,ht,?_,?_⟩
    · calc Y.card ≤ (2*C*K)^h * V.card := hsize
           _ ≤ _ := (Nat.mul_le_mul_left _ hcnt').trans_eq (by ring)
    · intro z hz y hy; rcases mem_insert.mp hz with rfl|hz
      · exact (mem_above.mp hy).2
      · exact hrel z hz y (mem_above.mp hy).1

/-- Integer constants, independent of the current matching threshold. -/
def tupleC (Z K t : ℕ) := 2*Z*K^t+1
def tupleB (Z K t h : ℕ) := (2*Z*K) * (2*tupleC Z K t*K)^h

theorem dense_tuple (R : α → β → Prop) (X : Finset α) (Y : Finset β) (d K Z t h : ℕ)
    (hX : X.card ≤ K*d) (hY : Y.card ≤ (K*d)^t) (hE : d^(t+1) ≤ Z*inc R X Y)
    (hd : 2*tupleC Z K t*h < d) :
    ∃ U ⊆ X, U.card = h ∧ ∃ S ⊆ Y, S.Nonempty ∧ d^t ≤ tupleB Z K t h * S.card ∧
      ∀ x ∈ U, ∀ y ∈ S, R x y := by
  classical
  let C := tupleC Z K t
  let A := Y.filter fun y => d ≤ C*(below R X y).card
  let B := Y \ A
  have hAB : inc R X Y = inc R X A + inc R X B := by
    rw [inc,inc,inc,add_comm,sum_sdiff (filter_subset ..)]
  have hp : 0 < d := by omega
  have hb : C*inc R X B ≤ K^t*d^(t+1) := by
    calc C*inc R X B = ∑ y ∈ B, C*(below R X y).card := by rw [inc,mul_sum]
         _ ≤ ∑ _ ∈ B, d := by
           apply sum_le_sum; intro y hy
           obtain ⟨hyY,hyA⟩ := mem_sdiff.mp hy
           have := not_le.mp (fun hh => hyA (mem_filter.mpr ⟨hyY,hh⟩)); omega
         _ ≤ (K*d)^t*d := by simp only [sum_const,nsmul_eq_mul]; gcongr; exact (card_le_card sdiff_subset).trans hY
         _ = _ := by rw [mul_pow,pow_succ]; ring
  have hhalf : 2*Z*inc R X B ≤ d^(t+1) := by
    apply Nat.le_of_mul_le_mul_left (c := K^t+1) _ (by omega)
    -- Use C = 2 Z K^t + 1 directly; the case K=0 is harmless via positivity of inc.
    by_cases hk : K^t = 0
    · rw [hk,zero_mul] at hb; simp [C,tupleC,hk] at hb; simp [hb,hk]
    · have hh : 2*Z*inc R X B ≤ d^(t+1) := by
        apply Nat.le_of_mul_le_mul_left (c := K^t) _ (Nat.pos_of_ne_zero hk)
        calc K^t*(2*Z*inc R X B) ≤ C*inc R X B := by dsimp [C,tupleC]; nlinarith
             _ ≤ _ := hb
      exact Nat.mul_le_mul_left _ hh
  have hgood : d^(t+1) ≤ 2*Z*inc R X A := by rw [hAB,Nat.mul_add] at hE; nlinarith only [hE,hhalf]
  have ha : inc R X A ≤ A.card * X.card := by
    unfold inc; apply (sum_le_sum fun y (_ : y ∈ A) => card_le_card (show below R X y ⊆ X from fun _ hz => (mem_below.mp hz).1)).trans_eq; simp
  have hsize : d^t ≤ 2*Z*K*A.card := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc d^t*d = d^(t+1) := (pow_succ ..).symm
         _ ≤ _ := hgood
         _ ≤ 2*Z*(A.card*(K*d)) := by gcongr; exact ha.trans (Nat.mul_le_mul_left _ hX)
         _ = _ := by ring
  have hA : A.Nonempty := card_pos.mp (by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hsize; have := pow_pos hp t; omega)
  obtain ⟨U,hU,hu,S,hS,hs,hcnt,hr⟩ := choose_tuple R hX hA (fun _ hy => (mem_filter.mp hy).2) h hd
  exact ⟨U,hU,hu,S,fun _ hz => (mem_filter.mp (hS hz)).1,hs,hsize.trans ((Nat.mul_le_mul_left _ hcnt).trans_eq (by dsimp [tupleB,C]; ring)),hr⟩

/-- Peel either side. Only simple last-edge incidences enter `inc`. -/
theorem peel (R : α → β → Prop) (X : Finset α) (Y : Finset β) (M : ℕ)
    (he : M*(X.card+Y.card) < inc R X Y) :
    ∃ B ⊆ X, ∃ S ⊆ Y, B.Nonempty ∧ S.Nonempty ∧
      (∀ x ∈ B, M ≤ (above R S x).card) ∧ ∀ y ∈ S, M ≤ (below R B y).card := by
  classical
  induction hn : X.card + Y.card using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    by_cases hX : ∀ x ∈ X, M ≤ (above R Y x).card
    · by_cases hY : ∀ y ∈ Y, M ≤ (below R X y).card
      · refine ⟨X,Subset.rfl,Y,Subset.rfl,?_,?_,hX,hY⟩
        · by_contra! h; simp [h,inc_left] at he
        · by_contra! h; simp [h,inc] at he
      · push Not at hY; obtain ⟨y,hy,hdeg⟩ := hY
        have hy' := card_erase_add_one hy
        have hcnt : inc R X (Y.erase y) + (below R X y).card = inc R X Y := sum_erase_add _ _ hy
        obtain ⟨B,hB,S,hS,H⟩ := ih _ (show X.card+(Y.erase y).card < n by omega) X (Y.erase y) (by nlinarith) rfl
        exact ⟨B,hB,S,hS.trans (erase_subset ..),H⟩
    · push Not at hX; obtain ⟨x,hx,hdeg⟩ := hX
      have hx' := card_erase_add_one hx
      have hcnt : inc R (X.erase x) Y + (above R Y x).card = inc R X Y := by
        rw [inc_left,inc_left]; exact sum_erase_add _ _ hx
      obtain ⟨B,hB,S,hS,H⟩ := ih _ (show (X.erase x).card+Y.card < n by omega) (X.erase x) Y (by nlinarith) rfl
      exact ⟨B,hB.trans (erase_subset ..),S,hS,H⟩

end
end E571.Route
