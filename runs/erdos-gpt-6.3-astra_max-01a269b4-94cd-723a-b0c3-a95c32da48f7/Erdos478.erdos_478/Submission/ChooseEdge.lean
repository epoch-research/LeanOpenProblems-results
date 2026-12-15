import Submission.Joint
import Submission.FactorialPairs

/-!
# One chosen mate for each repeated edge

Use `(start,gap)` to describe a short edge. A mate has the same two labels,
but a smaller or equal gap. We use mode `0` for strictly smaller gaps and
mode `r>0` for tied gaps both equal to `r`.
-/
namespace Erdos478.EdgePair
open Finset
variable {s W B r p L N : ℕ} {E V : Finset Edge} {A : Finset ℕ}

def ends (p : ℕ) (e : Edge) := (value p e.1,value p (e.1+e.2))

def mode (r d h : ℕ) : Prop := if r = 0 then h < d else h = r ∧ d = r

def mate (p r : ℕ) (e f : Edge) : Prop := f ≠ e ∧ ends p f = ends p e ∧ mode r e.2 f.2

lemma select (he : ∀ e ∈ E, e.2 ∈ Ico 1 (B+1)) (ha : ∀ e ∈ E, ends p e ∈ A ×ˢ A)
    (hs : #A * #A + 2*B*L ≤ #E) (_hl : 0 < L) (hb : 0 < B) :
    ∃ r ≤ B, ∃ V : Finset Edge,
      (if r = 0 then B*L else L) ≤ #V ∧ ∀ e ∈ V, e ∈ E ∧ ∃ f ∈ E, mate p r e f := by
  classical
  let V := E.filter fun e => ∃ f ∈ E, mate p 0 e f
  let T := E.filter fun e => ∃ f ∈ E, mate p e.2 e f
  let U := E \ (V ∪ T)
  have hU : #U ≤ #A * #A := by
    have hu : ∀ e ∈ U, ∀ f ∈ E, f ≠ e → ends p f = ends p e → e.2 < f.2 := by
      intro e h f hf hne heq
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
      have hp := (mem_Ico.mp (he _ h₁)).1
      rcases lt_trichotomy f.2 e.2 with hd|hd|hd
      · exact False.elim (h₂ (mem_union.mpr (.inl
          (mem_filter.mpr ⟨h₁,f,hf,hne,heq,by simpa [mode] using hd⟩))))
      · exact False.elim (h₂ (mem_union.mpr (.inr
          (mem_filter.mpr ⟨h₁,f,hf,hne,heq,by simp [mode,show e.2 ≠ 0 by omega,hd]⟩))))
      · exact hd
    have hin : Set.InjOn (ends p) ↑U := by
      intro e he f hf h
      by_contra hn
      exact (hu _ he _ (mem_sdiff.mp hf).1 (Ne.symm hn) h.symm).not_ge
        (hu _ hf _ (mem_sdiff.mp he).1 hn h).le
    rw [← card_image_iff.mpr hin, ←card_product]
    apply card_le_card
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact ha _ (mem_sdiff.mp he).1
  by_cases h : B*L ≤ #V
  · exact ⟨0,by omega,V,by simpa using h,fun e he => mem_filter.mp he⟩
  have hT : B*L ≤ #T := by
    have h' : #E ≤ #U + (#V + #T) := calc
      _ ≤ #U + #(V ∪ T) := by unfold U;exact card_le_card_sdiff_add_card
      _ ≤ _ := Nat.add_le_add_left (card_union_le _ _) _
    rw [mul_assoc 2] at hs
    omega
  obtain ⟨r,hr,hv⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := T) (t := Ico 1 (B+1)) (f := Prod.snd) (n := L) (fun e h => he _ (mem_filter.mp h).1) (by simp;omega)
    (by simpa using hT)
  obtain ⟨hr₁,hr₂⟩ := mem_Ico.mp hr
  refine ⟨r,by omega,_,by simpa [show r ≠ 0 by omega] using hv,?_⟩
  intro e he
  obtain ⟨hh,hh'⟩ := mem_filter.mp he
  rw [← hh']
  exact mem_filter.mp hh

def cost (B r : ℕ) := if r = 0 then 1 else B^2

def err (B r : ℕ) := if r = 0 then B^6 else B^2

section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharP K p]

lemma apply_projection {α : Type*} (F : Shape.Family K α B N) [Fintype α]
    (hr : r ≤ B) (hm : ∀ t, mode r (F.a t).d (F.a t).h) (hB : B ≤ N)
    (hp : B < p) (hp₁ : B^4*N^2 ≤ p) (hp₂ : N*N ≤ p)
    {Q : K × K → Prop} (hQ : Cap Q W) (hq : ∀ t, Q (F.proj t)) :
    Fintype.card α ^ 2 ≤ W*(Fintype.card α * cost B r + 5*N^5*err B r) := by
  by_cases h : r = 0
  · simpa only [cost,err,if_pos h,mul_one] using
      F.strict hp hB hp₁ (fun t => by simpa [mode,h] using hm t) hQ hq
  · simpa only [cost,err,if_neg h] using
      F.tied hp hB hp₂ (Nat.pos_of_ne_zero h) hr (fun t => by simpa [mode,h] using hm t) hQ hq

def box (s W : ℕ) (A : Finset ℕ) (z : K × K) : Prop :=
  ∃ b : ℕ × ℕ, (b.1 ∈ Ico s (s+W) ∧ b.2 ∈ A) ∧ z = (↑b.1,(b.2:K)/fac K b.1)

omit [IsAlgClosed K] in
lemma cap_box (s W : ℕ) (A : Finset ℕ) : Cap (box (K := K) s W A) (W * #A) := by
  have h : Cap (fun t => t ∈ Ico s (s+W)) W := (Cap.mem _).mono (by simp)
  rw [← Nat.mul_one (W * #A)]
  exact Cap.witness (h.prod (Cap.mem A))
    (fun (z : K × K) b => z = (↑b.1, (b.2:K) / fac K b.1)) fun _ _ => Cap.unique
      fun _ _ h h' => h.trans h'.symm

/-- Apply the projection estimate with `N` choices at the left end and `L` at the right. -/
lemma bound (hp : p.Prime) (hW : s+W ≤ p) (hA : ∀ n ∈ Ico s (s+W), value p n ∈ A)
    (he : ∀ e ∈ E, (s+N ≤ e.1 ∧ e.1+N ≤ s+W) ∧ e.2 ∈ Ico 1 (B+1))
    (hV : ∀ e ∈ V, e ∈ E ∧ ∃ f ∈ E, mate p r e f) (hr : r ≤ B)
    (hB : B ≤ N) (hL : 4*B^2 < L) (hN : L+L ≤ N)
    (hp' : B < p) (hp₁ : B^4*N^2 ≤ p) (hp₂ : N*N ≤ p) :
    (#V*(N*L))^2 ≤ W*#A*(#V*(N*L)*cost B r + 5*N^5*err B r) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  choose f hf hm using fun e : V => (hV e e.prop).2
  let T := V × Fin N × Fin L
  let a := fun t : T => Shape.mk t.1.val.2 (f t.1).2 t.2.1.val (L+t.2.2.val)
  let x := fun t : T => (↑(t.1.val.1-t.2.1.val):K)
  let y := fun t : T => (↑(f t.1).1:K)
  have hu (e : V) := he e (hV e e.prop).1
  have hbase (t u : T) (hx : x t = x u) (hd : (a t).d = (a u).d)
      (hi : (a t).i = (a u).i) : t.1 = u.1 := by
    have h₁ := (hu t.1).1
    have h₂ := (hu u.1).1
    simp only [a] at hd hi
    have h₃ : t.1.val.1-t.2.1.val = u.1.val.1-u.2.1.val :=
      CharP.natCast_injOn_Iio K p (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hx
    exact Subtype.ext (Prod.ext (by omega) hd)
  have hs (t : T) : (a t).ok B N := by
    have hu' := mem_Ico.mp (hu t.1).2
    have hf' := mem_Ico.mp (he _ (hf t.1)).2
    have ht := (hm t.1).2.2
    unfold mode at ht
    unfold a Shape.ok
    dsimp
    split at ht <;> omega
  have hc (t : T) : (a t).valid (x t) (y t) := by
    have h₁ := (hu t.1).1
    have h₂ := (he _ (hf t.1)).1
    obtain ⟨hn,h₃,_⟩ := hm t.1
    obtain ⟨h₄,h₅⟩ := Prod.mk.inj h₃
    refine match_curve (K := K) (d := t.1.val.2) (h := (f t.1).2) (i := t.2.1.val)
      hp (by omega) (by omega) (by omega) h₄.symm h₅.symm ?_
    exact fun h₆ h₇ => hn (Prod.ext h₇ h₆.symm)
  let F : Shape.Family K T B N := ⟨a,x,y,hs,hc,
    fun t u hx hd hi => by simp only [a,hbase t u hx hd hi],
    fun t u hx hd hi hk => Prod.ext (hbase t u hx hd hi)
      (Prod.ext (Fin.ext hi) (Fin.ext (Nat.add_left_cancel hk)))⟩
  have hq (t : T) : box s W A (F.proj t) := by
    have h₁ := (hu t.1).1
    have h₂ := (he _ (hf t.1)).1
    refine ⟨(t.1.val.1-t.2.1.val, value p ((f t.1).1+(L+t.2.2.val))),
      ⟨mem_Ico.mpr (by dsimp;omega),hA _ (mem_Ico.mpr (by omega))⟩,?_⟩
    refine Prod.ext rfl ?_
    exact match_ratio (K := K) (i := t.2.1.val) (u := t.1.val.1) (y := (f t.1).1)
      hp (by omega) (by omega) (Prod.mk.inj (hm t.1).2.1).1.symm _
  simpa [T,Fintype.card_prod] using apply_projection F hr (fun t => (hm t.1).2.2) hB hp'
    hp₁ hp₂ (cap_box s W A) hq

end
end Erdos478.EdgePair
