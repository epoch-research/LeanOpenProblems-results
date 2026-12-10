import Submission.RouteDefs

/-! # Many injective vertex walks in a graph of large minimum degree -/

namespace Erdos571.Anchor

open Finset

variable {V : Type*} [Fintype V]

open scoped Classical in
noncomputable def simpleBatch (G : SimpleGraph V) (l : ℕ) : Finset (Seq V l) :=
  univ.filter fun p => Walking G p ∧ Function.Injective p

@[simp] theorem mem_simpleBatch (G : SimpleGraph V) {l : ℕ} (p : Seq V l) :
    p ∈ simpleBatch G l ↔ Walking G p ∧ Function.Injective p := by classical simp [simpleBatch]

omit [Fintype V] in
private lemma walking_snoc {G : SimpleGraph V} {l : ℕ} {p : Seq V l} (hp : Walking G p)
    {x : V} (hx : G.Adj (p (Fin.last l)) x) : Walking G (Fin.snoc p x : Seq V (l+1)) := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using hx
  | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp i

/-- Starting anywhere, there are at least `t` fresh choices at each step, as long as
all degrees exceed `t` by at least the length. -/
theorem card_simpleBatch_ge [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l t : ℕ) (hdeg : ∀ v, l+t ≤ G.degree v) :
    Fintype.card V * t^l ≤ (simpleBatch G l).card := by
  classical
  induction l with
  | zero =>
    let f (v : V) : Seq V 0 := fun _ => v
    simpa using (Finset.card_le_card_of_injOn (s:=univ) (t:=simpleBatch G 0) f (by
      intro x _
      exact (mem_simpleBatch _ _).2 ⟨fun i => Fin.elim0 i, fun i j _ => Fin.ext (by omega)⟩)
      (fun x _ y _ hxy => congrFun hxy 0))
  | succ l ih =>
    let A (p : Seq V l) := G.neighborFinset (p (Fin.last l)) \ univ.image p
    have ac (p : Seq V l) : t ≤ (A p).card := by
      have h₁ := Finset.le_card_sdiff (univ.image p) (G.neighborFinset (p (Fin.last l)))
      have h₂ : (univ.image p).card ≤ l+1 := by simpa using Finset.card_image_le (s:=univ) (f:=p)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h₁
      dsimp [A]
      have := hdeg (p (Fin.last l)); omega
    let B := (simpleBatch G l).sigma A
    have prev : Fintype.card V * t^l ≤ (simpleBatch G l).card := ih (fun v => by have := hdeg v; omega)
    calc
      Fintype.card V * t^(l+1) = (Fintype.card V * t^l) * t := by rw [pow_succ,mul_assoc]
      _ ≤ (simpleBatch G l).card * t := Nat.mul_le_mul_right t prev
      _ ≤ B.card := by
        dsimp [B]; rw [Finset.card_sigma]
        simpa [Finset.sum_const] using
          (Finset.sum_le_sum (s:=simpleBatch G l) (fun p _ => ac p))
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn (fun a : (Σ _ : Seq V l, V) => (Fin.snoc a.1 a.2 : Seq V (l+1)))
        · rintro ⟨p,x⟩ hpx
          obtain ⟨hp,hx⟩ := Finset.mem_sigma.mp hpx
          have hh := (mem_simpleBatch _ _).mp hp
          obtain ⟨hn, hne⟩ := Finset.mem_sdiff.mp hx
          apply (mem_simpleBatch _ _).2
          exact ⟨walking_snoc hh.1 ((G.mem_neighborFinset _ _).mp hn), Fin.snoc_injective_iff.mpr
            ⟨hh.2, by rintro ⟨i,hi⟩; exact hne (Finset.mem_image.mpr ⟨i, mem_univ _,hi⟩)⟩⟩
        · rintro ⟨p,x⟩ _ ⟨q,y⟩ _ hpx
          obtain ⟨rfl,rfl⟩ := Fin.snoc_inj.mp hpx
          rfl

/-- A convenient multiplicative lower bound in terms of the minimum degree. -/
theorem many_simple_paths (G : SimpleGraph V) [DecidableRel G.Adj] (l d : ℕ)
    (hld : 2*l ≤ d) (hdeg : ∀ v, d ≤ G.degree v) :
    Fintype.card V * d^l ≤ 2^l * (simpleBatch G l).card := by
  classical
  have h := card_simpleBatch_ge G l (d-l) (fun v => by have := hdeg v; omega)
  calc
    Fintype.card V * d^l ≤ Fintype.card V * (2*(d-l))^l :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^l * (Fintype.card V * (d-l)^l) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

end Erdos571.Anchor
