import Submission.WordCounts
import Submission.Lengthen
import Submission.Prune
import Submission.WordSplit
namespace Erdos571.Routing
open Function Finset SimpleGraph
private theorem cards_lost {n d M K z j m l R a b s top : ℕ} (hj : 0 < j) (hK : 0 < K)
    (htot : a ≤ n * (K*d)^j) (heat : n * d^j ≤ z*a)
    (hend : M*b ≤ a) (hsuff : s ≤ n*(K*d)^(j-1))
    (hloss : a ≤ top + R * (m*b + l*s))
    (hM : 4*z*R*m*K^j ≤ M) (hd : 4*z*R*l*K^(j-1) ≤ d) : n*d^j ≤ 2*z*top := by
  have hb : K^j * (4*z*R*m*b) ≤ K^j * (n*d^j) := calc
    _ = (4*z*R*m*K^j)*b := by ring
    _ ≤ M*b := Nat.mul_le_mul_right _ hM
    _ ≤ n*(K*d)^j := hend.trans htot
    _ = _ := by rw [mul_pow]; ring
  replace hb := Nat.le_of_mul_le_mul_left hb (Nat.pow_pos hK)
  have hs : 4*z*R*l*s ≤ n*d^j := calc
    _ ≤ 4*z*R*l*(n*(K*d)^(j-1)) := Nat.mul_le_mul_left _ hsuff
    _ = n * d^(j-1) * (4*z*R*l*K^(j-1)) := by rw [mul_pow]; ring
    _ ≤ n * d^(j-1) * d := Nat.mul_le_mul_left _ hd
    _ = _ := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hj]
  have hloss' := Nat.mul_le_mul_left (4*z) hloss
  have he' := Nat.mul_le_mul_left 4 heat
  nlinarith only [hloss', he', hb, hs]
open scoped Classical in
theorem switch_of_count {V : Type*} {j : ℕ} {C A : Finset (Word V j)} (hCA : C ⊆ A)
    (e : V×V) (W : Finset V) (b : ℕ)
    (hp : ∀ z : V, #(A.filter (fun q ↦ q.ends = e ∧ q.Through z)) ≤ b)
    (hc : #W*b < #(C.filter (fun q ↦ q.ends = e))) :
    ∃ q ∈ C, q.ends = e ∧ ∀ z ∈ W, ¬ q.Through z := by
  classical
  by_contra! hn
  have hsub : C.filter (fun q ↦ q.ends = e) ⊆ W.biUnion (fun z ↦ A.filter (fun q ↦ q.ends = e ∧ q.Through z)) := by
    intro q hq
    obtain ⟨hqC,hqe⟩ := mem_filter.mp hq
    obtain ⟨z,hz,hqz⟩ := hn q hqC hqe
    exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hCA hqC,hqe,hqz⟩⟩
  have := (card_le_card hsub).trans ((card_biUnion_le).trans
    (sum_le_sum (fun z (_ : z ∈ W) ↦ hp z)))
  simpa using (not_le_of_gt hc) (by simpa using this)
open scoped Classical in
private theorem clone_of_count {V : Type*} {j : ℕ} {C : Finset (Word V j)}
    (p : Word V j) (W : Finset V)
    (hc : #W < #(C.filter (fun q ↦ Fin.tail q = Fin.tail p))) :
    ∃ q ∈ C, (∀ t : Fin j, q t.succ = p t.succ) ∧ q 0 ∉ W := by
  classical
  by_contra! hn
  apply hc.not_ge
  refine card_le_card_of_injOn (fun q ↦ q 0) ?_ ?_
  · intro q hq
    obtain ⟨hm,he⟩ := mem_filter.mp hq
    exact hn q hm (congrFun he)
  · intro u hu v hv he
    change u 0 = v 0 at he
    have h := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    calc
      u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail _).symm
      _ = Fin.cons (v 0) (Fin.tail v) := by rw [he,h]
      _ = _ := Fin.cons_self_tail _
open scoped Classical in
theorem rich_paths (K z j Hcap hmax b : ℕ)
    (hj : 2 ≤ j) (hK : 0<K) : ∃ M₀ d₀ : ℕ,
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d M : ℕ) (A : Finset (Word V j)),
    d₀ ≤ d → M₀ ≤ M → (∀ x, G.degree x ≤ K*d) →
    (∀ p ∈ A, Word.Valid G p) → (Fintype.card V * d^j ≤ z * #A) →
    (∀ e ∈ A.image Word.ends, M ≤ #(A.filter fun q ↦ q.ends = e)) →
    (∀ e z', #(A.filter fun q ↦ q.ends = e ∧ q.Through z') ≤ b) →
    ∃ T ⊆ A, Fintype.card V * d^j ≤ 2*z*#T ∧ ∀ p ∈ T, ∀ h ≤ hmax,
      ∀ W : Finset V, #W ≤ Hcap → Fresh G (j+2*h) (p 0) (p (Fin.last j)) W := by
  classical
  let R := 2*hmax+1
  let B := Hcap + 2*hmax + 2
  let m := B * b + 1
  let l := B + 1
  refine ⟨4*z*R*m*K^j,4*z*R*l*K^(j-1),?_⟩
  intro V _ G _ d M A hd hM hD hv hden hocc hp
  obtain ⟨L,h0,_hs,ha,hth,_,hend,hloss⟩ := prune_lists A Word.ends Fin.tail m l M R hocc
  have hLA (i : ℕ) : L i ⊆ A := h0 ▸ ha (Nat.zero_le i)
  have hsuff : #(A.image Fin.tail) ≤ Fintype.card V*(K*d)^(j-1) := by
    obtain ⟨j',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    apply Word.card_le_of_valid G hD
    intro q hq
    obtain ⟨p,hm,rfl⟩ := mem_image.mp hq
    exact ⟨(hv _ hm).1.comp (Fin.succ_injective _), fun t ↦ (hv _ hm).2 t.succ⟩
  refine ⟨L R,hLA R,cards_lost (by omega) hK (Word.card_le_of_valid G hD A hv) hden hend hsuff hloss hM hd,?_⟩
  intro p hpt h hh W hW
  apply fresh_lengthen G hj L B (fun i _ hq ↦ hv _ (hLA i hq)) ?_ ?_ h p (ha (by dsimp [R];omega) hpt) W (by dsimp [B];omega)
  · intro i q hq W' hW'
    apply switch_of_count (hLA i) q.ends W' b (hp _) ?_
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hW')) (hth _ _ hq).1
  · intro i q hq W' hW'
    exact clone_of_count q W' (lt_of_lt_of_le (Nat.lt_succ_of_le hW') (hth _ _ hq).2)
end Erdos571.Routing
