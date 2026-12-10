import Submission.E713.FramePrograms
import Submission.E713.FrameLatin

/-! # The finite exceptional set and the largest frame fiber -/
namespace E713.Frame
open Finset SimpleGraph
open scoped Classical
set_option maxRecDepth 8000

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
noncomputable def missing : Finset (V × V) := univ.filter fun p => ¬Joined G p.1 p.2
noncomputable def adjacent : Finset (V × V) := univ.filter fun p => G.Adj p.1 p.2
noncomputable def good : Finset (Base V) := univ.filter (Fine G)

theorem adjacent_card {h : ℕ} (cap : Capped G h) : (adjacent G).card ≤ Fintype.card V * h := by
  rw [adjacent, ← G.two_mul_card_edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s := univ) (fun x _ => cap x)

inductive Fault where | missing (t : Fin 12) | duplicate (i j : Fin 9) | pointPair (i j : Fin 7)
  deriving Fintype, DecidableEq

def Fault.occurs (b : Base V) : Fault → Prop
  | .missing t => t.val < 9 ∧ (6 ≤ t.val → Valid G b 6) ∧ ¬Joined G (label G b (lhs t)) (label G b (rhs t))
  | .duplicate i j => i.val < 6 ∧ j.val < 6 ∧ i ≠ j ∧ Valid G b 6 ∧ label G b (ln i) = label G b (ln j)
  | .pointPair i j => i ≠ j ∧ Ready G b ∧ (label G b (pt i),label G b (pt j)) ∈ Frame.missing G ∪ adjacent G

theorem fine_or_fault (b : Base V) : Fine G b ∨ ∃ z : Fault, z.occurs G b := by
  by_contra! H
  have yes : Valid G b 6 := by
    intro t ht; by_contra hn
    exact H.2 (.missing t) ⟨by omega,fun hh => by omega,hn⟩
  have valid : Valid G b 9 := by
    intro t ht; by_contra hn; exact H.2 (.missing t) ⟨ht,fun _ => yes,hn⟩
  have re : Ready G b := ⟨valid, fun i j hi hj ne eq => H.2 (.duplicate i j) ⟨hi,hj,ne,yes,eq⟩⟩
  apply H.1; refine ⟨re,fun i j ne => ?_⟩
  have no := H.2 (.pointPair i j)
  simpa [Fault.occurs,ne,re,missing,adjacent] using no

private abbrev loss (m h bad : ℕ) := (bad + m*h)*h^4

private theorem occ_bound {h : ℕ} (lin : Linear G) (cap : Capped G h) (size : Fintype.card V ≤ h^2)
    (z : Fault) : (univ.filter fun b => z.occurs G b).card ≤ loss (Fintype.card V) h (missing G).card := by
  let S := univ.filter fun b => z.occurs G b
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hz|hs
  · simp [hz]
  obtain ⟨b₀,mem₀⟩ := hs
  have h₀ : z.occurs G b₀ := (mem_filter.mp mem₀).2
  have occ (b : S) : z.occurs G b.val := (mem_filter.mp b.property).2
  let m := Fintype.card V
  let U := (missing G).card + m*h
  have small : (missing G).card ≤ U := Nat.le_add_right _ _
  have run {K n} (hk : Keys (fun b : S => label G b.val) K n) (ms : List Move) {edge diff}
      (hc : Move.check edge diff K ms)
      (he : ∀ p r, edge p r → ∀ b : S, G.Adj (label G b.val p) (label G b.val r))
      (hd : ∀ p q, diff p q → ∀ b : S, label G b.val p ≠ label G b.val q) :
      S.card ≤ n * m ^ Move.nf ms * h ^ Move.nn ms := by
    simpa only [Fintype.card_coe] using run_bound G lin cap (fun b : S => b.val) Subtype.val_injective
      (fun b => label G b.val) (fun b => label_base G b.val) edge diff he hd ms hk hc
  have no {p q : R} (e : Program.noEdge p q) : False := Bool.noConfusion e
  cases z with
  | missing t =>
    have hk := keys_pair (v := fun b : S => label G b.val) (r := lhs t) (p := rhs t) (missing G)
      (fun b => mem_filter.mpr ⟨mem_univ _,(occ b).2.2⟩)
    by_cases ht : t.val < 6
    · obtain ⟨ck,hf,hn⟩ := Program.miss_ok t ht
      have bound := run hk _ ck (fun _ _ e => (no e).elim) (fun _ _ e => (no e).elim)
      simp only [hf,hn,pow_zero,mul_one] at bound
      exact bound.trans (Nat.mul_le_mul small (by simpa [← pow_mul] using Nat.pow_le_pow_left size 2))
    · obtain ⟨ck,hf,hn⟩ := Program.opposite_ok t (by omega) h₀.1
      have bound := run hk _ ck (fun _ _ e b => ((occ b).2.1 (by omega)).inc G (Program.link6 _ _ e)) (fun _ _ e => (no e).elim)
      simp only [hf,hn,pow_zero,mul_one] at bound
      exact bound.trans (Nat.mul_le_mul_right _ small)
  | duplicate i j =>
    obtain ⟨ck,hf,hn⟩ := Program.dup_ok i j h₀.1 h₀.2.1 h₀.2.2.1
    have hk := keys_eq (v := fun b : S => label G b.val) (fun b => (occ b).2.2.2.2)
    have bound := run hk _ ck (fun _ _ e b => (occ b).2.2.2.1.inc G (Program.link6 _ _ e)) (fun _ _ e => (no e).elim)
    simp only [hf,hn,pow_one] at bound
    calc
      _ ≤ m * m * h^3 := bound
      _ ≤ m * h^2 * h^3 := by gcongr
      _ = m*h*h^4 := by ring
      _ ≤ U*h^4 := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  | pointPair i j =>
    let T := missing G ∪ adjacent G
    have hT : T.card ≤ U := (card_union_le _ _).trans (Nat.add_le_add_left (adjacent_card G cap) _)
    have hk := keys_pair (v := fun b : S => label G b.val) T (fun b => (occ b).2.2)
    obtain ⟨ck,cost⟩ := Program.points_ok i j h₀.1
    have bound := run hk _ ck (fun _ _ e b => (occ b).2.1.1.inc G (Program.link9 _ _ e))
      (fun _ _ e b => Program.distinct lin (occ b).2.1 e)
    rcases cost with ⟨hf,hn⟩|⟨hf,hn⟩|⟨hf,hn⟩ <;> simp only [hf,hn,pow_zero,pow_one,mul_one] at bound
    · exact bound.trans (Nat.mul_le_mul hT (by simpa [← pow_mul] using Nat.pow_le_pow_left size 2))
    · apply bound.trans; rw [mul_assoc]; apply Nat.mul_le_mul hT
      exact (Nat.mul_le_mul_right _ size).trans_eq (by ring)
    · exact bound.trans (Nat.mul_le_mul_right _ hT)

/-- At most a constant times `(missing + mh)h⁴` base tuples are exceptional. -/
theorem good_count {h : ℕ} (lin : Linear G) (cap : Capped G h) (size : Fintype.card V ≤ h^2) :
    Fintype.card V ^ 4 ≤ (good G).card + 142 * (((missing G).card + Fintype.card V*h)*h^4) := by
  let B (z : Fault) := univ.filter fun b => z.occurs G b
  have cover : univ ⊆ good G ∪ univ.biUnion B := by
    intro b _; rcases fine_or_fault G b with e|⟨z,e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_univ _,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  have sumBound := sum_le_sum (s := univ) (fun z _ => occ_bound G lin cap size z)
  have sizeI : Fintype.card Fault = 142 := by decide
  simp only [sum_const,card_univ,sizeI,smul_eq_mul] at sumBound
  rw [card_univ, Fintype.card_pi_const] at count
  exact count.trans (Nat.add_le_add_left (card_biUnion_le.trans sumBound) _)

/-- Choose a common diagonal frame. The three pencils each have `h` slots,
including unused slots; this does not require an extension of a partial plane. -/
theorem best_frame {h : ℕ} (lin : Linear G) (free : D.Free G) (cap : Capped G h) :
    ∃ (L : LatinInput h) (w : ℕ), (good G).card ≤ Fintype.card V * h^3 * w ∧
      badCells L * h + w ≤ h^3 ∧ badSwaps L + w ≤ h^3 := by
  let S := good G
  have ok (b : S) : Fine G b.val := (mem_filter.mp b.property).2
  let v := fun b : S => label G b.val
  have h₁ := (keys_one (v := v) 13).near cap (r := 4) (p := 13) (by simp)
    (fun b => ((ok b).inc (a := 4) (l := 6) (by decide)).symm)
  have h₂ := h₁.near cap (r := 5) (p := 13) (by simp) (fun b => ((ok b).inc (a := 5) (l := 6) (by decide)).symm)
  have h₃ := h₂.near cap (r := 6) (p := 13) (by simp) (fun b => ((ok b).collinear lin free).symm)
  rw [show Fintype.card V*h*h*h = Fintype.card V*h^3 by ring] at h₃
  obtain ⟨code,det⟩ := h₃
  let n := Fintype.card V * h^3
  by_cases pos : 0 < n
  · let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pos
    let fiber (k : Fin n) := univ.filter (fun b : S => code b = k)
    obtain ⟨k,_,maximal⟩ := univ.exists_max_image (fun k => (fiber k).card) univ_nonempty
    have count : S.card ≤ n * (fiber k).card := by
      have tot := univ.sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n)) code
      have le := sum_le_sum (s := univ) (fun j hj => maximal j hj)
      have tot' : ∑ j : Fin n, (fiber j).card = S.card := by
        simpa only [fiber, mem_univ, filter_true_of_mem (fun _ _ => trivial), card_univ,Fintype.card_coe] using tot
      rw [← tot']; simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using le
    let b (a : fiber k) : Base V := a.val.val
    have fixed (a a' : fiber k) d : label G (b a) (pt (ctr d)) = label G (b a') (pt (ctr d)) := by
      apply det a.val a'.val ((mem_filter.mp a.property).2.trans (mem_filter.mp a'.property).2.symm)
      fin_cases d <;> decide
    obtain ⟨L,CL,SL⟩ := fiber_square lin cap b (Subtype.val_injective.comp Subtype.val_injective) (fun a => ok a.val) fixed
    exact ⟨L,(fiber k).card,count,by simpa only [Fintype.card_coe] using CL,by simpa only [Fintype.card_coe] using SL⟩
  · have empty (b : S) : False := by have := (code b).isLt; change _ < n at this; omega
    obtain ⟨L,CL,SL⟩ := fiber_square (A := S) lin cap (fun b => b.val) Subtype.val_injective ok (fun a => (empty a).elim)
    have hS : S.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun b hb => empty ⟨b,hb⟩))
    exact ⟨L,S.card,by change S.card ≤ _; rw [hS]; exact Nat.zero_le _,by simpa using CL,by simpa using SL⟩

end E713.Frame
