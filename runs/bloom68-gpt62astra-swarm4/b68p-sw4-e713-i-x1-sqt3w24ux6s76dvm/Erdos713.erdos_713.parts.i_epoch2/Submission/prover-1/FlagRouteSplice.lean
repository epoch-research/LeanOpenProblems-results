import Submission.FlagRouteDense
import Submission.FlagRouteNodes
import Submission.FlagRoutePack

/-! # Splicing the segments at coarse switches

Time `n` on an incidence is a coarse node when its remainder is zero, and an internal
state of segment `n/ell` otherwise. Endpoints on different incidences are identified
*only* at the prescribed point branches or stations. -/
namespace FlagWalk
open Finset Function SimpleGraph FlagGraph713

abbrev Segment (q : ℕ) := Inc × Fin q
private abbrev Mark (q ell : ℕ) := Packed (Anchor q) (Segment q) ell

/-- Extended to all natural times for convenient rewriting. The final branch in the
second test is never used at times within the arm. -/
private def mark {q ell : ℕ} (hl : 0 < ell) (e : Inc) (n : ℕ) : Mark q ell :=
  if hr : n % ell = 0 then .inl (knot q e (n/ell)) else if hd : n/ell < q then
    .inr ((e,⟨n/ell,hd⟩), ⟨⟨n%ell,(Nat.mod_lt _ hl).trans (Nat.lt_succ_self _)⟩,
      fun h => hr (congrArg Fin.val h), fun h => (Nat.mod_lt n hl).ne (congrArg Fin.val h)⟩)
  else .inl (.inl (.inr e.val.2))

private def key {k q ell : ℕ} (hl : 0 < ell) : RouteNode k → Mark q ell
  | .inl (.inl p) => .inl (.inl (.inl p))
  | .inr l => .inl (.inl (.inr l))
  | .inl (.inr (e,j)) => mark hl e (j.val+1)

private abbrev TimeName := (Fin 7 ⊕ Fin 8) ⊕ Inc × ℕ

private def timeName {k : ℕ} : RouteNode k → TimeName
  | .inl (.inl p) => .inl (.inl p)
  | .inr l => .inl (.inr l)
  | .inl (.inr (e,j)) => .inr (e,j.val+1)

private theorem timeName_inj {k : ℕ} : Injective (@timeName k) := by
  rintro ((p|⟨e,j⟩)|l) ((p'|⟨e',j'⟩)|l') h <;> simp_all [timeName, Fin.ext_iff]

private def decode {q ell : ℕ} : Mark q ell → TimeName
  | .inl (.inl b) => .inl b
  | .inl (.inr (e,i)) => .inr (e,i.val*ell)
  | .inr ((e,i),t) => .inr (e,i.val*ell + t.val.val)

private theorem decode_mark {q ell : ℕ} (hl : 0 < ell) (e : Inc) {n : ℕ}
    (hn : 0 < n) (ht : n < q*ell) : decode (mark (q := q) hl e n) = .inr (e,n) := by
  have hd := (Nat.div_lt_iff_lt_mul hl).mpr ht
  have both := Nat.div_add_mod' n ell
  by_cases hr : n%ell = 0
  · have hne : n/ell ≠ 0 := by intro h; simp [hr,h] at both; omega
    simpa [mark,hr,knot,hne,hd,decode] using (show n/ell*ell = n by omega)
  · simpa [mark,hr,hd,decode] using both

private theorem key_inj {k q ell : ℕ} (hl : 0 < ell) (len : q*ell = k+2) :
    Injective (@key k q ell hl) := by
  have dt (v : RouteNode k) : decode (key (q := q) hl v) = timeName v := by
    rcases v with (p|⟨e,j⟩)|l
    · rfl
    · exact decode_mark hl e (by omega) (by omega)
    · rfl
  intro x y h
  exact timeName_inj ((dt x).symm.trans ((congrArg decode h).trans (dt y)))

variable {V : Type*} {G : SimpleGraph V} {C : Complex G} {q ell : ℕ}

private theorem mark_state (hl : 0 < ell) (a : Anchor q → C.F)
    (w : Segment q → Fin (ell+1) → C.F)
    (start : ∀ (e : Inc) (i : Fin q), w (e,i) 0 = a (knot q e i.val))
    (finish : ∀ (e : Inc) (i : Fin q), w (e,i) (Fin.last ell) = a (knot q e (i.val+1)))
    (e : Inc) (i : Fin q) (t : Fin (ell+1)) :
    packedFlags a w (mark hl e (i.val*ell+t.val)) = w (e,i) t := by
  by_cases hlast : t.val = ell
  · have last : t = Fin.last ell := Fin.ext hlast
    have num : i.val*ell+t.val = (i.val+1)*ell := by rw [hlast]; ring
    rw [num, last]
    simpa [mark, Nat.mul_div_cancel _ hl, packedFlags] using (finish e i).symm
  · have lt : t.val < ell := by omega
    have hd : (i.val*ell+t.val)/ell = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt lt, Nat.zero_add]
    have hm : (i.val*ell+t.val)%ell = t.val := Nat.mul_add_mod_of_lt lt
    by_cases hz : t.val = 0
    · have tz : t = 0 := Fin.ext hz
      simpa [mark,packedFlags,tz,Nat.mul_div_cancel _ hl] using (start e i).symm
    · simp [mark,hm,hz,hd,i.isLt,packedFlags]

private theorem mark_step (hl : 0 < ell) (a : Anchor q → C.F) (w : Segment q → Fin (ell+1) → C.F)
    (valid : ∀ s : Segment q, w s 0 = a (knot q s.1 s.2.val) ∧
      w s (Fin.last ell) = a (knot q s.1 (s.2.val+1)) ∧
      ∀ j : Fin ell, Cross C (w s j.castSucc) (w s j.succ))
    (e : Inc) (n : ℕ) (hn : n < q*ell) :
    Cross C (packedFlags a w (mark hl e n)) (packedFlags a w (mark hl e (n+1))) := by
  let i : Fin q := ⟨n/ell,(Nat.div_lt_iff_lt_mul hl).mpr hn⟩
  let t : Fin ell := ⟨n%ell,Nat.mod_lt _ hl⟩
  have eqn : i.val*ell+t.val = n := Nat.div_add_mod' n ell
  have atTime := mark_state hl a w (fun e i => (valid (e,i)).1) (fun e i => (valid (e,i)).2.1) e i
  have h₀ := atTime t.castSucc
  have h₁ := atTime t.succ
  simp only [Fin.val_castSucc, eqn] at h₀
  simp only [Fin.val_succ, ← Nat.add_assoc, eqn] at h₁
  rw [h₀,h₁]; exact (valid _).2.2 t

/-- Read the actual `(k+2)`-step arms of `H k` from a packed system of shorter paths.
At the final switch of each segment we use its last state, equal to the next first state. -/
theorem splice_route {k : ℕ} (hl : 0 < ell) (len : q*ell = k+2)
    (a : Anchor q → C.F) (w : Segment q → Fin (ell+1) → C.F)
    (valid : ∀ s : Segment q, w s 0 = a (knot q s.1 s.2.val) ∧
      w s (Fin.last ell) = a (knot q s.1 (s.2.val+1)) ∧
      ∀ j : Fin ell, Cross C (w s j.castSucc) (w s j.succ))
    (inj : Injective (labels C (packedFlags a w))) : Nonempty (FlagRoute C k) := by
  have hq : q ≠ 0 := by rintro rfl; simp at len
  let f := packedFlags a w
  have first (e : Inc) : mark (q := q) hl e 0 = .inl (.inl (.inl e.val.1)) := by simp [mark,knot]
  have last (e : Inc) : mark (q := q) hl e (k+2) = .inl (.inl (.inr e.val.2)) := by
    rw [← len]; simp [mark, Nat.mul_div_cancel _ hl, knot, hq]
  refine ⟨⟨f ∘ key hl, inj.comp ((key_inj hl len).prodMap injective_id), ?_⟩⟩
  rintro ((p|⟨e,j⟩)|l) ((p'|⟨e',j'⟩)|l') h <;> try exact h.elim
  · change p = e'.val.1 ∧ j' = 0 at h
    obtain ⟨rfl,rfl⟩ := h
    have step := mark_step hl a w valid e' 0 (by omega)
    rw [first] at step; exact step
  · change e=e' ∧ j.val+1=j'.val at h
    obtain ⟨rfl,hj⟩ := h
    change Cross C (f (mark hl e (j.val+1))) (f (mark hl e (j'.val+1)))
    rw [← hj]; exact mark_step hl a w valid e _ (by omega)
  · change e.val.2=l' ∧ j=Fin.last k at h
    obtain ⟨rfl,rfl⟩ := h
    have step := mark_step hl a w valid e (k+1) (by omega)
    rw [show k+1+1 = k+2 by omega,last] at step; exact step

/-- A linear, scale-independent bound on the ordinary labels reserved while filling arms. -/
private theorem pack_budget {T q ell M : ℕ} (hl : 0 < ell) (lim : q*ell ≤ T+1)
    (room : routeSize T ≤ M) : Fintype.card (Anchor q × Bool) +
      Fintype.card (Segment q) * Fintype.card (Interior ell × Bool) ≤ M := by
  have hi : Fintype.card (Interior ell) ≤ ell+1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_subtype_le (fun t : Fin (ell+1) => t ≠ 0 ∧ t ≠ Fin.last ell))
  have hq : q ≤ T+1 := (Nat.le_mul_of_pos_right q hl).trans lim
  simp only [Fintype.card_prod, card_anchor, Fintype.card_bool, Segment, card_route_inc, Fintype.card_fin]
  calc
    _ ≤ (15 + 22*q)*2 + (22*q) * ((ell+1)*2) := by gcongr
    _ ≤ routeSize T := by dsimp [routeSize]; nlinarith only [lim,hq]
    _ ≤ M := room

private theorem route_for_factors (C : Complex G) {k T q ell M N : ℕ} (hl : 0 < ell)
    (len : q*ell = k+2) (lim : q*ell ≤ T+1) (hN : routeSize T ≤ N) (hM : routeSize T ≤ M)
    (sample : Fin N → C.F) (inj : Injective (labels C sample))
    (dense : 50 * badDistinctPairs C ell M sample ≤ N*N) : Nonempty (FlagRoute C k) := by
  have hq : q ≤ T+1 := (Nat.le_mul_of_pos_right q hl).trans lim
  obtain ⟨a,ai,ag⟩ := select_anchors_offDiag C hq hN sample inj dense
  obtain ⟨w,ws,wi⟩ := pack_paths (I := Segment q) a (fun s => knot q s.1 s.2.val)
    (fun s => knot q s.1 (s.2.val+1)) ai (pack_budget hl lim hM) (fun s => ag s.1 s.2)
  exact splice_route hl len a w ws wi

/-- Variant ignoring the diagonal and allowing two percent missing *ordered* pairs.
At `T=1`, the concrete graph is `H 0` with arms of length two, and `ell=1`, so
we use two segments. For `2 ≤ T` the chosen arm length is exactly `T`. -/
theorem route_of_denseDistinctSample (C : Complex G) {T ell M N : ℕ} (hT : 0 < T) (hl : 0 < ell)
    (dvd : ell ∣ T) (hN : routeSize T ≤ N) (hM : routeSize T ≤ M)
    (sample : Fin N → C.F) (inj : Injective (labels C sample))
    (dense : 50 * badDistinctPairs C ell M sample ≤ N*N) : Nonempty (FlagRoute C (T-2)) := by
  by_cases h : 2 ≤ T
  · obtain ⟨q,heq⟩ := dvd
    have len : q*ell = T := (Nat.mul_comm ..).trans heq.symm
    exact route_for_factors C (q := q) hl (by omega) (by omega) hN hM sample inj dense
  · obtain rfl : T = 1 := by omega
    have he := Nat.le_of_dvd (by decide : 0 < 1) dvd
    obtain rfl : ell = 1 := by omega
    exact route_for_factors C (q := 2) hl rfl (by decide) hN hM sample inj dense

/-- The output nodes and arcs depend on `T`, not on the selected divisor `ell`. -/
theorem route_of_denseSample_pos (C : Complex G) {T ell M N : ℕ} (hT : 0 < T) (hl : 0 < ell)
    (dvd : ell ∣ T) (hN : routeSize T ≤ N) (hM : routeSize T ≤ M)
    (sample : Fin N → C.F) (inj : Injective (labels C sample))
    (dense : 100 * badPairs C ell M sample ≤ N*N) : Nonempty (FlagRoute C (T-2)) :=
  route_of_denseDistinctSample C hT hl dvd hN hM sample inj (dense_distinct_of_dense sample dense)

/-- For `T≥2` each arm has exactly `T` steps. -/
theorem route_of_denseSample (C : Complex G) {T ell M N : ℕ} (hT : 2 ≤ T) (hl : 0 < ell)
    (dvd : ell ∣ T) (hN : routeSize T ≤ N) (hM : routeSize T ≤ M)
    (sample : Fin N → C.F) (inj : Injective (labels C sample))
    (dense : 100 * badPairs C ell M sample ≤ N*N) : Nonempty (FlagRoute C (T-2)) :=
  route_of_denseSample_pos C (by omega) hl dvd hN hM sample inj dense

end FlagWalk
