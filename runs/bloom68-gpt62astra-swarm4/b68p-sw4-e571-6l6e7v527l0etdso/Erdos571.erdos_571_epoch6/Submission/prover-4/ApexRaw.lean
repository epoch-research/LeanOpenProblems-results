import Submission.ApexPaths

/-! # Counting extensions of finite path maps

Lower bounds come from prepending a fresh neighbor. For upper bounds we erase
one vertex at a time, from either end, without erasing the specified segment.
-/

open SimpleGraph Finset

namespace Erdos571.ApexPaths

variable {V : Type*}

/-- A sequence of length one is determined by its two endpoints. -/
lemma endsCount_one_le (P : Finset (Seq V 1)) (x y : V) : endsCount P x y ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hp₀, hp₁⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hq₀, hq₁⟩ := Finset.mem_filter.mp hq
  funext k
  fin_cases k
  · exact hp₀.trans hq₀.symm
  · exact hp₁.trans hq₁.symm

private def dropFirst {h : ℕ} (p : Seq V (h+1)) : Seq V h := fun k ↦ p k.succ

private def dropLast {h : ℕ} (p : Seq V (h+1)) : Seq V h := fun k ↦ p k.castSucc

private lemma dropFirst_valid {G : SimpleGraph V} {h : ℕ} {p : Seq V (h+1)}
    (hp : MapPath G (h+1) p) : MapPath G h (dropFirst p) :=
  ⟨hp.1.comp (Fin.succ_injective _), fun k ↦ hp.2 k.succ⟩

private lemma dropLast_valid {G : SimpleGraph V} {h : ℕ} {p : Seq V (h+1)}
    (hp : MapPath G (h+1) p) : MapPath G h (dropLast p) :=
  ⟨hp.1.comp (Fin.castSucc_injective _), fun k ↦ hp.2 k.castSucc⟩

private lemma cons_valid {G : SimpleGraph V} {h : ℕ} {p : Seq V h} {x : V}
    (hp : MapPath G h p) (hfresh : x ∉ Set.range p) (hadj : G.Adj x (p 0)) :
    MapPath G (h+1) (Fin.cons x p) := by
  refine ⟨Fin.cons_injective_of_injective hfresh hp.1, ?_⟩
  intro k
  cases k using Fin.cases with
  | zero => exact hadj
  | succ k =>
    change G.Adj ((Fin.cons x p : Seq V (h+1)) k.castSucc.succ)
      ((Fin.cons x p : Seq V (h+1)) k.succ.succ)
    simpa only [Fin.cons_succ] using hp.2 k

private lemma seg_dropFirst {h : ℕ} (p : Seq V (h+1)) (i l : ℕ) (hil : i+l ≤ h) :
    seg (dropFirst p) i l hil = seg p (i+1) l (by omega) := by
  funext k
  apply congrArg p
  apply Fin.ext
  change i + k.val + 1 = i + 1 + k.val
  omega

private lemma seg_dropLast {h : ℕ} (p : Seq V (h+1)) (i l : ℕ) (hil : i+l ≤ h) :
    seg (dropLast p) i l hil = seg p i l (by omega) := rfl

private lemma seg_whole {h : ℕ} (p : Seq V h) : seg p 0 h (by omega) = p := by
  funext k
  simp [seg]

variable [Fintype V]

private noncomputable def allMaps (G : SimpleGraph V) (h : ℕ) : Finset (Seq V h) :=
  open Classical in Finset.univ.filter (MapPath G h)

private lemma mem_allMaps {G : SimpleGraph V} {h : ℕ} {p : Seq V h} :
    p ∈ allMaps G h ↔ MapPath G h p := by
  classical
  simp [allMaps]

private lemma extend_lower (G : SimpleGraph V) [DecidableRel G.Adj] (h d : ℕ)
    (hdeg : ∀ v, d ≤ G.degree v) :
    (d - (h+1)) * (allMaps G h).card ≤ (allMaps G (h+1)).card := by
  classical
  apply Finset.mul_card_image_le_card_of_maps_to (f := @dropFirst V h)
  · intro q hq
    exact mem_allMaps.mpr (dropFirst_valid (mem_allMaps.mp hq))
  · intro p hp
    let used := Finset.univ.image p
    let fresh := G.neighborFinset (p 0) \ used
    calc
      d - (h+1) ≤ fresh.card := by
        have hu : used.card ≤ h+1 := by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            (Finset.card_image_le (s := Finset.univ) (f := p))
        have hc : G.degree (p 0) ≤ fresh.card + used.card :=
          Finset.card_le_card_sdiff_add_card (s := G.neighborFinset (p 0)) (t := used)
        have hd := hdeg (p 0)
        omega
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn (fun x ↦ (Fin.cons x p : Seq V (h+1)))
        · intro x hx
          obtain ⟨hxadj, hxnew⟩ := Finset.mem_sdiff.mp hx
          refine Finset.mem_filter.mpr ⟨mem_allMaps.mpr (cons_valid (mem_allMaps.mp hp) ?_ ?_), ?_⟩
          · rintro ⟨k, rfl⟩
            exact hxnew (Finset.mem_image_of_mem p (Finset.mem_univ k))
          · exact ((G.mem_neighborFinset _ _).mp hxadj).symm
          · exact Fin.tail_cons (α := fun _ : Fin (h+2) ↦ V) x p
        · intro x _ y _ hxy
          exact congrFun hxy 0

open Classical in
/-- When `2*h ≤ d`, prepending one vertex at a time always offers at least half
of the degree lower bound in fresh neighbors. This counts oriented simple paths. -/
lemma mapPath_count_lower (G : SimpleGraph V) [DecidableRel G.Adj] (h d : ℕ)
    (hdeg : ∀ v, d ≤ G.degree v) (hd : 2*h ≤ d) :
    Fintype.card V * d^h ≤ 2^h * (Finset.univ.filter (fun p : Seq V h ↦ MapPath G h p)).card := by
  classical
  change Fintype.card V * d^h ≤ 2^h * (allMaps G h).card
  induction h with
  | zero =>
    have h₀ (p : Seq V 0) : MapPath G 0 p :=
      ⟨fun a b _ ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega), fun k ↦ Fin.elim0 k⟩
    simp [allMaps, h₀, Seq]
  | succ h ih =>
    have hprev := ih (by omega)
    have hstep := extend_lower G h d hdeg
    calc
      _ = (Fintype.card V * d^h) * d := by rw [pow_succ, mul_assoc]
      _ ≤ (2^h * (allMaps G h).card) * (2 * (d-(h+1))) :=
        Nat.mul_le_mul hprev (by omega)
      _ = 2^(h+1) * ((d-(h+1)) * (allMaps G h).card) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hstep

open Classical in
private lemma erase_bound {α β : Type*} [DecidableEq β] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (P : Finset α)
    (rest : α → β) (tip : α → V) (root : β → V)
    (hadj : ∀ p ∈ P, G.Adj (root (rest p)) (tip p))
    (hext : ∀ p q, rest p = rest q → tip p = tip q → p = q) :
    P.card ≤ Δ * (P.image rest).card := by
  classical
  apply Finset.card_le_mul_card_image (f := rest) P Δ
  intro b _
  calc
    _ ≤ (G.neighborFinset (root b)).card := by
      apply Finset.card_le_card_of_injOn tip
      · intro p hp
        obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hp
        rw [← heq]
        exact (G.mem_neighborFinset _ _).2 (hadj p hp)
      · intro p hp q hq heq
        exact hext p q ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) heq
    _ ≤ Δ := hdeg _

open Classical in
private lemma erase_first_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) {h : ℕ} (P : Finset (Seq V (h+1)))
    (hP : ∀ p ∈ P, MapPath G (h+1) p) : P.card ≤ Δ * (P.image dropFirst).card := by
  apply erase_bound G Δ hdeg P dropFirst (fun p ↦ p 0) (fun q ↦ q 0)
  · exact fun p hp ↦ ((hP p hp).2 0).symm
  · intro p q hrest htip
    funext k
    exact Fin.cases htip (congrFun hrest) k

open Classical in
private lemma erase_last_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) {h : ℕ} (P : Finset (Seq V (h+1)))
    (hP : ∀ p ∈ P, MapPath G (h+1) p) : P.card ≤ Δ * (P.image dropLast).card := by
  apply erase_bound G Δ hdeg P dropLast (fun p ↦ p (Fin.last (h+1))) (fun q ↦ q (Fin.last h))
  · exact fun p hp ↦ (hP p hp).2 (Fin.last h)
  · intro p q hrest htip
    funext k
    exact Fin.lastCases htip (congrFun hrest) k

private lemma card_le_of_segs_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) {H : ℕ} (P : Finset (Seq V H))
    (hP : ∀ p ∈ P, MapPath G H p) (i l : ℕ) (hil : i+l ≤ H) (T : Finset (Seq V l))
    (hseg : ∀ p ∈ P, seg p i l hil ∈ T) : P.card ≤ Δ^(H-l) * T.card := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ H by omega)
  induction k generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    suffices P ⊆ T by simpa using Finset.card_le_card this
    intro p hp
    exact (seg_whole (h := l) p) ▸ hseg p hp
  | succ k ih =>
    have step (cut : Seq V ((l+k)+1) → Seq V (l+k)) (j : ℕ) (hjl : j+l ≤ l+k)
        (valid : ∀ p ∈ P, MapPath G (l+k) (cut p))
        (same : ∀ p, seg (cut p) j l hjl = seg p i l hil)
        (bound : P.card ≤ Δ * (P.image cut).card) : P.card ≤ Δ^(l+k.succ-l) * T.card := by
      have hv : ∀ q ∈ P.image cut, MapPath G (l+k) q := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact valid p hp
      have hm : ∀ q ∈ P.image cut, seg q j l hjl ∈ T := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rw [same]
        exact hseg p hp
      calc
        _ ≤ _ := bound
        _ ≤ Δ * (Δ^(l+k-l) * T.card) := Nat.mul_le_mul_left Δ (ih (P := P.image cut) (i := j) hv hjl hm)
        _ = _ := by rw [show l+k.succ-l = (l+k-l)+1 by omega, pow_succ]; ac_rfl
    cases i with
    | zero =>
      exact step dropLast 0 (by omega) (fun p hp ↦ dropLast_valid (hP p hp))
        (fun p ↦ seg_dropLast p 0 l (by omega)) (erase_last_bound G Δ hdeg P hP)
    | succ i =>
      exact step dropFirst i (by omega) (fun p hp ↦ dropFirst_valid (hP p hp))
        (fun p ↦ seg_dropFirst p i l (by omega)) (erase_first_bound G Δ hdeg P hP)

open Classical in
/-- A prescribed segment extends backwards in at most `Δ` ways per prefix edge
and forwards in at most `Δ` ways per suffix edge. -/
lemma seg_preimage_bound (G : SimpleGraph V) [DecidableRel G.Adj] {H : ℕ}
    (P : Finset (Seq V H)) (hP : ∀ p ∈ P, MapPath G H p) (Δ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (i l : ℕ) (hil : i+l ≤ H) (T : Finset (Seq V l)) :
    (P.filter (fun p ↦ seg p i l hil ∈ T)).card ≤ Δ^(H-l) * T.card := by
  classical
  exact card_le_of_segs_mem G Δ hdeg _ (fun p hp ↦ hP p (Finset.mem_filter.mp hp).1)
    i l hil T (fun _ hp ↦ (Finset.mem_filter.mp hp).2)

end Erdos571.ApexPaths
