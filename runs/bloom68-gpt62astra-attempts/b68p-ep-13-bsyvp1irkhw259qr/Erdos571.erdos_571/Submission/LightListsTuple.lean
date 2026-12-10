import Submission.RouteBase

/-! Counting simple paths and extensions of a specified contiguous block. -/
namespace T571.LightLists
open Finset SimpleGraph
open scoped Classical

variable {X : Type} {G : SimpleGraph X}

/-- The `j` edges starting at position `a`. -/
def seg {l : ℕ} (p : Seq X l) (a j : ℕ) (h : a+j ≤ l) : Seq X j :=
  fun i ↦ p ⟨a+i.val, by omega⟩

@[simp] theorem seg_zero {l a j : ℕ} (p : Seq X l) (h : a+j ≤ l) :
    seg p a j h 0 = p ⟨a, by omega⟩ := rfl

@[simp] theorem seg_last {l a j : ℕ} (p : Seq X l) (h : a+j ≤ l) :
    seg p a j h (Fin.last j) = p ⟨a+j, by omega⟩ := rfl

@[simp] theorem seg_self {l : ℕ} (p : Seq X l) (h : 0+l ≤ l) : seg p 0 l h = p := by
  funext i
  unfold seg
  congr 1
  apply Fin.ext
  simp

theorem seg_offset {l a b j : ℕ} (p : Seq X l) (ha : a+j ≤ l) (hb : b+j ≤ l) (eq : a=b) :
    seg p a j ha = seg p b j hb := by subst b; rfl

theorem seg_seg {l a j b t : ℕ} (p : Seq X l) (h : a+j ≤ l) (h' : b+t ≤ j) :
    seg (seg p a j h) b t h' = seg p (a+b) t (by omega) := by
  funext i
  simp [seg, Nat.add_assoc]

theorem seg_path {l : ℕ} {p : Seq X l} (hp : IsPath G p) (a j : ℕ) (h : a+j ≤ l) :
    IsPath G (seg p a j h) := by
  constructor
  · intro i k hik
    have eq := congrArg Fin.val (hp.1 hik)
    apply Fin.ext
    simpa [seg] using eq
  · intro i
    exact hp.2 ⟨a+i.val, by omega⟩

/-- Recover a tuple from its prefix and suffix, overlapping at the split vertex. -/
theorem split_injective {l s t : ℕ} (h : s+t = l) : Function.Injective
    (fun p : Seq X l ↦ (seg p 0 s (by omega), seg p s t (by omega))) := by
  intro p q he
  funext i
  by_cases hi : i.val ≤ s
  · have hx := congrFun (congrArg Prod.fst he) (⟨i.val, by omega⟩ : Fin (s+1))
    simpa [seg] using hx
  · have heq : s + (i.val-s) = i.val := by omega
    have hx := congrFun (congrArg Prod.snd he) (⟨i.val-s, by omega⟩ : Fin (t+1))
    simpa [seg, heq] using hx

theorem card_le_split {l s t : ℕ} (h : s+t = l) (P : Finset (Seq X l))
    (S : Finset (Seq X s)) (T : Finset (Seq X t))
    (hp : ∀ p ∈ P, seg p 0 s (by omega) ∈ S ∧ seg p s t (by omega) ∈ T) :
    P.card ≤ S.card * T.card := by
  rw [← card_product]
  exact card_le_card_of_injOn _ (fun p hP ↦ mem_product.mpr (hp p hP)) (split_injective h).injOn

noncomputable def paths [Fintype X] (G : SimpleGraph X) (l : ℕ) : Finset (Seq X l) :=
  univ.filter (IsPath G)

@[simp] theorem mem_paths [Fintype X] {l : ℕ} {p : Seq X l} : p ∈ paths G l ↔ IsPath G p := by
  simp [paths]

private theorem cons_path {l : ℕ} {p : Seq X l} {x : X} (hp : IsPath G p)
    (hx : G.Adj x (p 0)) (hf : x ∉ Set.range p) : IsPath G (Fin.cons x p : Seq X (l+1)) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨hf,hp.1⟩, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using hx
  · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hp.2 j

/-- Greedy extension: `q` unused neighbors at each step. -/
theorem paths_lower [Fintype X] (G : SimpleGraph X) (l q : ℕ)
    (hd : ∀ x, q+l ≤ G.degree x) : Fintype.card X * q^l ≤ (paths G l).card := by
  classical
  induction l with
  | zero =>
    simp only [pow_zero, mul_one, ← card_univ]
    apply card_le_card_of_injOn (fun x (_ : Fin 1) ↦ x)
    · exact fun _ _ ↦ mem_paths.mpr ⟨fun i j _ ↦ Fin.ext (by omega), fun i ↦ i.elim0⟩
    · exact fun _ _ _ _ eq ↦ congrFun eq 0
  | succ l ih =>
    let U (p : Seq X l) := G.neighborFinset (p 0) \ univ.image p
    have hc (p : Seq X l) : q ≤ (U p).card := by
      have h₁ : (univ.image p).card ≤ l+1 := by simpa using (card_image_le (f := p) (s := univ))
      have h₂ := le_card_sdiff (univ.image p) (G.neighborFinset (p 0))
      rw [card_neighborFinset_eq_degree] at h₂
      have := hd (p 0)
      dsimp only [U]
      omega
    let S := (paths G l).sigma U
    calc
      Fintype.card X * q^(l+1) = (Fintype.card X * q^l) * q := by rw [pow_succ, mul_assoc]
      _ ≤ (paths G l).card * q := Nat.mul_le_mul_right _ (ih fun x ↦ (by have := hd x; omega))
      _ ≤ S.card := by
        simpa [S, card_sigma, nsmul_eq_mul] using
          (paths G l).card_nsmul_le_sum (fun p ↦ (U p).card) q (fun p _ ↦ hc p)
      _ ≤ (paths G (l+1)).card := by
        apply card_le_card_of_injOn (fun e : (_ : Seq X l) × X ↦ (Fin.cons e.2 e.1 : Seq X (l+1)))
        · intro e he
          rcases mem_sigma.mp he with ⟨hp,hx⟩
          rcases mem_sdiff.mp hx with ⟨ha,hf⟩
          exact mem_paths.mpr (cons_path (mem_paths.mp hp) ((mem_neighborFinset ..).mp ha).symm
            (by simpa using hf))
        · rintro ⟨p,x⟩ _ ⟨p',x'⟩ _ eq
          obtain ⟨rfl,rfl⟩ := Fin.cons_inj.mp eq
          rfl

/-- Full simple paths have the expected order of magnitude. -/
theorem paths_many [Fintype X] {d K l : ℕ} (ha : Almost G d K) (hd : 2*l ≤ d) :
    Fintype.card X * d^l ≤ 2^l * (paths G l).card := by
  have h := paths_lower G l (d-l) (fun x ↦ (by have := (ha x).1; omega))
  calc
    Fintype.card X * d^l ≤ Fintype.card X * (2*(d-l))^l := by gcongr; omega
    _ = 2^l * (Fintype.card X * (d-l)^l) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- Count the extensions with any one lost vertex, by fibers of truncation. -/
private theorem count_trunc {α β : Type} [Fintype X] (s : Finset α) (t : Finset β)
    (tr : α → β) (extra : α → X) (base : β → X) {Δ : ℕ}
    (maps : ∀ x ∈ s, tr x ∈ t) (adj : ∀ x ∈ s, G.Adj (base (tr x)) (extra x))
    (inj : Function.Injective (fun x ↦ (tr x, extra x))) (deg : ∀ x, G.degree x ≤ Δ) :
    s.card ≤ t.card * Δ := by
  classical
  rw [card_eq_sum_card_fiberwise (f := tr) (t := t) maps]
  apply (t.sum_le_card_nsmul _ Δ ?_).trans_eq (nsmul_eq_mul ..)
  intro b _
  calc
    _ ≤ (G.neighborFinset (base b)).card := by
      apply card_le_card_of_injOn extra
      · intro x hx
        obtain ⟨hs,ht⟩ := mem_filter.mp hx
        exact (mem_neighborFinset ..).mpr (ht ▸ adj x hs)
      · intro x hx y hy eq
        apply inj
        exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    _ ≤ Δ := (card_neighborFinset_eq_degree ..).le.trans (deg _)

/-- Full paths whose specified block lies in `B`. -/
noncomputable def extensions [Fintype X] (G : SimpleGraph X) (l a j : ℕ) (h : a+j ≤ l)
    (B : Finset (Seq X j)) := (paths G l).filter (fun p ↦ seg p a j h ∈ B)

@[simp] theorem mem_extensions [Fintype X] {l a j : ℕ} {h : a+j ≤ l} {B : Finset (Seq X j)}
    {p : Seq X l} : p ∈ extensions G l a j h B ↔ IsPath G p ∧ seg p a j h ∈ B := by
  simp [extensions]

/-- Delete vertices outside the block, each with at most `Δ` possible values. -/
theorem extensions_le [Fintype X] (G : SimpleGraph X) (Δ : ℕ) (deg : ∀ x, G.degree x ≤ Δ)
    (l a j : ℕ) (h : a+j ≤ l) (B : Finset (Seq X j)) :
    (extensions G l a j h B).card ≤ B.card * Δ^(l-j) := by
  classical
  induction l generalizing a with
  | zero =>
    have hj : j = 0 := by omega
    have ha : a = 0 := by omega
    subst j a
    simpa using card_le_card (t := B) (s := extensions G 0 0 0 h B) (by
      intro p hp
      simpa only [seg_self] using (mem_extensions.mp hp).2)
  | succ l ih =>
    by_cases hj : j = l+1
    · subst j
      have ha : a = 0 := by omega
      subst a
      simpa using card_le_card (t := B) (s := extensions G (l+1) 0 (l+1) h B) (by
        intro p hp
        simpa only [seg_self] using (mem_extensions.mp hp).2)
    have he : l+1-j = (l-j)+1 := by omega
    rw [he, pow_succ, ← mul_assoc]
    cases a with
    | zero =>
      apply le_trans _ (Nat.mul_le_mul_right Δ (ih 0 (by omega)))
      apply count_trunc (G := G) _ _ (fun p ↦ seg p 0 l (by omega))
        (fun p ↦ p (Fin.last (l+1))) (fun q ↦ q (Fin.last l)) _ _ _ deg
      · intro p hp
        obtain ⟨hs,hb⟩ := mem_extensions.mp hp
        exact mem_extensions.mpr ⟨seg_path hs .., by simpa [seg_seg] using hb⟩
      · intro p hp
        have hi : (⟨0+l, by omega⟩ : Fin (l+1+1)) = (Fin.last l).castSucc := Fin.ext (by simp)
        simpa only [seg_last, hi, Fin.succ_last] using (mem_extensions.mp hp).1.2 (Fin.last l)
      · intro p q eq
        funext i
        refine Fin.lastCases (congrArg Prod.snd eq) (fun k ↦ ?_) i
        have hi : (⟨0+k.val, by omega⟩ : Fin (l+1+1)) = k.castSucc := Fin.ext (by simp)
        simpa only [seg, hi] using congrFun (congrArg Prod.fst eq) k
    | succ a =>
      apply le_trans _ (Nat.mul_le_mul_right Δ (ih a (by omega)))
      apply count_trunc (G := G) _ _ (fun p ↦ seg p 1 l (by omega))
        (fun p ↦ p 0) (fun q ↦ q 0) _ _ _ deg
      · intro p hp
        obtain ⟨hs,hb⟩ := mem_extensions.mp hp
        exact mem_extensions.mpr ⟨seg_path hs .., by rw [seg_seg, seg_offset p _ h (by omega)]; exact hb⟩
      · intro p hp
        exact ((mem_extensions.mp hp).1.2 0).symm
      · intro p q eq
        funext i
        refine Fin.cases (congrArg Prod.snd eq) (fun k ↦ ?_) i
        simpa [seg, Fin.succ, Nat.add_comm 1] using congrFun (congrArg Prod.fst eq) k

end T571.LightLists
